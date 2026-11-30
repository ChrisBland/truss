# One database session retains both locks until release. A separate session
# observes both lock waits and the lifecycle of the application's PostgreSQL sessions.
wait_for_database_gate_request() {
    attempt=0
    while [ "$attempt" -lt 1200 ] && [ ! -f "$gate_path/release" ]; do
        if [ -f "$gate_path/begin" ]; then return 0; fi
        sleep 0.1
        attempt=$((attempt + 1))
    done
    return 1
}

observe_database_gate() {
    sql -c "SELECT json_build_object(
        'abandoned_holders', COALESCE(json_agg(pid ORDER BY pid) FILTER (WHERE objid = 913503 AND granted), '[]'::json),
        'abandoned_waiters', COALESCE(json_agg(pid ORDER BY pid) FILTER (WHERE objid = 913503 AND NOT granted), '[]'::json),
        'shutdown_holders', COALESCE(json_agg(pid ORDER BY pid) FILTER (WHERE objid = 913504 AND granted), '[]'::json),
        'shutdown_waiters', COALESCE(json_agg(pid ORDER BY pid) FILTER (WHERE objid = 913504 AND NOT granted), '[]'::json),
        'clients', (SELECT COALESCE(json_agg(json_build_object(
                'pid', pid, 'started', backend_start, 'state', state,
                'query_started', query_start, 'in_transaction', xact_start IS NOT NULL,
                'commit', lower(btrim(query)) = 'commit'
            ) ORDER BY pid), '[]'::json)
            FROM pg_stat_activity WHERE datname = current_database()
                AND usename = 'truss_client' AND backend_type = 'client backend'),
        'value', (SELECT value FROM truss_live_counter WHERE id = 1))
        FROM pg_locks WHERE locktype = 'advisory' AND classid = 0 AND objsubid = 1
            AND objid IN (913503, 913504)
            AND database = (SELECT oid FROM pg_database WHERE datname = current_database())"
}

start_database_gate() {
    gate_path=$1
    mkdir "$gate_path"
    (
        if wait_for_database_gate_request; then
            (
                printf 'SELECT pg_advisory_lock(913503), pg_advisory_lock(913504);\n'
                attempt=0
                while [ ! -f "$gate_path/release" ] && [ "$attempt" -lt 600 ]; do
                    sleep 0.1
                    attempt=$((attempt + 1))
                done
                [ -f "$gate_path/release" ]
            ) | sql > "$gate_path/holder.log" 2>&1
            # The psql session releases both locks when its input closes.
            [ -f "$gate_path/release" ]
        fi
    ) &
    database_gate_holder=$!
    (
        if ! wait_for_database_gate_request; then exit 0; fi
        sample=0
        while [ ! -f "$gate_path/release" ] && [ "$sample" -lt 800 ]; do
            snapshot=$(observe_database_gate 2>> "$gate_path/monitor.log")
            sample=$((sample + 1))
            printf '%s %s\n' "$sample" "$snapshot" > "$gate_path/locks.next"
            mv "$gate_path/locks.next" "$gate_path/locks"
            sleep 0.05
        done
        [ -f "$gate_path/release" ]
    ) &
    database_gate_monitor=$!
}

finish_database_gate() {
    touch "$gate_path/release"
    wait "$database_gate_holder"
    wait "$database_gate_monitor"
}

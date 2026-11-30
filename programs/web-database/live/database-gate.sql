CREATE FUNCTION truss_blocked_counter() RETURNS trigger
LANGUAGE plpgsql AS $function$
BEGIN
    CASE NEW.value
        WHEN 903 THEN PERFORM pg_advisory_xact_lock(913503);
        WHEN 904 THEN PERFORM pg_advisory_xact_lock(913504);
        ELSE RETURN NEW;
    END CASE;
    RAISE EXCEPTION 'fixture aborted the deferred counter update';
END
$function$;

CREATE CONSTRAINT TRIGGER truss_blocked_counter
AFTER INSERT OR UPDATE ON truss_live_counter
DEFERRABLE INITIALLY DEFERRED
FOR EACH ROW EXECUTE FUNCTION truss_blocked_counter();

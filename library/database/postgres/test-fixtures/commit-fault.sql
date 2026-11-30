CREATE FUNCTION fault_commit() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
    IF NEW.value = 901 THEN
        RAISE LOG 'truss fixture interrupted COMMIT';
        PERFORM pg_catalog.pg_terminate_backend(pg_catalog.pg_backend_pid());
        RETURN NULL;
    END IF;
    RAISE EXCEPTION 'truss fixture rejected COMMIT' USING ERRCODE = '23514';
END;
$$;

CREATE CONSTRAINT TRIGGER fault_commit AFTER INSERT OR UPDATE ON :"table"
    DEFERRABLE INITIALLY DEFERRED FOR EACH ROW WHEN (NEW.value IN (901, 902))
    EXECUTE FUNCTION fault_commit();

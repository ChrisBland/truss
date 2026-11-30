# ARM64 Linux clocks

Use monotonic nanoseconds to measure elapsed time and Unix seconds to timestamp events. Compare monotonic readings from the same clock. Realtime can move backward. [Clock contract](../../clock.truss)

The linked binding checks the timespec and conversion bounds and reports an unavailable clock on syscall failure, invalid readings, or overflow. Linux supplies the clock values and initializes the timespec on success. The ARM64 native fixture checks both clocks, and the independent ELF verifier checks the linked calls. [Provider](linux_clock.truss)

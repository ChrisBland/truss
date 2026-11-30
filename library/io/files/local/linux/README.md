# ARM64 Linux Files provider

Use the Files contract in a statically linked ARM64 Linux package. File and directory owners carry kernel descriptors. Stable positioned reads rely on the caller maintaining the same live regular descriptor and its fixed contents and length. [Files contract](../../files.truss)

Temporary creation tries up to 100 exclusive names in place of the template’s final six `X` bytes. An occupied name is left alone. Failed or exhausted creation restores the template. Use same-directory publication to replace an artifact atomically. [File publication](../../../file-publication/README.md)

Directory iteration delivers counted names. An entry whose filesystem leaves its type unclassified reports neither directory nor regular file. Compiler source discovery requires those entry types. The linked evidence relies on the kernel’s counted transfers, metadata, and descriptor ownership. [Provider](linux_files.truss)

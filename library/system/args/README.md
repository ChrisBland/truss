# Command-line argument tokens

Interpret a single raw argument as positional input, an option, or the `--` marker that ends option recognition. A lone `-` remains positional. Once recognition is disabled, arguments are positional even when they start with a dash.

## Contract guarantees

A recognized option has a nonempty name span inside the original bytes. A reported value starts immediately after its separator. An explicitly empty value such as `--name=` is distinct from a missing value, and a missing name is invalid. The caller defines supported names and decides whether to consume the next argument. [Contract](args.truss) · [Tests](package.tests)

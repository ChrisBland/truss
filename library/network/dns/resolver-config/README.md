# Resolver configuration snapshots

Read the numeric nameservers, search suffixes, and supported options in a counted `resolv.conf` snapshot. The parser distinguishes malformed recognized settings from directives and options outside its profile. It leaves server selection and search precedence to the caller. [Configured DNS policy](../configured/README.md)

## Contract guarantees

Accepted lines and tokens advance within the original snapshot. Returned arguments identify bounded spans, and supported numeric options fall within their preset ranges. The caller supplies a line-length limit and can validate a whole snapshot before applying any settings. [Public contract](resolver_config.truss) · [Linux resolver file conventions](https://man7.org/linux/man-pages/man5/resolv.conf.5.html)

# Rooted ZIP extraction

Extract regular files from a classic ZIP or ZIP64 archive beneath an existing directory. The provider checks names, conflicting entries, and member data before it opens the root. It accepts at most 32 members and eight name components per member, subject to the caller’s tighter limits. Supply a scratch buffer large enough for the biggest decoded member. [Archive path policy](../../path/README.md)

## Contract guarantees

The report stays within the caller’s member and byte budgets. The provider proof relates those counts to the prefix of files whose publication was acknowledged. An archive validation failure publishes nothing. After a host failure, earlier files can remain published. If publication is uncertain, the current file can be visible and is omitted from the reported counts.

Publication uses a staging file in the destination directory and refuses existing destinations. Supply a trusted absolute root with one terminal NUL and existing parent directories. The guarantee depends on stable directory ancestry and cooperating writers that leave the destination and reserved `.truss-archive-stage` name alone. Whole-archive atomicity, host filename equivalence, complete local-record nonoverlap, and DEFLATE byte correspondence across both decode passes remain outside the proof. [Public contract](rooted_zip.truss) · [Native verification](check-native.sh)

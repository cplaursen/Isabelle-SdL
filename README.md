# SdL
This is a mechanisation of stochastic differential dynamic logic (SdL), first introduced by Platzer.

## Building

The session `SdL` depends on `Shallow_Expressions_Z`, which is not in the AFP.
It lives in the `Z/` directory of
[isabelle-utp/Shallow-Expressions](https://github.com/isabelle-utp/Shallow-Expressions)
and builds on the AFP sessions `Optics`, `Shallow_Expressions` and `Z_Toolkit`:

```sh
isabelle build -d /path/to/AFP/thys -d /path/to/Shallow-Expressions/Z -d . SdL
```

`quick_and_dirty` is enabled because some proofs are still admitted with `sorry`.

# SdL
This is a mechanisation of stochastic differential dynamic logic (SdL), first introduced by Platzer.

## Building

The session `SdL` depends on `Shallow_Expressions_Z`, which is not in the AFP.
It lives in the `Z/` directory of
[isabelle-utp/Shallow-Expressions](https://github.com/isabelle-utp/Shallow-Expressions)
and builds on the AFP sessions `Optics`, `Shallow_Expressions` and `Z_Toolkit`.
The parent session `SdL_Base` also needs the libraries `Brownian_Motion` and
`Ito_Integral`:

```sh
isabelle build -d /path/to/AFP/thys -d /path/to/Shallow-Expressions/Z \
  -d /path/to/Brownian_Motion -d /path/to/Ito_Integral -d . SdL
```

The sessions contain no `sorry` and build without `quick_and_dirty`.

## Layout

`ROOT` splits the development into a chain of sessions, one directory each:

| Session | Directory | Contents |
|---|---|---|
| `SdL_Base` | `base/` | upstream dependencies only (parent heap) |
| `SdL_Time` | `Time/` | the time-only core (`SHP_Time`, `SdL_Formula`, `SdL_Time`) and its probability and measurability (`SdL_prob`, `SdL_Time_measurable`) |
| `SdL_Superdense` | `Superdense/` | the superdense core (`SHP`, `SdL`, `SdL_measurable`) |
| `SdL_SDE` | `SDE/` | SDE programs with one or several Brownian drivers, scalar and Euclidean (`SdL_SDE*`), traces and boxes (`SdL_box`) |
| `SdL_Fresh` | `Fresh/` | fresh randomness, time-only and superdense (`SHP_Fresh*`, `SHP_Time_Iteration`, `SdL_SDE_Fresh_MD`, `SdL_Fresh_SDE`), the SDE rules (`SdL_SDE_Rules_MD`), the canonical models for one and several drivers (`SHP_Fresh_Model`, `SHP_Fresh_Multi_Model`) and the projection to real time (`SdL_Projection`) |
| `SdL` | `Examples/`, `Platzer/` | the examples and thermostats (`*_example*`, `*_thermostat*`, the fresh loop and horizon) and the relation to Platzer's formulation |
| `SdL_Syntax` | `Syntax/` | IsaVODEs-style syntax for programs and formulas (`SdL_Syntax`), and the examples restated in it (`SdL_Syntax_Examples`) |

Each session's parent is the one above it, so building `SdL_Syntax` builds everything.
Imports within a session use bare theory names; imports from an earlier session
are qualified, e.g. `"SdL_SDE.SdL_SDE_Trace"`. A new theory goes in the
directory of the lowest session that contains all its imports.

## Syntax

`Syntax/SdL_Syntax.thy` gives programs and formulas a concrete syntax in the style
of IsaVODEs, with expressions lifted by Shallow Expressions. Import it, then
`unbundle sdl_syntax`:

```isabelle
temp ::= 20 ;
LOOP (
  IF temp ≤ 20 THEN state ::= On ELSE state ::= Off ;
  IF state = On
    THEN {dtemp = temp + increase_rate dt + 0.1 dW | temp < 25}
    ELSE {dtemp = temp - decrease_rate dt + 0.1 dW | temp > 20})
```

| Syntax | Meaning |
|---|---|
| `x ::= e`, `¿P?`, `IF P THEN α ELSE β`, `LOOP α`, `α ; β` | assignment, test, conditional, star, sequencing |
| `{dx = b dt + σ dW \| H}` | the one-driver `SDE` on lens `x` (`\| H` optional) |
| `{dx = b dt + σ dW⇩i \| H}` | several drivers; `σ` is the column map `i ↦ σᵢ` |
| `{… }⇩F` | the fresh SDE (`SDE_fresh`) |
| `(e)⇩S`, `[P]⇩S` | `SdL_fun (e)⇩e` and `iverson (P)⇩e` |
| `⟨α⟩ f`, `\|α] f` | diamond and box |

Assignment, test, conditional and the formula brackets are overloaded on fresh
programs (`dfassign`, `dftest`, the conditional on the state component,
`lift_sdl`); the type of the surrounding term selects the variant. The SDE syntax
denotes the locale constant `SDE` or `SDE_fresh` of the current context, so it is
used inside the SDE locales; a compound lens needs a name (`xy ≡ x +⇩L y`).
`SdL_Syntax_Examples` restates the examples and proves them equal to the originals.

## Design note: superdense time

SdL uses superdense time (PLAN.md, Decisions 13 and 14, Phase 7). `SHP` defines
`shp`, the type of traces of segments, and `SdL` defines their diamond `⟨α⟩f`.
Use `α ; β` for trace sequencing. `SdL_measurable`, `SdL_box`, and `SHP_Fresh`
provide measurability, boxes, and fresh randomness. `SdL_SDE_Trace` provides
`SDE` (Euclidean state, one diffusion column per Brownian driver; the one-driver
program is the `'i = unit` instance) and its scalar abbreviation `SDE1`;
`SHP_Fresh` provides the corresponding fresh programs.

The underlying time-only theory uses `shp_time` (`SHP_Time`), `;ₜ` and `⟨α⟩ₜ f`
(`SdL_Time` imports the shared `SdL_Formula`). Its SDE and fresh SDE are
`SDE_time` and `SDE_fresh_time` (scalar `SDE1_time` and `SDE_fresh1_time`).
`dflow` lifts a time-only program to a trace, and `dproj` projects a trace to
real time (`SdL_Projection`). `SdL_Platzer` relates the projection to Platzer's
formulation. Time-indexed programs do not automatically start in the initial
state and retain `SHP_starts_time` for rules that need it.

A program position `(j, s)` in the trace has real time `tr_start τ j + s` and
micro-step `j`, so each zero-time step is a separate state of the run. The
advantages for SdL:

1. **The diamond sees every state the run passes through.** `⟨α⟩f` becomes the
   supremum over all visited states, including those of zero-time steps. With
   real time alone, in `x := 30; x := 20` the state `x = 30` is invisible, so
   "the temperature never exceeds 25" is missed after discrete updates.
2. **Simpler sequencing and loops.** `α ; β` is trace concatenation, with no
   collapse of α's end state into β's start. Loops end at their last micro-step,
   so the star defects (SOUNDNESS.md #20, #21) disappear by construction, and
   the case analysis at stop times (`SHP_seq`, `loop_last`) goes away.
3. **More rules hold, with fewer side conditions.** `seq_cont`
   (`⟨α ; β⟩ f ≤ ⟨α⟩⟨β⟩ f`) holds without a start premise, and `dfdia_ge`
   (`f ≤ ⟨α⟩ f`) holds for every trace program.
4. **Alignment with an established logic.** Differential dynamic logic (dL,
   KeYmaera X) and IsaVODEs use final-state relational semantics, where
   discrete steps are atomic and invisible to the modalities. The trace-based
   differential temporal dynamic logic (dTL, Platzer) records each discrete jump
   as a point segment of its trace. Under superdense time, SdL's `⟨α⟩f` is the
   quantitative, stochastic analogue of dTL's `⟨α⟩◇`. This also matches the
   hybrid time domains used in control (Goebel, Sanfelice and Teel).
5. **Clearer bookkeeping of randomness.** Each draw or probabilistic choice
   occupies its own trace position in the fresh-randomness semantics, so the
   draws a run consumes are visible in its trace.

Idle loops such as `skip*` end at their fixpoint (#44). It does not change
these: the rule for fresh randomness through loops still needs blocking to depend only on
the state; and exact equivalence with Platzer's SdL (`SdL_Platzer_Equiv`)
becomes a projection, because Platzer's semantics records only the result of a
discrete step. The probability libraries (`Brownian_Motion`, `Ito_Integral`)
are unaffected.

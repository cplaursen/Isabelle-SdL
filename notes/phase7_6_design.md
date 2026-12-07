# Milestone 7.6 — promote the superdense core

Design against `ai-rewrite` `9fc62f8` (MS.4). This is a source migration, not a
new semantics or proof milestone. Decision 17 puts it after T12/MS.3/MS.4 and
before Milestone B. T12 **did** land (`7e39045`, Decision 15, SOUNDNESS #39);
the MS.2 line in PLAN saying it was skipped is historical, not an instruction.
The `_md` **facts** and the `_MD` implementation theories still exist; the
`SDE_md`, `dSDE_md`, `SDE_fresh_md`, `dSDE_fresh_md` **programs** do not. All
current dense theories, including boxes and the clock, are already in ROOT.
No prover or build was run for this design.

## 1. What can be deleted

The Phase 7.6 deletion list conflates an obsolete comparison program, two
obsolete *public trace-layer names*, and live *time-layer machinery*.

| At HEAD | Dependency and disposition |
|---|---|
| `SHP_star_orig` | In `SHP_Fresh_Star`: the **earlier** least-power-attaining-the-final-time semantics. Delete its entire subsection (definition and `SHP_star_orig_rep`, `SHP_process_star_orig`, `SHP_time_star_orig`) and the comparison lemma `SHP_star_eq_star` and its lead-in. The PLAN spelling `SHP_star_eq_orig` is only a stale prose reference, not a fact. Replace the introductory history and remove the reference to the comparison proof above `ends_iff`; nothing outside this cluster uses the comparison program in an executable command. Keep `fdia_le_SUP_pow_cases` / `fdia_star_le_SUP_pow`; update “both loops” in their text. |
| `loop_last` | In `SHP`: the endpoint predicate of the **current** time star. Keep the definition, with identical RHS, as `loop_last_time` in `SHP_Time`, and retire the unsuffixed name. `SHP_star` itself, `SHP_star_rep` and `SHP_process_star` use it. `SdL_measurable.shp_measurable_star` unfolds it for the countable endpoint case; `SHP_Fresh.freeze_star_app` transports it through `clocked`; `SHP_Fresh_Star.SHP_star_blocked` and `SHP_star_ends` use it for the time fresh-loop proofs. `SHP_Dense.dproj_star` uses the endpoint case extensively (`LLeq`, `LLd`, `star_eq`, `Least`), and `SdL_Platzer_Equiv.φ_star` unfolds it against `P_last`. `SdL_Dense_Platzer.φ_freeze_star` in turn uses `freeze_star` and `φ_star`. The projection target is the **current** time star, not the deleted comparison star. |
| `SHP_starts` | In `SdL`: keep the time predicate with identical RHS as `SHP_starts_time` in `SHP_Time`; no trace counterpart. It is not automatic for `shp_time` (e.g. `discrete_SHP_time (λk w. None)`). `dflow` blocks if time 0 lacks the initial state. The condition occurs in `states_dflow`, the diamond bridge, `dproj_dflow`, time/fresh `clocked`/`freeze` bridges, `dshp_measurable_dflow`, `ddiff_gen`/`ddiff_random_gen`, the generic box rules and the fresh SDE rules. `sdl_sde.SDE_starts`, concrete `SDE_md_starts`, `SDE_starts` for the scalar reference, and the fresh starts facts discharge it where appropriate. The old `starts_fdia_ge` / `seq_starts` / `fresh_seq_starts` remain time facts; the trace facts `dfdia_ge` / `dseq_cont` need no condition. |

This is the safe decomposition: first remove the comparison-only cluster;
then quarantine the current real-time star and starting condition under
explicit time names, replay all retained consumers, and promote the separate
trace star (`dstar`, `star_trace`, `dlast`). Do **not** replace the current time
star by `dproj ∘ dstar ∘ dflow`: `dflow` is not a general inverse and the star
projection needs the existing zero-time blocking hypothesis (body
`x := 1 ; ?false` distinguishes the models). Likewise, don't replace all uses
of the time start condition with trace well-formedness. If “delete” requires
physically removing even the time constants, that needs separate approval:
removing the names alone is mechanical, whereas inlining must preserve the
same predicates at each of the named consumers (including `P_last`, which is
still Platzer's predicate), or else drop/reprove part of the specified API.
Do not prune other legacy time lemmas on the basis of a grep for direct
references: timing, simp rules, named locale facts and projection clients
are part of the retained layer.

## 2. Names, syntax and API boundary

Recommended map. Move/vacate the time spelling **before** giving it to the
trace layer. Suffixes below apply to the named declarations, not to arbitrary
strings containing those names.

| Concept | Time side after migration | Trace side after migration |
|---|---|---|
| Program type and morphisms | Old `shp` → `shp_time`; `dest_SHP`, `mk_SHP` → `dest_SHP_time`, `mk_SHP_time` | `dshp` → `shp`; `dtr` → `SHP_trace`; `mk_dshp` → `mk_SHP` |
| Program constructors | Append `_time` to old `discrete_SHP`, `SHP_assign`, `SHP_rand_assign`, `SHP_test`, `SHP_seq`, `SHP_cond`, `SHP_pow`, `SHP_blocks`, `SHP_star` | `ddiscrete`, `dassign`, `drand_assign`, `dtest`, `dseq`, `dcond`, `dpow`, `dblocks`, `dstar` → the vacated names, in that order; `dskip` → `SHP_skip` |
| Observers/bridges | Keep `wb_SHP`, `SHP_process`, `SHP_time`, `SHP_agree` and their facts as time-typed; `loop_last_time`, `SHP_starts_time` as above | Keep trace selectors `tr_*` and `wf_trace`, `dlast`, `star_trace`; `dflow : shp_time ⇒ shp`, `dproj : shp ⇒ shp_time`, `dclocked` keep their names and directions |
| Formula and modalities | Old `SdL_fdia` → `SdL_fdia_time`, keeps 0 at undefined times; `sdl`, `app_sdl`, `mk_sdl`, lifting, order/arithmetic, `SdL_fun`, `iverson`, `SdL_imp` are **shared once** | `dfdia` → `SdL_fdia`, supremum over visited states; keep names `dfend`, `dfbox`, `dfend_box` |
| Measurability | `shp_measurable`, `shp_rcont` **predicates** → `shp_time_measurable`, `shp_time_rcont` (`shp_measurable_time` is already a fact). Keep `fdia_val`, `fdia_measurable`, `fdia_borel_measurable` etc. time-typed | `dshp_measurable`, `dshp_rcont` predicates → `shp_measurable`, `shp_rcont`. Keep `dval`, existing closure fact names and existing `sdl_space` locale; no duplicate locale. |
| SDE head (T12) | `SDE`, `SDE1` → `SDE_time`, `SDE1_time`, including the `sdl_sde` fixed program / `sde:` interpretation. `SDE_sc`, `SDE_ref`, `SDE_ref_md` remain time **references**, not aliases. | `dSDE`, `dSDE1` → `SDE`, `SDE1` in `sdl_brownian`, with `SDE … = dflow (SDE_time …)` and scalar abbreviation into unit-column vector `SDE`. |
| Fresh program heads | `fshp` → `fshp_time`; `SDE_fresh`, `SDE_fresh1` → `SDE_fresh_time`, `SDE_fresh1_time`. Keep `clocked`, `freeze`, `fresh_end`, `fresh_meas`, `ends`, `end_state`, `end_outcome`, `consume` and their facts on their existing types. | `fdshp` → `fshp`; `dSDE_fresh`, `dSDE_fresh1` → `SDE_fresh`, `SDE_fresh1` in `sdl_fresh`. Keep `ddraw`, `dfoplus`, `dfrand_assign`, `dfassign`, `dftest`, `dfresh_end`, `dfresh_meas`, `dfresh_meas_pos`, `dends`, `dend_state`, `dend_outcome`, `dpstate`, `dconsumes`, `dblocks_by_state` and their theorem names. `fsdl`, `lift_sdl`, `outcome_indep`, `fresh_outcome`, `sdl_fresh` and `fresh_model` remain shared. |

* Fact handoff: give `mon`, `pos`, `scale`, `seq`, `seq_eq`, `seq_cont`, `ind`,
  `test`, `assign` to today's `dmon`, `dpos`, `dscale`, the **lemma** `dseq`,
  `dseq_eq`, `dseq_cont`, `dind`, the **lemmas** `dtest`, `dassign`. Rename
  existing time facts of those names to `<name>_time`. Use `SHP_seq_assoc`
  for `dseq_assoc`, vacating old `SHP_seq_assoc` to `SHP_seq_assoc_time`.
  Leave other explicit existing fact names alone (e.g. `dfdia_app`,
  `dfdia_pow`, `dfdia_star_SUP`, `ddiff`, `dfresh_diff_md`, `dfsystemT_bound`;
  `fdia_app`, `assign'`, `seq'`, `ind_time`, `SDE_md_starts`, `SDE_ville`,
  `diff_sc`, `diff_md` on the time side). In particular leave `dfend_*` and
  `dfbox_*`, both reference proof families, and scalar premises (even redundant
  ones) unchanged. No new ambiguous aliases: no time use of `SHP_star`,
  `SdL_fdia` or `SDE` after the switch, and no resurrection of T12 wrapper
  names or old global-noise choice. Keep existing `dagree` / `dagree_eq`
  and `dSDE_fresh_eq` as bridges, not new definitions of different semantics.
* Replay generated names, not just term names: `type_definition_shp_time`
  and `type_definition_shp`, `setup_lifting`, `dest_SHP_time` and `SHP_trace`
  typedef rep facts/inject rules, inverse rules, `.rep_eq`, `_def`,
  `.simps` for each `primrec`, and locale-qualified names and antiquotations
  (`@{const ...}`, `@{thm ...}`, `@{typ ...}`). E.g. old `SDE_def` becomes
  `SDE_time_def`, former `dSDE_def` becomes `SDE_def`, and former
  `dSDE_fresh_def` becomes `SDE_fresh_def`; the previous fresh-time fact is
  `SDE_fresh_time_def`. Temporary mapping must not recursively rename a
  newly promoted name. `dtest`, `dassign`, `dseq`, `dcond` are each both a
  constant and a fact; `pos`, `test`, `assign` also occur as local text or
  local names. Replace at term/fact boundaries and review mixed files.
* `;` is only trace sequencing, left associative at the current precedence
  65. Move the time mixfix to `;\<^sub>T` (same associativity/precedence as
  its current time syntax), then use `;` for the trace mixfix; retire
  `;\<^sub>D` at landing. In `SdL_Time` move `_fdia` syntax/translation to
  `_fdia_time` with `\<langle>_\<rangle>\<^sub>T _`. Install the one plain
  `\<langle>_\<rangle> _` translation in `SdL` for the trace `SdL_fdia`;
  the current trace diamond has no notation. Keep the formula coercion via
  `app_sdl` and `lattice_syntax`. Use explicit constants where mixed notation
  obscures types; never overload an untyped grammar production with two
  different meanings. Mixed examples to inspect by hand: `dproj_seq`,
  `φ_freeze_star`, `fdia_agree`, `platzer_fdia_le`, the `*_gen` rules and
  `SdL_SDE_Rules_MD` (time and trace theorem families in the same locale).
* Keep the remaining dense rule/example names (including MS.3/4 and 7.6b)
  as source-level API; promote their *theory paths* below. Do not alias the
  old `test` or `assign` statements to the new diamond, or add a same-name
  alias for old `distr`: the time `distr` remains time-typed in `SdL_prob`;
  trace fresh choice/distribution rules already exist. Old test/assignment
  effect belongs to the end modality (failed end is ⊥, not 0). The scalar
  and 2-D time example regressions keep their own semantic reading; they
  must not be rewritten as assertions about the trace diamond. No shims for
  removed theory paths by default; give downstream users the maps in the
  README rather than silently substituting semantics.

## 3. Theory split and final import graph

In particular, don't simply rename all of `SHP_Dense` to `SHP` and make the
existing `SdL_SDE` import the new `SdL`. `SHP_Dense` imports `SHP_Fresh_Star`,
which imports `SdL_SDE_Fresh_MD` and `SHP_Fresh`; the latter imports
`SdL_SDE_Scalar`, and both SDE chains ultimately import the old SdL. Such a
rename introduces a cycle or unnecessarily drags the solver into the core.
Split by declaration dependency, retaining proof commands, hypotheses,
attributes and relative order within each block:

* `SHP_Time`: old `SHP` body. Preserve `unbundle lattice_syntax` for its
  consumers. `SdL_Formula`: old `SdL` from `typedef sdl` through
  `SdL_imp_le_0`, plus the shared `sup_sdl_app` (move from between time
  rules) and `sdl_le_app` (move from the dense diamond section). No second
  instance or coercion definition. `SdL_Time`: the rest of old `SdL`.
* New `SHP`, from `SHP_Dense`: traces/typedef, discrete constructors and
  field facts (section “Discrete steps and tests”), `seq_trace` through
  `dseq_assoc`, **constructor only** `dcond`, iteration `dpow` through
  `states_dstar` and `seq_trace_prefix` through `states_pow_last`. Move
  `flow_trace`/`dflow`/`states_dflow` and the fresh type and primitive
  definitions (`ddraw` through `dclocked`) here: they require only time core
  and `SHP_starts_time` for `states_dflow`. Put `SHP_starts_time` itself
  next to `SHP_process` in `SHP_Time` when doing this split (not in a
  theory depending on the trace layer). Keep the shape of `dclocked` and
  the existing proof linking it to `clocked`; do not refactor its RHS.
* Shared trace infrastructure currently among the projection proofs belongs
  in `SHP`, so `SdL_measurable` and `SHP_Fresh` needn't import projection:
  `tr_start`/`tr_total` and `tr_start_0` through `tr_total_fin`,
  `seq_trace_fields` through `seq_total`, `tr_prefix` through
  `tr_prefix_total`, `pow_tr_prefix`, `total_pow_mono`, `enat_le_SUP`,
  `pow_after_last`, `star_trace_prefix`, `star_trace_total`. Preserve
  dependency order: duration facts before sequence duration; prefix and
  sequence duration facts before loop duration. Leave `dlast_of_stuck` with
  `dproj_star`, its projection-specific hypothesis. `tr_last_at` is not a
  shared trace observer here: it is the projection's selector.
* New `SdL`: `dfdia` and `dfend` with their application/order facts; the
  “Pathwise rules” block (`dseq_eq` through `dfend_seq`), **lemma** `dcond`,
  `dfdia_pow`, `dind`, `dfdia_star_SUP`, `dfdia_dflow`, `dfdia_foplus` and
  `dfdia_frand_assign`. `dflow` is defined in `SHP`, its diamond equality
  here (`SdL` imports `SdL_Time`). Keep the `0 ≤ f` premise for the equality.
* `SdL_Projection`: the rest of the projection section (`tr_last_at`,
  `proj_trace`, `dproj`, `dagree` and all their facts, including
  `proj_prefix`, `dagree_eq`, `SHP_agree_sym`, `dagree_pow`,
  `dlast_of_stuck`, `dproj_star`, `proj_states` and `dproj_le`). Keep the
  time agreement/associativity/power facts from `SHP_Fresh_Star` as-is in
  `SHP_Time_Iteration` alongside its retained fresh-loop results;
  `SHP_pow_snoc` is essential to the projection because the time powers
  grow on the other side. Neither `dagree` nor `P_agree` is program equality.
* In `SdL_SDE_Trace`, before the unchanged `SdL_Dense_SDE` body, put the
  `context sdl_brownian` block from the continuous-evolution section of
  `SHP_Dense` (`dSDE`, `dSDE1`, equality/monotonicity facts). Keep
  `SDE_time` in `SdL_SDE_Sem_MD`, not `SdL_SDE_sem`: the latter provides
  scalar/reference proofs; its result types are `shp_time` too.

Final local imports below are in topological ROOT order; each row in column
1 is a `SdL` theory entry. `SdL_Base` (including its `base/` directory and
parent `Ito_Integral`) is unchanged. Preserve existing external imports
unless stated (`SHP` explicitly imports `HOL-Library.Extended_Nat`; no
reliance on an accidental enat import through the solver). The direct local
edges replace the headers, and each file basename must match its `theory`
command. All 37 present `SdL` theory entries are accounted for. The three
additional entries are the shared formula home and the two additional homes
needed to split the one old `SHP_Dense` into `SHP`, `SdL` and `SdL_Projection`.

| Final file/theory | From at HEAD | Direct local imports |
|---|---|---|
| `SHP_Time` | `SHP` plus time starts | — (same external imports as old `SHP`) |
| `SdL_Formula` | shared blocks above | `SHP_Time` (reuse library imports and syntax, no program mentions) |
| `SdL_Time` | remaining `SdL` | `SdL_Formula` |
| `SHP` | trace program blocks of `SHP_Dense` | `SHP_Time` |
| `SdL` | trace modality blocks of `SHP_Dense` | `SHP SdL_Time` |
| `SdL_prob` | unchanged theory name | `SdL_Time` |
| `SdL_Time_measurable` | `SdL_measurable` | `SdL_prob` |
| `SdL_measurable` | `SdL_Dense_measurable` | `SdL SdL_Time_measurable` |
| `SdL_SDE` | unchanged theory name | `SdL_Time_measurable` |
| `SdL_SDE_MD` | unchanged theory name | `SdL_SDE` |
| `SdL_SDE_sem` | unchanged theory name | `SdL_SDE` |
| `SdL_SDE_Kernel_MD` | unchanged theory name | `SdL_SDE_MD SdL_SDE_sem` |
| `SdL_SDE_Sem_MD` | unchanged theory name | `SdL_SDE_Kernel_MD` |
| `SdL_SDE_Measurable_MD` | unchanged theory name | `SdL_SDE_Sem_MD` |
| `SdL_SDE_Ville_MD` | unchanged theory name | `SdL_SDE_Measurable_MD` |
| `SdL_SDE_Scalar` | unchanged theory name | `SdL_SDE_Ville_MD` |
| `SHP_Fresh_Time` | `SHP_Fresh` | `SdL_SDE_Scalar` |
| `SdL_SDE_Fresh_MD` | unchanged theory name | `SHP_Fresh_Time SdL_SDE_Ville_MD` |
| `SHP_Time_Iteration` | `SHP_Fresh_Star` less comparison cluster | `SHP_Fresh_Time SdL_SDE_Fresh_MD` (keep old edges initially) |
| `SdL_Projection` | projection blocks of `SHP_Dense` | `SdL SHP_Time_Iteration` |
| `SdL_SDE_Trace` | `SdL_Dense_SDE` plus SDE lift block | `SdL_measurable SdL_SDE_Scalar` |
| `SdL_box` | `SdL_Dense_box` | `SdL_SDE_Trace` |
| `SHP_Fresh` | `SHP_Dense_Fresh` | `SdL_SDE_Trace SdL_SDE_Fresh_MD` |
| `SHP_Fresh_Model` | unchanged theory name | `SHP_Fresh_Time` (locale/model only; no need for trace theory) |
| `SdL_Fresh_SDE` | `SdL_Dense_Fresh_SDE` | `SHP_Fresh SdL_box` |
| `SdL_SDE_Rules_MD` | unchanged theory name | `SdL_SDE_Fresh_MD SdL_Fresh_SDE` |
| `SdL_Time_example` | `SdL_example` | `SdL_SDE_Scalar` |
| `SdL_Time_example_2D` | `SdL_example_2D` | `SdL_Time_example SdL_SDE_Rules_MD` |
| `SdL_example` | `SdL_Dense_example` | `SdL_Time_example SdL_SDE_Trace` |
| `SdL_example_2D` | `SdL_Dense_example_2D` | `SdL_example SdL_Time_example_2D` |
| `SdL_Time_thermostat` | `SdL_thermostat` | `SdL_SDE_Scalar` |
| `SdL_thermostat` | `SdL_Dense_thermostat` | `SdL_Time_thermostat SdL_SDE_Trace` |
| `SdL_Platzer_Equiv` | unchanged theory name | `SdL_Time` |
| `SdL_Platzer` | `SdL_Dense_Platzer` | `SdL_Platzer_Equiv SdL_Projection SdL_Time_example SHP_Fresh` |
| `SdL_Fresh_example` | `SdL_Dense_Fresh_example` | `SdL_example SdL_Fresh_SDE SdL_prob` |
| `SdL_Fresh_example_2D` | `SdL_Dense_Fresh_example_2D` | `SdL_Fresh_example SdL_example_2D` |
| `SdL_Fresh_thermostat` | `SdL_Dense_Fresh_thermostat` | `SdL_thermostat SdL_Fresh_SDE` |
| `SdL_Fresh_loop` | `SdL_Dense_Fresh_loop` | `SdL_Fresh_thermostat` |
| `SdL_Fresh_horizon` | `SdL_Dense_Fresh_horizon` | `SdL_Fresh_loop SdL_SDE_Rules_MD` |
| `SdL_Fresh_thermostat_clock` | `SdL_Dense_Fresh_thermostat_clock` | `SdL_Fresh_horizon` (keep `Ito_Integral.Ito_Dynkin_Vector_Extras`) |

Dependency details to check at the split:

* `SdL_Time_measurable` still houses `sdl_space`, `option_measure`,
  `sdl_measurable` and the time predicates. `sup_interval_measurable` in the
  trace measurability theory actually constructs a `shp_time` and invokes
  `fdia_measurable` from `SdL_prob`; keep that proof, not a second countable
  reduction. Moving core declarations out of the old deep import can expose
  a formerly transitive library fact or simp rule: add the narrow actual
  import or reference the already-proved fact; don't widen the graph to pull
  SDE back into `SHP` or retry proof search on working proofs.
* `SHP_Fresh_Time` supplies `clocked`, `restart_event`, `fresh_end_clocked_run`
  and `fresh_end_clocked_null` for `SdL_SDE_Fresh_MD`; the dense fresh
  construction uses its `fresh_end_SDE` via `dfresh_end_dflow`. Therefore
  `SdL_SDE_Fresh_MD` must not import the promoted `SHP_Fresh`, and
  `SdL_SDE_Rules_MD` stays a mixed leaf above `SdL_Fresh_SDE`, not an import
  of `SdL_SDE_Trace`. Keep `dSDE_fresh_eq` as the explicit time/trace adapter.
* `SdL_Platzer_Equiv` keeps `φ`, `ψ`, `ξ`, `ζ`, `P_*`, and all exact `φ_*` /
  `ξ_fdia` time statements. `SdL_Platzer` retains each `φ_dproj_*`, the
  freeze/draw/choice bridges, and the lower bound/strictness; it imports
  `SdL_Time_example` for `SdL_example` dataspace **and** `fdia_seq_discrete`
  (`old_two_assign` also uses time `assign_time`). Preserve agreement for
  projected constructors, exact equality for `dproj_cond`, and the sign
  and starting premises where present. `platzer_strict`: time result 20,
  trace result at least 30, from assignment to 30 followed by assignment
  to 20. Do not use exact `φ_star` in place of the conditional projection.
  In the projection theory introduction, two skips are not a strict
  witness for failure of raw sequence equality. Use a failed test followed
  by skip: both stop at 0, but at time 1 the projection of the composite
  reads `Some k` from the failed test's segment outside its duration, while
  the composite of the projections returns `None` because the first time
  program has no endpoint. This is a prose correction, not a change to the
  agreement theorem. Check the witness in a scratch theory before replacing
  the prose and note the corrected witness alongside SOUNDNESS #24 (the
  distinction is outside the run, not a new semantics).
* Old example theories are not dead demos. The scalar trace example uses
  `SdL_example_sde` and its calculus; the trace 2-D examples use the shared
  lens/coefficients and `example_2d_generator`, `example_2d_c2`. The fresh
  thermostat extends `thermostat_sde`; the trace thermostat reuses its
  scalar calculus. Keep the old proofs and their dataspace/locale and fact
  names unless an explicitly mapped identifier changes.

## 4. Landings and acceptance checks

1. **Comparison deletion only**, at existing paths: prove nothing new.
   Audit the complete deleted command family and prose references. IC2
   `SHP_Fresh_Star` and `SdL_Dense_Platzer` (covers comparison's former
   parent and the live time star/Platzer proofs); keep ROOT unchanged.
2. **Vacate the time names**: split `SdL_Formula` / `SdL_Time`, move old
   `SHP` to `SHP_Time`, move `SHP_starts_time` alongside time observers;
   rename time symbols and time notation, including usages in the *still*
   `*_Dense*` files. Move old time measurable, fresh, iteration and example
   theories to their table names in the same import/ROOT edit as their
   consumers. Leave trace declarations, `;\<^sub>D` and all trace rule names
   as-is in this landing. IC2 time core, `SdL_SDE_Scalar`,
   `SdL_SDE_Fresh_MD`, `SdL_Platzer_Equiv`, `SdL_Dense_Platzer`,
   `SdL_SDE_Rules_MD` and the fresh clock. This isolates time-side notation
   and generated-name failures from trace edits.
3. **Split and promote**: move the blocks with the old trace spellings
   first; adjust imports/ROOT in the same edit. Then do a distinct
   token/fact rename pass for the trace names and plain notation. First
   check `SHP`, `SdL`, and `SdL_measurable`; next `SdL_Projection`,
   `SdL_Platzer`, `SdL_SDE_Trace`, `SdL_box`, `SHP_Fresh`,
   `SdL_SDE_Rules_MD`; then the examples/thermostats. Keep theorem statements
   verbatim modulo the map and use the original proofs; for ambiguous fact
   resolution check `ic2 query entities` / `state-at` and qualify by owner or
   add type annotations rather than replace tactics wholesale. Check
   qualified/locale facts (*including inherited `sde` facts*) separately.
   For the two parses, a scratch importer can use explicit program types
   in `term` checks and `thm` the semantic regressions listed below. Compare
   old vs new declaration texts under an inverse one-to-one map
   (normalise notation, theory qualification and whitespace; keep term /
   fact occurrences distinct). Audit unique headers, local import
   resolution and acyclicity, and exact ROOT membership; grep old paths,
   retired names and old mixfixes in tracked `.thy`/ROOT. No additional
   theorem deletions, premise changes, or alias layers are needed.
4. **Integration and docs**: README should show the actual public import
   paths and a time/trace notation and symbol key, not say `SHP`/`SdL` are
   time theories. PLAN 7.6 records steps and evidence after checks; correct
   “outside ROOT” / “add new theories” and the stale T12 status where they
   describe the current tree, without rewriting historical milestone
   designs. Refresh theory prose and active SOUNDNESS fixes to the new
   theory/symbol names (especially #24–27 and #39–41, old names remain where
   documenting the original witness). Existing entries record the semantic
   changes being promoted; add no new numbered entry for pure moves and
   renames, and do not renumber existing entries. If any witness, hypothesis,
   or denotation must change, stop: that is not this design and needs a
   documented soundness decision. The design-only task leaves these files
   and the existing untracked `RESUME.md` untouched.

**Validation to run when implementation is authorized.** Follow `AGENTS.md`
from the actual project root; inspect wrapper configuration (`proof.sh
config`), pin development to Isabelle2025-2 and its AFP, use dedicated
`IC2_SERVER` and the upstream `SdL_Base` heap, with `threads=2`. Check Windows
host free memory before start, reuse a suitable idle server across proof
attempts, wait for `state=ready`, and confirm an intentionally broken scratch
source on this server fails (then remove it). After renaming files, recheck
canonical on-disk paths with the new headers/imports; don't count a stale
PIDE node or an old `SdL` heap. Use absolute theory paths with `ic2 check
--command-timeout 10`, wait for terminal `ok`, and use the cached I/R loop
for any failing proof, not repeated full builds. For final acceptance check
**every ROOT theory** in `SdL` (one check in flight), query diagnostics and
`ic2 query sorry` for each loaded path; confirm no admitted commands, axioms
or `quick_and_dirty` were introduced. Check/log specifically:

* type resolution for `SHP_seq` vs `SHP_seq_time`, `SdL_fdia` vs
  `SdL_fdia_time`, `SDE`/`SDE1` and fresh versions vs their time versions,
  and both notations, with `dflow` / `dproj` on opposite sides;
* `seq_cont`, `dtest_seq`, `dfend_test` and `dfend_assign`,
  `dfdia_star_SUP`, trace measurability/boxes; `φ_star`, `dproj_star`,
  `φ_freeze_star`, `platzer_fdia_le`, `platzer_strict`; and the generic
  bridges' starts, defined-before-stop and sign premises;
* `SdL_SDE_Scalar`'s interpretation, `SDE_md_ae_ref`, random-start Ville,
  `fresh_end_SDE_md`, the MD trace/fresh differential and box rules;
  `example_2d_ok`, `dexample_2d[_fails]`, `dfexample_2d[_fails]`,
  `dfsystem_upto_bound`, `dfsystem_upto_safe`, `dfsystem_SUP`,
  `dfsystemT_bound` and `dfsystemT_bound_explicit` (clock guard remains
  open `clock < T`). Keep these as existing regressions; no new permanent
  test theory is required for a name and import switch.

Stop idle IC2 before the release build. Run once with Isabelle2026 and only
matching AFP, e.g. the equivalent of:

```sh
"$HOME/fv/toolchains/isabelle/Isabelle2026/bin/isabelle" build -j 1 -o threads=2 \
  -d "$HOME/fv/toolchains/afp-2026/thys" \
  -d "$HOME/fv/src/isabelle-utp/Shallow-Expressions/Z" \
  -d ../Brownian_Motion -d ../Ito_Integral -d . SdL
```

Record exact terminal dev/release outcomes and inspect the final diff; if
no proof has changed, any non-mechanical statement diff is a failed gate.

## Approval points

* Approve “delete” as **remove the old public names** for the live time
  helpers, with full deletion only of the orphan comparison cluster. A
  literal hard-delete of the live predicates, or deletion of the time star
  and associated time-equality APIs, is not the same migration.
* Approve the proposed public spelling/notation and theory map (especially
  trace `SDE`/`SDE_fresh`, which displace T12's time names, and the absence
  of deprecated-import shims). If external clients need old theory paths,
  agree their migration separately; a shim cannot make a time `shp` and a
  trace `shp` mean the same thing. Do not broaden this into a blanket
  stripping of `d`/`df` prefixes or a scalar/MD consolidation.

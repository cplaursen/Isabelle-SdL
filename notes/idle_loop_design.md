# Idle loops: design (PLAN Decision 22, item 2; SOUNDNESS #22)

Status: design pass, 2026-12-10, at `8cbcbd3`. No ROOT theory was edited.
Scratch (IC2 `ok` on `sdl_s`, Isabelle2025-2, imports `SdL_Superdense.SdL_measurable`):
`/tmp/claude-1000/s/398945433458/scratchpad/idle/Idle_Scratch.thy`. It defines the new loop
`SHP_star_i` beside the current `SHP_star` and proves the key lemmas. Six routine ports are
left as `sorry`: `states_dstar_i`, `ind_i`, `star_trace_i_prefix`, `star_trace_i_total`,
`dshp_rcont_star_i` and the trivial `dfdia_skip_star_both`.

## 1. The problem as it stands

The brief says `⟨skip*⟩ f = 0`. That was true before Phase 7 and is still true for the
**time-only** star: `SHP_star_time` is undefined at time 0, so `⟨skip*⟩ₜ f = 0` for `f ≥ 0`.
In the superdense semantics, the initial state is visible (#24, #26, last bullet), so
`⟨skip*⟩ f = f`. The superdense defect is in the **end** of the run:

- `SHP_star α` ends only after a power whose end state makes the body block at once (`dlast`).
  Otherwise it is the limit of the powers and does not end.
- An idle body never blocks, so `skip*` has infinitely many point segments at time 0 and
  `tr_fin = None`. Proved in scratch: `skip_star_old_no_end`, `dfend_skip_star_old`
  (`dfend (skip*) f = ⊥`).
- The run never reaches what follows the loop. For example,
  `⟨skip* ; x := 1⟩ x = 0` from `x = 0`, because `x := 1` is never reached.
  `dfend_box (skip*) f = ⊤`.
- The original development had `⟨skip*⟩ f = f`, and the loop ended in the initial state.

## 2. Candidates

Notation: `I_α(k, ω)` means "from `k` under `ω`, the body ends in `k`, and every segment of its
run has duration 0" (`SHP_idles`, §4).

### (a) Fixpoint exit (chosen)

For a fixed outcome a trace program is a function of its start state. If iteration `m + 1`
starts in `k'`, ends in `k'`, and takes zero time, then every later iteration repeats the same
run. The loop therefore ends after that iteration, at power `m + 1`, in `k'`. The loop keeps
power `m + 1`, not power `m`, so that it still visits every state the limit visits. For
example, the body `x := x+1 ; x := x-1` passes through `x+1`. Consequences:

- The set of visited states is unchanged: `tr_states (star) = ⋃ₙ tr_states (powₙ)`.
  So the diamond, `ind`, `dfdia_star_SUP`, boxes and every example bound are unchanged.
- Only `tr_fin`, `tr_len` and the shape of the trace change, and only on runs that reach an
  idle iteration.

**Fresh skew product.** A fresh program is `(unit, 's × 'a) shp`, so the "state" is the pair
(state, remaining outcome). "Consumes no randomness" means that the end pair equals the start
pair. The pair is `(k', δᵐ ω)` after `m` draws in zero time, since `θ 0 = id` (`θ_0`).
Hence:
- An iteration that draws nothing idles iff its state part returns and its time is zero.
- An iteration that draws `m ≥ 1` times idles only on `δᵐ`-fixed outcomes. In the canonical
  model these are the m-periodic draw streams: a null set, but not empty.
- In the time-only skew layer (`clocked`), a zero-time outcome shift `θ 0` is the identity,
  so zero-time clocked runs never disturb the outcome.

No outcome-dependent choice is made: the criterion is the generic one, applied at the pair type.

Values:

| program | current | (a) |
|---|---|---|
| `⟨skip*⟩ f` | `f` | `f` |
| `dfend (skip*) f` | `⊥` | `f` |
| `⟨(x := x)*⟩ f` | `f` | `f` |
| `dfend ((x := x)*) f` | `⊥` | `f` |
| `⟨skip* ; x := 1⟩ x` at `x = 0` | `0` | `1` |
| `⟨(?b ; α)* ; ?¬b⟩ f`, `dfend` of it | – | unchanged |

Why guarded while loops are unchanged:
- Where `b` fails, `?b ; α` blocks at once (`dlast`), exactly as now.
- Where `b` holds and `α` idles, the new loop ends in that state, and then `?¬b` blocks.
  The visited states are the same as before, and there is still no end.

Breakage, repair, and effects on measurability and Platzer: §6.

### (b) Exit when iterations become stationary

The criterion: the end states of the powers are eventually constant, and the powers add no time.

- **Non-fresh layer.** For fixed `ω`, this is (a). If `fin(powₙ) = fin(powₙ₊₁) = k'` with zero
  added time, then the iteration from `k'` idles. Conversely, an idle iteration makes
  everything after it constant. Same values, and the same lemma impact.
- **Fresh layer, comparing whole pairs.** Again (a).
- **Fresh layer, comparing only the state part.** Ill-defined. `(draw)*` has a constant state
  and zero time, but the outcomes `δⁿ ω` have no limit, so there is no end pair to put in
  `tr_fin`.

So (b) either coincides with (a) or does not give a semantics. Rejected as a separate option.

### (c) Keep the semantics and add derived rules

- No rule can make `⟨skip* ; x := 1⟩ x = 1` or `dfend (skip*) f = f` true, because both are
  false in the current model. Derived rules can only restate the divergence, for example
  `dfend (α*) f = ⊥` when `α` idles at a reachable end state.
- No lemma breaks.
- #22 stays open, and `α* ; β` remains unusable after a loop that reaches a fixpoint, for
  example `(x := min (x+1) 3)* ; β`.

Rejected: it does not address the defect.

### (d) Variants considered

- **(d1) Stutter exit.** "Idle" means the iteration visits only `k'`, and the loop ends at
  power `m`.
  - Pros: the stop event is in the past of power `m`, so the fresh proof needs no nested pasts.
  - Cons: less general. `x := x+1 ; x := x-1` would still diverge, against Decision 6. The
    proof saving is small (§5, lemma `dfresh_end_pow_chain`).
- **(d2) End on an eventually periodic sequence of end states.** Period > 1, for example
  `x := 1 - x` at time 0. There is no canonical end state, so this stays divergent, like dTL's
  non-terminating runs.
- **(d3) Make the time-only star idle-aware as well.** See §7. Deferred to the user: it
  restores `⟨skip*⟩ₜ f = f` in the projection target, and it costs a rework of the
  time-layer loop lemmas.

## 3. Decision

Adopt **(a)** in the superdense core (`SHP_star`). Leave the time-only star `SHP_star_time`
unchanged (§7).

Implement it by replacing `dlast` with `dstop` (`dlast` or "first idle") in `star_trace`.
`dlast` itself is unchanged.

The visited states, and so every diamond and box result, are unchanged. The end and the trace
shape change only on runs that reach an idle iteration.

Three premises are added, each with a witness (§8):
- measurability of the idle event, on the loop's measurability lemmas;
- idling reads only the state, on `dfresh_end_star`;
- the body never idles, on `dproj_star`.

## 4. Definitions (Superdense/SHP.thy, replacing the star block)

Type-checked in the scratch theory as `SHP_star_i`/`star_trace_i`; the final names are below.

```isabelle
text ‹ The body idles from k: it ends in k and every segment of its run has duration 0. By
  determinism for a fixed outcome, every later iteration repeats this run. In the fresh skew
  product the state is the pair of state and remaining outcome, so an idle iteration also
  leaves the outcome unchanged: it consumes no randomness. ›

definition SHP_idles :: "('a, 's) shp ⇒ 's ⇒ 'a ⇒ bool" where
"SHP_idles α k ω ⟷ tr_fin (SHP_trace α k ω) = Some k ∧
   (∀j. enat j ≤ tr_len (SHP_trace α k ω) ⟶ tr_dur (SHP_trace α k ω) j = 0)"

text ‹ The n-th power ends in a state from which the body idles. ›

definition didle :: "('a, 's) shp ⇒ 's ⇒ 'a ⇒ nat ⇒ bool" where
"didle α k ω n ⟷ (∃k'. tr_fin (SHP_trace (SHP_pow n α) k ω) = Some k' ∧ SHP_idles α k' ω)"

text ‹ The loop may stop at power n: the body blocks at once after it (dlast), or power n
  took an idle iteration. The loop stops at the least such n. ›

definition dstop :: "('a, 's) shp ⇒ 's ⇒ 'a ⇒ nat ⇒ bool" where
"dstop α k ω n ⟷ dlast α k ω n ∨ (∃m. n = Suc m ∧ didle α k ω m)"

definition star_trace :: "('a, 's) shp ⇒ 's ⇒ 'a ⇒ 's trace" where
"star_trace α k ω =
  (if ∃n. dstop α k ω n then SHP_trace (SHP_pow (LEAST n. dstop α k ω n) α) k ω
   else Trace ⟨…limit of the powers, unchanged…⟩ (⨆m. tr_len (SHP_trace (SHP_pow m α) k ω)) None)"
```

`SHP_star`, `dstar_rep` and `wf_star_trace` keep their text, with `dlast` replaced by `dstop`
in the proof of `wf_star_trace`. Proved in scratch.

## 5. New and changed lemma statements

✓ = proved in scratch; s = stated in scratch with `sorry` (routine port); t = text only
(the theory is above the `sdl_s` heap).

### SHP.thy

New:
- ✓ `didle_Suc`: `didle α k ω m ⟹ tr_fin (pow (Suc m)) = tr_fin (pow m)` and `didle α k ω (Suc m)`.
- ✓ `didle_after`: `didle α k ω m ⟹ m ≤ n ⟹ tr_fin (pow n) = tr_fin (pow m) ∧ didle α k ω n`.
- ✓ `dlast_not_didle`: `dlast α k ω N ⟹ ¬ didle α k ω m`. Blocking and idling exclude each
  other along a run.
- ✓ `dstop_dlast`: `∃n. dlast α k ω n ⟹ dstop α k ω = dlast α k ω`.
- `dstop_no_idle`: `(⋀k'. ¬ SHP_idles α k' ω) ⟹ dstop α k ω = dlast α k ω`. Scratch:
  `star_trace_i_no_idle`; corollary `SHP_star_i_no_idle`, "a body that never idles has the old
  loop".
- ✓ `star_trace_no_didle`: `¬(∃m. didle α k ω m) ⟹` the trace is the dlast/limit trace, pointwise.
- ✓ `dstar_idle`: `didle α k ω m ⟹ (⋀m'. m' < m ⟹ ¬ didle α k ω m') ⟹ SHP_trace (SHP_star α) k ω = SHP_trace (SHP_pow (Suc m) α) k ω`.
- ✓ `idles_total`: `SHP_idles α k ω ⟹ tr_total (SHP_trace α k ω) = 0`.
  Place it after `tr_total`.
- ✓ `pow_after_idle`: `didle α k ω m ⟹ m ≤ n ⟹` the total and the end of `pow n` equal those
  of `pow m`.
- ✓ `states_pow_idle`: `didle α k ω m ⟹ m < n ⟹ tr_states (pow n) ⊆ tr_states (pow (Suc m))`.
- ✓ `idles_skip`: `SHP_idles SHP_skip k ω`.
- ✓ `idles_assign_id`: `SHP_idles (SHP_assign (λk. k)) k ω`.
  Optionally generalise to `SHP_idles (SHP_assign σ) k ω ⟷ σ k = k`.
- ✓ `star_idles_at_once`: `SHP_idles α k ω ⟹ SHP_trace (SHP_star α) k ω = SHP_trace (SHP_pow 1 α) k ω`
  and `tr_fin (SHP_trace (SHP_star α) k ω) = Some k`.

Changed hypothesis (own lemmas, not inherited): s `star_trace_prefix` and s `star_trace_total`.
The hypothesis `¬(∃n. dlast …)` becomes `¬(∃n. dstop …)`. Only the case split in the proof changes.

Same statement: s `states_dstar` (True branch: a power), `states_pow_last`, `pow_after_last`,
`states_dblocks`.

### SdL.thy

- Same statement: ✓ `dfdia_star_SUP`. The proof adds an idle case via `states_pow_idle` and
  `dstar_idle` (scratch `states_pow_star_i_idle`).
- Same statement: s `ind` (the proof uses only `states_dstar`).
- New: ✓ `dfend_skip_star`: `app_sdl (dfend (SHP_star SHP_skip) f) k ω = app_sdl f k ω`.
  Scratch: `dfend_skip_star_new`, plus `dfend_assign_id_star_new`.
- New, optional: `dfend_star_idle`, which gives `dfend` at an idle exit:
  `SHP_idles α k ω ⟹ app_sdl (dfend (SHP_star α) f) k ω = app_sdl f k ω`.

### SdL_measurable.thy (context `sdl_space`)

Idle premise (abbreviated `I` below):
`Measurable.pred (S ⊗⇩M M) (λ(k, ω). SHP_idles α k ω)`

- New ✓ `didle_pred`: `shp_measurable α ⟹ I ⟹ K ∈ N →⇩M S ⟹ W ∈ N →⇩M M ⟹ Measurable.pred N (λx. didle α (K x) (W x) n)`.
- New ✓ `dstop_pred`: same premises, conclusion for `dstop`.
- New ✓ `idles_pred_never`: `(⋀k ω. ¬ SHP_idles α k ω) ⟹ I`.
- New ✓ `idles_pred_diag`: `shp_measurable α ⟹ Measurable.pred (S ⊗⇩M S) (λ(x, y). x = y) ⟹ I`.
  Any countably separated state space qualifies, for example Borel ℝⁿ or records of them.
- Changed hypothesis: `dstar_limit` (`¬∃ dstop`). `dstar_fields` (`dlast` → `dstop`) ✓.
- Same statement: `dstar_last`. Proof: `dstop_dlast`; scratch `dstar_i_last` ✓.
- Same statement: s `dshp_rcont_star` (the True branch is a power).
- **Changed** ✓, premise `I` added: `dstar_seg_measurable`, `dstar_dur_measurable`,
  `dstar_len_measurable`, `dstar_fin_measurable`, and
  `dshp_measurable_star: shp_measurable α ⟹ I ⟹ shp_measurable (SHP_star α)`.
  The scratch proofs are the current ones with `dlast_pred` replaced by `dstop_pred`.
- Update the theory text: "The loop needs no premise on SHP_blocks or dlast" must now name
  the idle premise.

### Fresh/SHP_Fresh.thy (context `sdl_fresh_base`)

- New ✓ `didles_by_state`:
  `didles_by_state α ⟷ (∀k ω ω'. SHP_idles α (k, ω) () ⟷ SHP_idles α (k, ω') ())`.
- New ✓ `didles_by_state_never`: `(⋀z. ¬ SHP_idles α z ()) ⟹ didles_by_state α`.
- **Changed** `dfresh_meas_star`. Scratch ✓ `dfresh_meas_star_i`, stated through
  `sdl_space.shp_measurable (count_space UNIV) (S ⊗⇩M M)`:
  ```isabelle
  lemma dfresh_meas_star:
    "dfresh_meas α ⟹ {z ∈ space (S ⊗⇩M M). SHP_idles α z ()} ∈ sets (S ⊗⇩M M) ⟹ dfresh_meas (SHP_star α)"
  ```
- Same statement: `dconsumes_star`. Port the case split to `dstop`; the True branch is a power.
- New (t) `dfresh_end_pow_chain`: nested pasts for the powers.
  ```isabelle
  lemma dfresh_end_pow_chain:
    assumes "⋀k. k ∈ space S ⟹ ∃P. dfresh_end P α k" "dfresh_meas_pos α" "k ∈ space S"
    shows "∃R. ∀n. dfresh_end (R n) (SHP_pow n α) k ∧ sets (R n) ⊆ sets (R (Suc n))"
  ```
  Proof: primrec with `SOME`, using `dfresh_end_seq`. Its conclusion
  `sets P ⊆ sets R` gives the nesting.
- **Changed** (t) `dfresh_end_star`:
  ```isabelle
  lemma dfresh_end_star:
    assumes fa: "⋀k'. k' ∈ space S ⟹ ∃P. dfresh_end P α k'" and ma: "dfresh_meas α"
      and mi: "{z ∈ space (S ⊗⇩M M). SHP_idles α z ()} ∈ sets (S ⊗⇩M M)"
      and bs: "dblocks_by_state α" and is: "didles_by_state α" and k: "k ∈ space S"
    shows "∃R. dfresh_end R (SHP_star α) k"
  ```
  Proof plan (O):
  - Use the nested pasts `Rn`.
  - The stop events are `Bn n = {dstop n ∧ ∀n' < n. ¬ dstop n'}`. They are disjoint by
    construction; `dlast_unique` is no longer needed.
  - `{dlast n'} ∈ Rn n'` as now. The idle part, `{didle m} = {pow m ends ∧ end state ∈ Itk}`,
    is in `Rn m`. Here `Itk = {x ∈ space S. SHP_idles α (x, ω0) ()}`, which is in `sets S`
    (from `mi` and `is`, built like `Stk`).
  - By nesting, `Bn n ∈ Rn n`.
  - On `Bn n` the loop's trace is `pow n`, so `loop_tr`, `stopped`, `ends_Bn` and the
    independence sum carry over with `Bn` redefined.
- New (t) `dfresh_end_star_no_idle`: the old premise list plus `⋀z. ¬ SHP_idles α z ()`.
  Corollary via `idles_pred_never` and `didles_by_state_never`.

### Fresh/SdL_Projection.thy, Platzer/SdL_Platzer.thy

**Changed** (t) `dproj_star` and `φ_dproj_star`, each with an added premise:
```isabelle
lemma dproj_star:
  "(⋀k ω. tr_fin (SHP_trace α k ω) = None ⟹ tr_total (SHP_trace α k ω) = 0 ⟹ SHP_blocks α k ω) ⟹
   (⋀k ω. ¬ SHP_idles α k ω) ⟹
   dagree (dproj (SHP_star α)) (SHP_star_time (dproj α))"
```
Proof: rewrite with `dstop_no_idle`; then the current proof is unchanged, since every
`star_trace_def` unfolding yields the old expression. Update the SdL_Platzer header text.

## 6. Affected lemmas across the sessions, with repair plan

| Session / theory | Lemma | Change | Repair | Tag |
|---|---|---|---|---|
| Time (all) | `SHP_star_time`, `loop_last_time`, `ind_time`, `shp_measurable_star`, `shp_rcont_star` | none (§7) | – | – |
| Superdense/SHP | `star_trace` (def), `wf_star_trace`, `states_dstar` | def `dlast` → `dstop`; same statements | mechanical | S |
| Superdense/SHP | `star_trace_prefix`, `star_trace_total` | hypothesis `¬∃ dstop` | mechanical | S |
| Superdense/SHP | new block §5 | new | copy from scratch | S |
| Superdense/SdL | `ind`, `dfdia_star_SUP` | same statements | add idle case (scratch) | S |
| Superdense/SdL | `dfend_skip_star`, `dfend_star_idle` | new | scratch | S |
| Superdense/SdL_measurable | `dstar_limit`, `dstar_fields` | hypothesis/text `dstop` | mechanical | S |
| Superdense/SdL_measurable | `dstar_last`, `dshp_rcont_star` | same | `dstop_dlast`; case split | S |
| Superdense/SdL_measurable | `didle_pred`, `dstop_pred`, `idles_pred_never`, `idles_pred_diag` | new | scratch ✓ | S |
| Superdense/SdL_measurable | `dstar_*_measurable`, `dshp_measurable_star` | + premise `I` | scratch ✓ | S |
| SDE/SdL_box | `dfbox_star`, `dfbox_ind` | same | none (via `dfdia_star_SUP`, `ind`) | – |
| SDE (other) | – | none | – | – |
| Fresh/SHP_Fresh | `dconsumes_star` | same | case split on `dstop` | S |
| Fresh/SHP_Fresh | `dfresh_meas_star` | + idle-set premise | one line plus premise conversion (scratch ✓) | S |
| Fresh/SHP_Fresh | `didles_by_state(_never)`, `dfresh_end_pow_chain` | new | §5 | S |
| Fresh/SHP_Fresh | `dfresh_end_star` | + `mi`, + `didles_by_state` | new proof (§5) | **O** |
| Fresh/SHP_Fresh | `dfresh_end_star_no_idle` | new | corollary | S |
| Fresh/SHP_Fresh_Time, SHP_Time_Iteration, SdL_Fresh_SDE, SdL_SDE_Rules_MD, models | – | none (time layer / no loops) | – | – |
| Fresh/SdL_Projection | `dproj_star` | + no-idle premise | `dstop_no_idle` rewrite | S |
| Examples (all) | `dfresh_star_bound`, `dfdia_star_horizon`, `dfsystem_*`, thermostats, `SdL_Time_*` | none | – (they use `dfdia_star_SUP`, `seq_eq` and powers) | – |
| Platzer/SdL_Platzer_Equiv | `P_star`, `φ_star` | none (time layer) | – | – |
| Platzer/SdL_Platzer | `φ_dproj_star` | + no-idle premise | pass through | S |
| Syntax | `LOOP`, `SdL_Syntax_Examples` | none (`LOOP` is `SHP_star`) | – | – |

Measurability, in summary:
- `dshp_measurable_star` and `dfresh_meas_star` need the idle event to be measurable. This
  premise is necessary (§8, first witness).
- It holds automatically when the body never idles, or when the state space has a measurable
  diagonal. The canonical fresh model does not: the product σ-algebra on paths is not
  countably separated. For fresh bodies, discharge it per body, usually through "never idles".
- `dshp_rcont` (`dshp_rcont_star`) and `dfdia_sdl_measurable` are unchanged.
- No current theorem applies `dshp_measurable_star`, `dfresh_meas_star`, `dfresh_end_star`
  or `dproj_star` to a concrete loop. No example changes.

## 7. The time-only star (deferred option d3)

`SHP_star_time` keeps `⟨skip*⟩ₜ f = 0`. This is the #22 behaviour, now limited to the
projection target.

Option d3 would add a third branch to the time star at its final instant, with a predicate
`loop_idle_time`: "power n reaches t in k' with stop time t; the body from k' has time 0 and
state k' at 0". Then `dproj_star` would keep its current statement. Cost:
- `SHP_process_star` (statement);
- `shp_measurable_star` (time; new premise);
- `P_star`/`φ_star` (new branch);
- `freeze_star`, `consumes_star`, `fresh_meas_star` (premise);
- `fresh_end_star` with `SHP_star_ends`/`SHP_star_blocked` in `SHP_Time_Iteration` (O).

No SdL theorem needs it. Recommendation: do not port unless the user wants Platzer's
projection of idle loops to end. Record this as a user decision.

## 8. SOUNDNESS #44 (text to add)

```markdown
### 44. Semantic change: idle loops end (fixpoint exit) (PLAN Decision 22, item 2; updates #22)
- Original: `⟨skip*⟩ f = f`, ending in the initial state (#22). After #21/#22 the time-only loop
  diverged at an idle final instant (`⟨skip*⟩ₜ f = 0`). The superdense loop (#24, #26) sees the
  initial state, so `⟨skip*⟩ f = f`, but it still diverged: the end and what follows the loop
  were lost.
- Problem: an idle body never blocks, so `SHP_star` took infinitely many zero-time
  iterations and never ended, although by determinism (fixed outcome) every iteration after an
  idle one repeats it.
- Witness: `dfend (SHP_star SHP_skip) f = ⊥` (old) and `= f` (new) (`dfend_skip_star`).
  `⟨skip* ; x := 1⟩ x` from `x = 0`: old `0`, new `1`. Likewise `(x := x)*`.
  The diamond of the loop itself is unchanged (`⟨skip*⟩ f = f` before and after).
- Fix: `SHP_idles α k ω`: the body ends in `k` with zero duration. In the fresh skew product
  this also fixes the remaining outcome, so the iteration consumes no randomness. The loop
  stops at the least power `n` with `dstop`: the body blocks at once after `n` (`dlast`), or
  power `n` took an idle iteration (`didle`). After an idle exit the loop is the power that
  took the idle iteration. So the loop visits exactly the states of its powers, and `ind`,
  `dfdia_star_SUP`, `dfbox_star`, `dfbox_ind`, `dshp_rcont_star`, `dconsumes_star` and every
  example keep their statements. Bodies that never idle have the old loop (`dstop_no_idle`).
- Statement changes (premises added; each premise is necessary):
  - `dshp_measurable_star`, `dstar_*_measurable`, `dfresh_meas_star`: the idle event is
    measurable. Witness without it: `S = M` = the reals with the countable–cocountable
    σ-algebra and the cocountable measure, and the body `x := ω` (`discrete_SHP (λk ω. Some ω)`).
    The loop stops at power 1 (`tr_len = 2`) if `k = ω` and at power 2 (`tr_len = 4`)
    otherwise. So `{tr_len = 2}` is the diagonal, which is not in `S ⊗ M`. Holds when the body never idles
    (`idles_pred_never`) or `S` has a measurable diagonal (`idles_pred_diag`).
  - `dfresh_end_star`: the idle event is measurable, and `didles_by_state` (idling reads only
    the state, as `dblocks_by_state` does for blocking). Witness without the latter, in the
    canonical model: the zero-time outcome map `e ω = (if U ω ≤ 1/2 then ω else h ω)`. Here
    `h` replaces the second draw `d` by `1 - d`, so it preserves `U` and the measure. The body
    `(k, ω) ↦ (k, e ω)` is fresh from every state with the trivial past, never blocks, and is
    measurable. Its loop idles at once when `U ≤ 1/2`. Otherwise it alternates between `ω` and
    `h ω` (up to a null set) and does not end. So the loop ends with probability 1/2, and its
    end outcome lies in `{U ≤ 1/2}`. `P(ends ∧ U(end) > 1/2) = 0 ≠ P(ends) · 1/2`. Under the old
    semantics this loop never ended, and the rule held vacuously.
    `dfresh_end_star_no_idle` keeps the old premise list for bodies that never idle.
    Limitation: a body that draws and can return to its start pair on a null set of outcomes
    (for example rejection sampling without a counter) violates `didles_by_state`. Lifting this
    to "almost surely" belongs with item 3 of Decision 22.
  - `dproj_star`, `φ_dproj_star`: the body never idles. Witness: `skip`. The projection of the
    new `skip*` ends in `k` at time 0, while `SHP_star_time (dproj skip)` is undefined there.
- Unchanged: the time-only loop `SHP_star_time` (it keeps `⟨skip*⟩ₜ f = 0`; it is the projection
  target only), `SdL_Platzer_Equiv`, the SDE and fresh time layers, `SdL_Syntax`.
- #22 is closed for the superdense semantics.
```

Also amend #22 with the line "Superseded for `SHP_star` by #44; still describes `SHP_star_time`".
Amend the last bullet of #26 with "see #44: `skip*` now ends".

## 9. PLAN text

Replace item (2) in Decision 22 by:

> (2) [design 2026-12-10, `notes/idle_loop_design.md`] idle loops `skip*` (SOUNDNESS #22):
> fixpoint exit in `SHP_star` (`SHP_idles`, `didle`, `dstop`); the time-only star is unchanged
> (option d3 deferred to the user); new premises on `dshp_measurable_star`, `dfresh_meas_star`,
> `dfresh_end_star`, `dproj_star` (SOUNDNESS #44).

Add Decision 23:

> 23. Decided 2026-12-10 (pending user approval): loops also end at a fixpoint. An iteration
>     that ends in its start state in zero time ends the loop; in the fresh skew product this
>     means the iteration also consumed no randomness. The loop keeps the idle iteration, so its
>     visited states and all diamond and box rules are unchanged. `SHP_star_time` keeps the old
>     behaviour. "Idling reads only the state" joins `dblocks_by_state` as a premise of
>     `dfresh_end_star`; item 3 should weaken both together.

README, design note on superdense time, last paragraph: replace "idle loops such as `skip*`
still diverge (#22)" with "idle loops such as `skip*` end at their fixpoint (#44)". Do the same
in the text of `SHP.thy` above `star_trace`, and in Decision 13's "Known limits".

## 10. Steps (S = Sonnet against fixed statements, O = Opus)

Server: steps 1–4 edit `Superdense/` and need an IC2 server on the **SdL_Base** heap,
registering the UTP, Brownian_Motion, Ito_Integral and SdL directories (AGENTS.md "Commands",
with `-l SdL_Base`). A server on `SdL_Superdense`, such as the current `sdl_s`, would treat
the edited theories as already loaded. The same server then processes `SDE/`, `Fresh/`,
`Platzer/` from source for steps 5–8. Steps 1–7 form one landing point: once step 1 lands,
the old proofs of `dfdia_star_SUP`, the star measurability lemmas, `dconsumes_star`,
`dfresh_end_star` and `dproj_star` no longer go through. Commit only after step 8. Step 0 may
land on its own.

0. **S** `dfresh_end_pow_chain` in `SHP_Fresh.thy`, placed after `dfresh_end_pow`. It is
   independent of the semantics.
   - Validation: IC2 check of `SHP_Fresh.thy`. A server on the `SdL_SDE` heap suffices if
     step 0 is done alone.
1. **S** `SHP.thy`: the definitions of §4, `star_trace` on `dstop`, the ports of
   `wf_star_trace`, `states_dstar`, `star_trace_prefix` and `star_trace_total`, and the new
   lemmas of §5 (copy from scratch, rename `_i`). Rewrite the `star_trace` text.
   - Validation: IC2 check of `SHP.thy` on the SdL_Base server. Plant an error once to confirm
     the server reprocesses it.
2. **S** `SdL.thy`: idle case of `dfdia_star_SUP` (scratch), `dfend_skip_star`,
   `dfend_star_idle`.
   - Validation: check `SdL.thy`; `ind` unchanged.
3. **S** `SdL_measurable.thy`:
   - `didle_pred`, `dstop_pred`, `idles_pred_never`, `idles_pred_diag` (scratch ✓);
   - `dstar_limit`/`dstar_fields`/`dstar_last` on `dstop`;
   - premise `I` on the four `dstar_*_measurable` and on `dshp_measurable_star` (scratch ✓);
   - port `dshp_rcont_star`; update the theory text.
   - Validation: check; `query sorry` is empty.
4. **S** `SHP_Fresh.thy`:
   - `didles_by_state`, `didles_by_state_never`;
   - `dfresh_meas_star` with the idle-set premise (scratch ✓ `dfresh_meas_star_i`);
   - port `dconsumes_star`.
   - Leave `dfresh_end_star` for step 5.
   - Validation: check up to `dfresh_end_star` (`--line`).
5. **O** `SHP_Fresh.thy`: restate and reprove `dfresh_end_star` (§5 plan; stop events
   `Bn n = {first dstop = n}`, nested pasts from step 0). Then the corollary
   `dfresh_end_star_no_idle` (S). Update the summary text at the top of the theory.
   - Validation: check `SHP_Fresh.thy`; then `SdL_Fresh_SDE`, `SdL_SDE_Rules_MD`, models.
6. **S** `SdL_Projection.thy`: premise on `dproj_star` (rewrite with `dstop_no_idle`).
   `SdL_Platzer.thy`: `φ_dproj_star` and the header text.
   - Validation: check both, then `SdL_Platzer_Equiv` (unchanged).
7. **S** Documentation: SOUNDNESS #44, amendments to #22 and #26, the PLAN text (§9), and the
   README design note.
   - Validation: `git diff` shows no statement change outside §5/§6. Each changed statement has
     a #44 bullet.
8. **S** Integration: stop idle servers. Full 2025-2 build of the chain
   (`isabelle build -j 1 -o threads=2 … SdL_Syntax`). Then `grep -n "sorry\|oops\|axiomatization"`
   on the changed theories. Optionally run the Isabelle2026 release build. Commit named files
   only.
9. **O** (deferred, user decision) Option d3, the time-only port (§7). Item 3 of Decision 22
   should also weaken `didles_by_state` to "almost surely".

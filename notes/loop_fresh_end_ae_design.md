# Loop fresh end without state-only blocking (PLAN Decision 22, item 3; Decision 23)

Status: implemented 2026-12-10 on `master` at `97b78df` (not committed). Only
`Fresh/SHP_Fresh.thy` was edited. IC2 (Isabelle2025-2, server `sdl_f` on the `SdL_SDE` heap)
reports `ok` for `Fresh/SHP_Fresh.thy`, `Examples/SdL_Fresh_loop.thy`, `Platzer/SdL_Platzer.thy`
and `Syntax/SdL_Syntax_Examples.thy`. `ic2 query sorry` reports 0 for `SHP_Fresh.thy`.

## 1. Problem

`dfresh_end_star` (loop fresh end, superdense core) required:
- `dblocks_by_state α`: blocking at once reads only the state;
- `didles_by_state α`: idling (fixpoint exit, #44) reads only the state.

Both premises fail for bodies whose blocking or idling depends on the outcome only on a null set.
The motivating case is rejection sampling without a counter, `(?(x ∉ A) ; x := U)*`. The body
idles from `(v, ω)` exactly when `x ∉ A`, `U ω = v.x` and `δ ω = ω`. That is an outcome-dependent
null event, so `didles_by_state` fails as soon as the model has such an outcome (the canonical
model does: constant draw streams).

Some premise of this kind is necessary:
- #20 (closed) and #26: for `?(U ≤ 1/2) ; draw`, blocking has probability 1/2 from every state.
- #44: the zero-time outcome map `e` idles with probability 1/2.

Both witnesses still violate the new premise (§3), so it is not too weak.

## 2. Decision

Replace both premises with one **almost-sure 0–1 predicate on events of the fresh state**:

```isabelle
definition dae_by_state :: "('s × 'a ⇒ bool) ⇒ bool" where
"dae_by_state Q ⟷ (∀x ∈ space S. (AE ω in M. Q (x, ω)) ∨ (AE ω in M. ¬ Q (x, ω)))"
```

From each state in the space, the event holds almost surely or fails almost surely. The loop
rule uses it for `λz. SHP_blocks α z ()` and for `λz. SHP_idles α z ()`.

Why this form (Decision 6, weakest clean premise):
- **No threshold set in the premise.** The brief sketched "∃T ∈ sets S such that every section
  differs from `space M` or `{}` by a null set". That form follows from the 0–1 form when the event
  is jointly measurable (`dae_by_state_set`, with `T = {x. M(section) ≠ 0}`, measurable by
  `measurable_emeasure_Pair`). The rule already has joint measurability: blocking from
  `dfresh_meas α`, idling from the idle-set premise `mi`. So the 0–1 form is strictly simpler to
  state and to discharge.
- **`AE`, not `null_sets`.** The predicate does not ask that the sections be measurable.
- **One predicate for both uses.** It is stated for an arbitrary event of `(state, outcome)`, not
  per program.

### No completion needed

`dfresh_end P α k` is **closed under adding `M`-null sets to the past**. The null extension is

```isabelle
definition dnull_ext :: "'a measure ⇒ 'a measure" where
"dnull_ext P = measure_of (space M)
   {A ∈ sets M. ∃A0 ∈ sets P. (A - A0) ∪ (A0 - A) ∈ null_sets M} (λ_. 0)"
```

This is a σ-algebra of events of `M` (`dnull_ext`). It is not the completion: it adds no
non-measurable sets, so no measure is extended. Each clause of `dfresh_end` survives:
- subalgebra: yes;
- measurability clauses: yes, since there are more sets on the same space;
- independence: `A` differs from `A0 ∈ P` by a null set, so `measure (A ∩ X) = measure (A0 ∩ X)`
  (`measure_eq_AE`).

Nesting is preserved, since `dnull_ext` is monotone in `sets P`.

### Proof shape

The stop events of power `n` are:
- `DL n = {pow n ends ∧ body blocks from the end pair}`;
- `DI n = {pow n ends ∧ body idles from the end pair}`.

The key lemma `dfresh_end_ae_event` shows that, for a jointly measurable event `Q` and `T ∈ sets S`
with `AE ω. Q(x, ω) ⟷ x ∈ T` for each `x ∈ space S`, the end event
`{ends ∧ Q(end state, end outcome)}` lies in `dnull_ext P`. The argument:
1. It differs from the past event `{ends ∧ end state ∈ T}` exactly on
   `N = {ends ∧ (end state, end outcome) ∈ D}`, where `D = {Q z ≠ (fst z ∈ T)}`.
2. By `dfresh_end_restart` (independence of the end outcome, with law `M`, from the past; that is,
   Fubini), `M(N) = ∫ 1_ends · M(D_{end state}) dM = 0`.
3. Measurability of `N` uses `dfresh_meas_pos` of the power.

In `dfresh_end_star` the pasts are `Rn n = dnull_ext (R0 n)`, with `R0` the nested chain of
`dfresh_end_pow_chain`. `DL n, DI n ∈ sets (Rn n)` by the key lemma. The rest of the proof
(stopped σ-algebra, transfer on `Bn n`, the independence sum) is unchanged.

## 3. Statements (all in `Fresh/SHP_Fresh.thy`, context `sdl_fresh_base`)

### New: pasts up to null sets

```isabelle
lemma dnull_ext:
  assumes "subalgebra M P"
  shows dnull_ext_sets: "sets (dnull_ext P) = {A ∈ sets M. ∃A0 ∈ sets P. (A - A0) ∪ (A0 - A) ∈ null_sets M}"
    and dnull_ext_space: "space (dnull_ext P) = space M"

lemma dfresh_end_null_ext:
  assumes "dfresh_end P α k"
  shows "dfresh_end (dnull_ext P) α k" and "sets P ⊆ sets (dnull_ext P)"
    and "null_sets M ⊆ sets (dnull_ext P)"

lemma dfresh_end_ae_event:
  assumes "dfresh_end P α k" and "dfresh_meas_pos α"
    and "{z ∈ space (S ⊗⇩M M). Q z} ∈ sets (S ⊗⇩M M)" and "T ∈ sets S"
    and "⋀x. x ∈ space S ⟹ AE ω in M. Q (x, ω) ⟷ x ∈ T"
  shows "{ω ∈ space M. dends α k ω ∧ Q (dend_state α k ω, dend_outcome α k ω)} ∈ sets (dnull_ext P)"
```

### New: the a.s. predicate

```isabelle
lemma dae_by_state_exact: "(⋀x ω ω'. Q (x, ω) ⟷ Q (x, ω')) ⟹ dae_by_state Q"
lemma dae_by_state_null: "(⋀x. x ∈ space S ⟹ AE ω in M. ¬ Q (x, ω)) ⟹ dae_by_state Q"
lemma dae_by_state_set:
  "dae_by_state Q ⟹ {z ∈ space (S ⊗⇩M M). Q z} ∈ sets (S ⊗⇩M M) ⟹
   ∃T ∈ sets S. ∀x ∈ space S. AE ω in M. Q (x, ω) ⟷ x ∈ T"
lemma dblocks_by_state_ae: "dblocks_by_state α ⟹ dae_by_state (λz. SHP_blocks α z ())"
lemma didles_by_state_ae: "didles_by_state α ⟹ dae_by_state (λz. SHP_idles α z ())"
```

### Changed: `dfresh_end_star` (premises weakened)

Old:
```isabelle
lemma dfresh_end_star:
  assumes fa: "⋀k'. k' ∈ space S ⟹ ∃P. dfresh_end P α k'" and ma: "dfresh_meas α"
    and mi: "{z ∈ space (S ⊗⇩M M). SHP_idles α z ()} ∈ sets (S ⊗⇩M M)"
    and bs: "dblocks_by_state α" and ib: "didles_by_state α" and k: "k ∈ space S"
  shows "∃R. dfresh_end R (SHP_star α) k"
```
New:
```isabelle
lemma dfresh_end_star:
  assumes fa: "⋀k'. k' ∈ space S ⟹ ∃P. dfresh_end P α k'" and ma: "dfresh_meas α"
    and mi: "{z ∈ space (S ⊗⇩M M). SHP_idles α z ()} ∈ sets (S ⊗⇩M M)"
    and bs: "dae_by_state (λz. SHP_blocks α z ())" and ib: "dae_by_state (λz. SHP_idles α z ())"
    and k: "k ∈ space S"
  shows "∃R. dfresh_end R (SHP_star α) k"
```

### Corollaries (old forms kept)

```isabelle
lemma dfresh_end_star_by_state:   (* the exact old statement of dfresh_end_star *)
  assumes fa: … and ma: "dfresh_meas α" and mi: …
    and bs: "dblocks_by_state α" and ib: "didles_by_state α" and k: "k ∈ space S"
  shows "∃R. dfresh_end R (SHP_star α) k"

lemma dfresh_end_star_no_idle:    (* statement unchanged; now via dfresh_end_star_by_state *)
  assumes fa: … and ma: "dfresh_meas α" and ni: "⋀z. ¬ SHP_idles α z ()"
    and bs: "dblocks_by_state α" and k: "k ∈ space S"
  shows "∃R. dfresh_end R (SHP_star α) k"
```

### Worked example: rejection sampling

```isabelle
lemma U_eq_null: "{ω ∈ space M. U ω = c} ∈ null_sets M"

lemma drej_body:
  fixes x :: "real ⟹ 's" and H :: "'s ⇒ bool"
  defines "β ≡ SHP_test (λz. H (fst z)) ; dfrand_assign U δ x (λu. u)"
  shows drej_blocks: "SHP_blocks β (v, ω) () ⟷ ¬ H v"
    and drej_idles: "SHP_idles β (v, ω) () ⟷ H v ∧ put⇘x⇙ v (U ω) = v ∧ δ ω = ω"

lemma dfresh_end_star_rejection:
  fixes x :: "real ⟹ 's" and H :: "'s ⇒ bool"
  assumes "vwb_lens x" and "{v ∈ space S. H v} ∈ sets S"
    and "(λ(v, u). put⇘x⇙ v u) ∈ S ⊗⇩M borel →⇩M S" and "get⇘x⇙ ∈ borel_measurable S"
    and "{ω ∈ space M. δ ω = ω} ∈ sets M"
    and "k ∈ space S"
  shows "∃R. dfresh_end R (SHP_star (SHP_test (λz. H (fst z)) ; dfrand_assign U δ x (λu. u))) k"
```

The premises are discharged as follows:
- blocking reads the state (`drej_blocks`, then `dblocks_by_state_ae`);
- idling is a.s. false from every state, because it forces `U ω = get⇘x⇙ v`, which is null because
  `U` is uniform (`dae_by_state_null`, `U_eq_null`);
- the idle set is `{H v ∧ U ω = get⇘x⇙ v ∧ δ ω = ω}`.

The premise that `δ` has a measurable fixed-point set serves only `mi`. It holds in the canonical
model, where the fixed points are the constant draw streams: a countable intersection of
diagonals of ℝ².

## 4. Remaining premises and further generalisations (not done)

- **`mi` (idle set measurable)** stays exact. An a.s. version ("measurable up to a null set")
  would also need `dfresh_meas_star` up to null sets, that is, measurability of the loop's trace
  fields for the completion of `M`. That is a genuine completion argument across
  `SdL_measurable`. It is not needed for any current example. Its cost is estimated at one Opus
  session plus a Sonnet port of the `dstar_*_measurable` lemmas.
- **0–1 only on reachable end states.** The proof needs the 0–1 law only at the end states of the
  powers, and only almost surely. A premise "for a.e. end state of every power" is weaker but
  mentions the loop's own runs. The per-state form is the clean user-facing one, and it covers
  rejection sampling. Not adopted.

## 5. SOUNDNESS #45 (draft text; not yet added to SOUNDNESS.md)

```markdown
### 45. The loop fresh-end rule with blocking and idling decided almost surely (PLAN Decision 22, item 3; Decision 23)
No soundness defect: a strengthening of our own rule. `dfresh_end_star` required that blocking
(`dblocks_by_state`, #20 (closed), #26) and idling (`didles_by_state`, #44) read only the state.
This excluded bodies that depend on the outcome only on a null set, for example rejection sampling
without a counter, `(?(x ∉ A) ; x := U)*`. That body idles exactly when `x ∉ A`, the draw equals
the old `x`, and the draw stream is constant.
- New premise `dae_by_state Q`: from each state in the space, the event `Q` of the state and the
  remaining outcome holds almost surely or fails almost surely. `dfresh_end_star` now takes
  `dae_by_state (λz. SHP_blocks α z ())` and `dae_by_state (λz. SHP_idles α z ())`. The
  other premises are unchanged.
- The premise is still necessary in this form. The witnesses of #20 (closed)/#26
  (`?(U ≤ 1/2) ; draw`: blocking has probability 1/2 from every state) and of #44 (idling with
  probability 1/2) violate it.
- Proof: `dfresh_end` is closed under adding `M`-null sets to the past (`dnull_ext`,
  `dfresh_end_null_ext`; this is not a completion, since only events of `M` are added). The stop
  events lie in the extended pasts (`dfresh_end_ae_event`). The end outcome of each power is
  independent of the past with law `M`, so the event differs from a past event by a null set
  (Fubini, via `dfresh_end_restart`).
- Old statement kept verbatim as `dfresh_end_star_by_state`, via `dblocks_by_state_ae` and
  `didles_by_state_ae`. `dfresh_end_star_no_idle` keeps its statement.
- Worked example: `dfresh_end_star_rejection`, which uses `drej_body` and `U_eq_null`.
- Limitation: the idle set must still be measurable (#44). An almost-sure version would need the
  loop's measurability (`dfresh_meas_star`) up to null sets.
```

Also amend the last sentence of the `dfresh_end_star` bullet of #44 ("Limitation: … belongs with
item 3 of Decision 22.") to end with "Lifted in #45."

## 6. PLAN text (draft; not yet applied)

Decision 22, replace "(3) the loop fresh-end rule without state-only blocking;" with:

> (3) [done 2026-12-10, `notes/loop_fresh_end_ae_design.md`, SOUNDNESS #45] the loop fresh-end
> rule with blocking and idling decided by the state almost surely (`dae_by_state`; old form
> `dfresh_end_star_by_state`; example `dfresh_end_star_rejection`);

Decision 13, "Known limits": replace "and the fresh-end rule for loops still needs blocking to
depend only on the state" with "and the fresh-end rule for loops needs blocking and idling to be
decided by the state almost surely (#45)".

Decision 23, last sentence: append "Done: SOUNDNESS #45."

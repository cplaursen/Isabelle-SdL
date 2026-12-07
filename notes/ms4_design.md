# MS.4 design: the thermostat with a clock

Written 2026-12-07 against `37276a1` on `ai-rewrite` ("MS.3: restore the original 2-D example on
x +L y"). MS.3 has landed, so the SOUNDNESS entry is **#41**. The note follows the format of
`notes/ms3_design.md`. Locate lemmas by name; line numbers drift.

All checks ran in the scratchpad `/tmp/claude-1000/s/946293245611/scratchpad/ms4/`, on server
`sdl_ms4` (Isabelle2025-2, `SdL_Base` heap), with no project file touched. Each file has IC2
verdict `ok`.

| File | Contents | Sorries |
|---|---|---|
| `MS4_Base.thy` | imports `SdL.SdL_Dense_Fresh_loop` and `SdL.SdL_SDE_Rules_MD` | 0 |
| `MS4_U.thy` | U1 and U2, the upstream Ito lemmas | 0 |
| `MS4_Gen.thy` | G5 (Markov for counts), G8 (counting) and the two frontier lemmas | 0 |
| `MS4_Defs.thy` | dataspace, locale, programs | 0 |
| `MS4_Calc.thy` | lens and slice facts; scale-function C² and generator on the 2-D domain; exponential test functions | 0 |
| `MS4_Ville.thy` | `put_tc_meas`, `On_meas_md`, `On_open`, `heat_gen`, `heat_ville` | 0 |
| `MS4_Stmts.thy` | the remaining statements (see below) | 22 |

`MS4_Stmts.thy` holds all remaining statements:

- **Proved there:** G1, G2, G3, G4, `many_phases_bound`, `count_incl`, the main theorem
  `dfsystemT_bound` and the corollary `dfsystemT_bound_explicit`. These proofs are glue over
  the sorried lemmas.
- **The 22 sorries:**
  - two generic lemmas, G6 and G7;
  - 20 thermostat lemmas: body facts, Ville applications, invariants, measurability and
    sections.

The proved scratch text is reproduced in the Appendix, because the scratchpad may be cleared.

**Conclusion of the scratch work.** The top-level argument is fully checked against the
sorried statements. Every remaining sorry is a routine lemma. Each one is either a copy of an
existing `thermostat_loop` proof with the 2-D SDE, or a direct application of a proved rule.
The hints are in Part C.

---------------------------------------------------------------------------------------------

## Part A. What exists, and what changes

### A.1 Existing material, unchanged (regressions)

Do not edit the following theories:

- `SdL_thermostat`: `On_SDE_temp_bound`.
- `SdL_Dense_thermostat`: `dOn_SDE_temp_bound`.
- `SdL_Dense_Fresh_thermostat`: `dfOn_SDE_temp_bound`, `dfsystem`.
- `SdL_Dense_Fresh_loop`. In locale `thermostat_loop` it has:
  - `dfbody`, `dfsystem_upto`, `Iloop`, `Iloop_step`, `qloop`, `Off_step`;
  - `dfsystem_upto_bound`, `dfsystem_upto_safe`, `dfsystem_SUP`.

All of these stay, byte for byte, as the iteration-horizon regressions of #33. MS.4 only adds
new theories.

### A.2 The model

**State.** A new dataspace extends `thermostat` with `clock :: real`. The new locale
`thermostat_clock` extends `thermostat_loop` with two assumptions, which follow the
`temp_put_meas` and `temp_get_meas` pattern of #32 and #40:

- `clock_put_meas`: `(λ(k, v). put⇘clock⇙ k v) ∈ S ⊗M borel →M S`;
- `clock_get_meas [measurable]`: `get⇘clock⇙ ∈ borel_measurable S`.

**SDE.** The SDE is 2-D on the lens `tc ≡ temp +⇩L clock`, with one driver (`unit`).

- Drift: `On_b s = (temp s + increase_rate, 1)` and `Off_b s = (temp s - decrease_rate, 1)`.
  These are the literal drifts of #16.
- Diffusion: `tc_σ s () = (0.1, 0)`.

The clock therefore evolves exactly by `dt`, and temp evolves as before.

**Domains.** `(temp < 25 ∧ clock < T)⇩e` for heating, and `(temp > 20 ∧ clock < T)⇩e` for
cooling.

**Loop body and system.**

- `dfbodyT T ≡ dftest (clock < T)⇩e ;D (dfupdate_state ;D dfmodeT T)`. The parentheses are
  deliberate, so that `dtest_seq` applies directly.
- `dfmodeT T ≡ dcond (λz. (state = On)⇩e (fst z)) (dfOnT T) (dfOffT T)`.
- `dfsystemT T ≡ dfassign [temp ↝ 20, clock ↝ 0] ;D dstar (dfbodyT T)`.

`dfupdate_state` and `dfupd` are reused unchanged from `thermostat_loop`. They set
`state = On` iff `temp ≤ 20`.

### A.3 The guard: open `clock < T`, not `clock ≤ T`

PLAN writes `clock ≤ T`. The design uses **`clock < T`** in both SDE domains, and the loop
test `dftest (clock < T)⇩e`. The reasons:

1. **The domain must be open.**
   - `sde_ok_md` requires `sde_open`: the slice `{v. H (put⇘tc⇙ k v)}` must be open.
   - With `clock ≤ T` the slice is not open, so `sde_ok_md` fails everywhere.
   - The SDE would then stop at once, by the not-ok semantics (`dSDE_fresh_not_ok`), and
     every bound would hold vacuously. That is exactly the vacuity that #40's
     non-vacuity lemma guards against.
2. **The stopping time is the same.** With the open guard, the SDE stops at the exit time
   from `{clock < T}`, i.e. at the first time `clock = T`. A closed guard, if it were
   admissible, would also stop there.
3. **The loop stops at T.** The loop test `clock < T` makes the body *block* at states with
   `clock ≥ T`: `tr_fin = None`, and the diamond equals the postcondition (`dtest_seq`). So
   `dstar` cannot iterate past the horizon (Decision 10: a failed test blocks).

The run of `dfsystemT T` therefore observes temperatures exactly on the time interval
`[0, T]`. This is the true horizon Decision 11 asks for. SOUNDNESS #41 records the change
from `≤` to `<`.

### A.4 The theorem

The proof is in Part B.

```isabelle
definition heat_rate :: "real ⇒ real" where
  "heat_rate β = β * (25 + increase_rate) + β⇧2 / 200"

theorem dfsystemT_bound:
  assumes Z: "Z ∈ space S" and Zc: "get⇘temp⇙ Z ≤ c" and c: "25 < c"
    and β: "0 ≤ β" and u: "0 < u" and n: "T < real n * u"
  shows "emeasure M {ω∈space M. ereal c < app_sdl (dfdia (dfsystemT T) ftemp) (Z, ω) ()}
    ≤ of_nat n * ennreal (sOff 25 / sOff c)
      + ennreal (real n * exp (heat_rate β * u - 5 * β) / (real n - T / u))"

corollary dfsystemT_bound_explicit:
  assumes Z: "Z ∈ space S" and Zc: "get⇘temp⇙ Z ≤ c" and c: "25 < c" and β: "0 < β"
  shows "𝒫(ω in M. ereal c < app_sdl (dfdia (dfsystemT T) ftemp) (Z, ω) ())
    ≤ real (nat ⌈2 * heat_rate β * T⌉ + 1) * (sOff 25 / sOff c) + 2 * exp (1 - 5 * β)"
```

The corollary takes `u = 1 / heat_rate β` and `n = ⌈2 λ T⌉ + 1`, so that `n / (n - λT) ≤ 2`.

**Reading the bound.** `p(T) = (⌈2λT⌉+1)·q + 2e·e^{-5β}`, for any `β > 0`, where:

- `q = sOff 25 / sOff c` is the per-cooling-phase escape probability of #33;
- `λ = heat_rate β`.

The bound is finite and explicit in `T`. It grows linearly in `T`, as it must: the number of
heating/cooling cycles in time `T` is unbounded only with exponentially small probability.

Taking `β` larger trades the second term against the first. The second term is the
probability that more than about `λT` heating phases fit into time `T`, i.e. many phases are
"fast". For example, `β = 1` gives `2e·e^{-5} ≈ 0.037`.

---------------------------------------------------------------------------------------------

## Part B. Proof architecture

Fix `β₀ = dfbodyT T` and `Z0 Z ≡ put⇘clock⇙ (put⇘temp⇙ Z 20) 0`. The assignment substitution
`[temp ↝ 20, clock ↝ 0]` applied to `k` is exactly `Z0 k`.

1. **Initial assignment** (`dfsystemT_dia`).
   `⟨dfsystemT T⟩ftemp(Z) = max (max (temp Z) 20) (⟨dstar β₀⟩ftemp(Z0 Z))`. Since
   `temp Z ≤ c` and `20 < c`, the event `E` is the event for `⟨dstar β₀⟩` from `Z0 Z`.
2. **Horizon cut** (G3, `dfdia_star_horizon`, proved).
   - Hypothesis: `β₀` blocks and is transparent outside `G = (clock < T)`
     (`dfbodyT_blocks`).
   - Conclusion, for every `n`: `c < ⟨β₀^{2n}⟩ftemp`, or the `2n`-th iteration ends with
     `clock < T`.
   - Hence `E ⊆ X ∪ A`, where:
     - `X = {c < ⟨dpow (2n) β₀⟩ftemp (Z0 Z, ·)}`;
     - `A = dend_in (dpow (2n) β₀) (Z0 Z) {clock < T}`.
3. **Overshoot term** (`overshoot_bound`): `μ X ≤ n·q`.
   - Use G2 `dfresh_pow_bound_first` with:
     - invariant `I = IcT T`;
     - `D = Dover T c`;
     - `q i = (if even i then 0 else q)`.
   - `IcT T i` holds where `T ≤ clock`, or else where: `temp ≤ 20` for even `i`, and
     `temp = 25` for odd `i`.
   - Why G2 and not the existing `dfresh_pow_bound`: at states with `clock ≥ T`, the
     temperature is not controlled by `IcT`, but the body blocks there. So
     `⟨β₀⟩ftemp = ftemp` at such states, and the *first-exceedance* event `Dover` (the
     diamond is above `c` while `ftemp ≤ c`) is empty.
4. **Many-phases term** (`many_phases_bound`, proved from the lemmas below).
   `μ A ≤ n·p_u / (n − T/u)`, where `p_u = exp(λu − 5β)`.
   - **Almost surely** (`good_inv`, `good_mono`):
     - every iterate is in `IcT`;
     - no iterate decreases the clock (`Dback` is null; this uses `body_clock_mono`).
   - **On that event, pathwise** (`count_incl`, proved):
     - If `ω ∈ A`, the clock values `C i` at the ends of the iterates are non-decreasing,
       start at 0, and satisfy `C(2n) < T`.
     - So more than `n − T/u` of the heating steps `2j → 2j+1` take time `< u`
       (G8 `card_short_steps`).
     - Each such step is a "fast heating" event:
       `ω ∈ F_j = dend_in (dpow (2j) β₀) (Z0 Z) (Dfast T u)`.
   - **Markov** (G5 `emeasure_count_ge`):
     `μ{K ≤ Σ_j 1_{F_j}} ≤ (Σ_j μ F_j) / K`, with `K = n − T/u`.
   - **Each `μ F_j ≤ p_u`**: G2's `dfresh_pow_hit`, with `I = space S` and the uniform
     section bound `Dfast_section`.
5. **Fast heating is rare** (`Dfast_section`). Heating from `temp ≤ 20` to `25` within time
   `u`:
   - Take the supermartingale `ψ_β(s) = exp(β·temp − λ·clock)` on the heating domain. Its
     generator is `ψ·β·(temp − 25) ≤ 0` (`heat_gen`).
   - Ville (`heat_ville`, an application of `dfresh_diff_md`) at level
     `exp(25β − λ(clock k + u))` gives probability
     `≤ exp(20β − λ clock k) / exp(25β − λ clock k − λu) = exp(λu − 5β)`.
6. **Monotone clock** (`body_clock_mono`). Take
   `φ_μ(s) = exp(μ·(clock k − clock s))`, with generator `−μ·φ_μ ≤ 0` on both domains.
   - Ville gives `P(end clock ≤ clock k − ε) ≤ e^{−με}` for every `μ > 0`, hence probability 0.
   - Take the union over `ε = 1/(m+1)`.

---------------------------------------------------------------------------------------------

## Part C. Placement, ROOT, and steps

### C.1 Placement

1. **U1 and U2 (Ito calculus).**
   - Proposed home: a new theory `Ito_Integral/thys/Ito_Dynkin_Vector_Extras.thy`, which
     imports `Ito_Dynkin_Vector`. Append it at the end of the Ito_Integral ROOT `theories`
     list, after `Ito_Param_Ville_Random`.
   - This follows "Extensions go upstream" and "new generalisations go in an `_Extras` theory".
   - **Constraint:** adding it means rebuilding the `Ito_Integral` and `SdL_Base` heaps, which
     the running servers (including other agents') use. Do the rebuild only when no other
     server needs those heaps; coordinate with the orchestrator.
   - **Fallback**, if the rebuild cannot happen now: put U1 and U2 temporarily at the top of
     `SdL_Dense_Fresh_horizon.thy` in a section marked "move to Ito_Integral at MD.7". Record
     this in PLAN (MD.7 already rebuilds the Ito heap).
2. **G1–G8 and the frontier lemmas (generic SdL).** These go in a new theory
   `SdL_Dense_Fresh_horizon.thy`, which imports `SdL_Dense_Fresh_loop` and `SdL_SDE_Rules_MD`.
   - G1–G4 and G6–G7 are in `context sdl_fresh`.
   - G5, G8, `frontier_lt_lt` and `frontier_gt_lt` are top level. They are general
     measure/real facts and stay local in SdL, per the PLAN rule "Where results go".
3. **Thermostat.** A new theory `SdL_Dense_Fresh_thermostat_clock.thy`, which imports
   `SdL_Dense_Fresh_horizon`. It contains:
   - the dataspace, the locale and the programs;
   - all lemmas of `MS4_Calc`, `MS4_Ville`, and the thermostat part of `MS4_Stmts`.
4. **SdL ROOT.** Append, in this order, after `SdL_Dense_Fresh_loop` (the current last
   entry):
   ```
       SdL_Dense_Fresh_horizon
       SdL_Dense_Fresh_thermostat_clock
   ```
   If U1 and U2 go upstream, append to the Ito ROOT after `Ito_Param_Ville_Random`:
   ```
       Ito_Dynkin_Vector_Extras
   ```

Use `declare [[literal_variables]]` in both new SdL theories, as in the scratch.

### C.2 Pitfalls already met in scratch (read before starting)

1. **Locale declaration.** Write `for clock` with no type annotation (an annotation fails to
   unify). In abbreviations, annotate the binders `(s::'s)` and `(_::unit)` and the literals,
   not the whole term.
2. **Driver type.** The unit driver column must be written `λs (_::unit). …`. Otherwise
   `L_md_SdL_fun_slice` does not unify.
3. **Free `T`.** Lemmas with a free `T` need explicit instantiation (`Off_scale_c2_on[of T]`,
   `On_open[of T]`, `good_inv[OF Z, where T=T]`). Otherwise you get "Illegal schematic
   variable(s)" in `eventually_elim`.
4. **Reserved names.** Do not name a variable `L` (it clashes with the generator constant), and
   do not instantiate a set variable as `S` (it clashes with the state measure).
5. **`card_short_steps`** needs `[where C=C and n=n, OF …]`: plain `OF` has multiple unifiers.
6. **Simp rules for generator computations:** `blinfun.scaleR_left`,
   `blinfun_scaleR_left.rep_eq`, `blinfun.diff_left`, `blinfun.minus_left`,
   `blinfun_apply_blinfun_compose`, `tc_get_pair`, `power2_eq_square`, `field_simps`.
   - The `False` branch (the point is outside H) needs `auto`, not `simp_all`.
7. **ennreal arithmetic.** Use `ennreal_mult[OF of_nat_0_le_iff q]` with `simp only`; full
   `simp` splits `heat_rate β = 0` cases. `prob_space.emeasure_eq_measure` does not exist; use
   `finite_measure.emeasure_eq_measure[OF prob_space.finite_measure[OF sdl_prob_space]]`.

### C.3 Steps

Every statement below is the exact scratch statement. Proofs marked **(scratch)** are in the
Appendix and can be pasted. After each step:

- run `ic2 check` on the theory (see Part E);
- poll until `theories=` names the target theory;
- run `query sorry`.

#### S0. Ito U1/U2 (scratch)

Place these per C.1.1.

```isabelle
lemma ito_c2_on_md_blinfun_affine:
  fixes l :: "'v::euclidean_space ⇒⇩L real"
  shows "ito_c2_on_md S (λx. l x + a) (λ_. l) (λ_. 0)"
lemma ito_c2_on_md_compose_real_on:
  assumes q: "ito_c2_on U q q' q''" and h: "ito_c2_on_md S h Dh D2h" and hU: "h ` S ⊆ U"
  shows <same conclusion as ito_c2_on_md_compose_real>
```

U2 is `ito_c2_on_md_compose_real`, with the outer function C² only on `U ⊇ h ` S`. The proof
is a copy of that lemma's proof, using:

- `ito_c2_onD(1,2)[OF q hx]`;
- `continuous_on_compose2[OF cq(1) ch(1) hU]`.

In the upstream theory, `fixes` may need the library's own type-class names. Copy them from
`ito_c2_on_md_compose_real`.

#### S1. Create `SdL_Dense_Fresh_horizon.thy` with G4 and G3 (scratch, all proved)

```isabelle
lemma dends_pow_Suc:
  "dends (dpow (Suc i) β) Z ω ⟷ dends (dpow i β) Z ω ∧
     dends β (dend_state (dpow i β) Z ω) (dend_outcome (dpow i β) Z ω)"
lemma dend_pow_Suc:
  assumes "dends (dpow (Suc i) β) Z ω"
  shows "tr_fin (dtr β (dend_state (dpow i β) Z ω, dend_outcome (dpow i β) Z ω) ()) =
     Some (dend_state (dpow (Suc i) β) Z ω, dend_outcome (dpow (Suc i) β) Z ω)"
lemma dends_pow_le: "i ≤ n ⟹ dends (dpow n β) Z ω ⟹ dends (dpow i β) Z ω"
lemma dfdia_star_horizon:
  assumes blk: "⋀k ω'. ¬ G k ⟹ tr_fin (dtr β (k, ω') ()) = None ∧
       app_sdl (dfdia β f) (k, ω') () = app_sdl f (k, ω') ()"
    and lt: "ereal c < app_sdl (dfdia (dstar β) f) (Z, ω) ()"
  shows "ereal c < app_sdl (dfdia (dpow n β) f) (Z, ω) () ∨
    (dends (dpow n β) Z ω ∧ G (dend_state (dpow n β) Z ω))"
```

How the G3 proof goes:

- `?d (Suc m) = ?d m ⊔ (case tr_fin … of Some z ⇒ ⟨β⟩f z)`, by `dseq_eq sup_sdl_app dfend_app`.
- `?d` is monotone in `m`.
- If the second disjunct fails, then `?d (n+j) = ?d n` for all `j`, and the trace blocks from
  `n+1` on.
- Then `dfdia_star_SUP` and `less_SUP_iff`.

#### S2. G1 and G2 (scratch, proved)

```isabelle
lemma dfresh_pow_incl_first:
  assumes fb: "⋀k. k ∈ space S ⟹ ∃P. dfresh_end P β k" and mb: "dfresh_meas_pos β"
    and Z: "Z ∈ space S"
    and DT: "⋀z. z ∈ space (S ⊗M M) ⟹ ereal c < app_sdl (dfdia β f) z () ⟹
       app_sdl f z () ≤ ereal c ⟹ z ∈ D"
  shows "{ω∈space M. ereal c < app_sdl (dfdia (dpow n β) f) (Z, ω) ()} ⊆
      {ω∈space M. ereal c < app_sdl f (Z, ω) ()} ∪ (⋃i<n. dend_in (dpow i β) Z D)"
theorem dfresh_pow_bound_first:
  assumes fb, mb, Z, I: "⋀n. I n ∈ sets S", Z0: "Z ∈ I 0"
    and inv: "⋀n k. k ∈ I n ⟹ AE ω in M. dends β k ω ⟶ dend_state β k ω ∈ I (Suc n)"
    and D: "D ∈ sets (S ⊗M M)" and DT (as above)
    and q: "⋀n k. k ∈ I n ⟹ emeasure M (Pair k -` D ∩ space M) ≤ q n"
    and f0: "⋀ω. ω ∈ space M ⟹ app_sdl f (Z, ω) () ≤ ereal c"
  shows "emeasure M {ω∈space M. ereal c < app_sdl (dfdia (dpow n β) f) (Z, ω) ()} ≤ (∑i<n. q i)"
```

G1 differs from `dfresh_pow_incl`: in the `False` case of the induction step, the
`¬ c < ⟨β^n⟩f` fact also gives `f z ≤ c` at the end state, via `dfend_le`. G2 is
`dfresh_pow_incl_first` together with `dfresh_pow_hit` and `emeasure_subadditive_finite`.

#### S3. G5, G8, frontier lemmas (scratch, proved)

Paste `emeasure_count_ge`, `card_short_steps`, `frontier_lt_lt` and `frontier_gt_lt` from
`MS4_Gen` (Appendix).

#### S4. G6 and G7 (new proofs; short)

```isabelle
lemma dfresh_end_dSDE_md_all:
  assumes x: "vwb_lens x" and k: "k ∈ space S" and put: "put⇘x⇙ k ∈ borel →M S"
  shows "∃P. dfresh_end P (dSDE_fresh x b σ H) k"
lemma dSDE_fresh_md_end_frontier:
  assumes ok: "sde_ok_md x b σ H k"
  shows "AE ω in M. dends (dSDE_fresh x b σ H) k ω ⟶
    get⇘x⇙ (dend_state (dSDE_fresh x b σ H) k ω) ∈ frontier {u. H (put⇘x⇙ k u)}"
```

**G6.** Split on `sde_ok_md x b σ H k`.

- **True:** `dfresh_end_dSDE_md[OF _ put]`.
- **False:** copy `dSDE_fresh_not_ok` and `dfresh_end_dSDE_not_ok` (`SdL_Dense_Fresh_loop`),
  with `dSDE_fresh1 ↦ dSDE_fresh` and `sde_ok ↦ sde_ok_md`. Those proofs already pass through
  `sde_ok_md`. Drop the `sde_ok_md_real` rewriting, and use
  `ng: ¬ sde_good_md x b σ H k ω'` directly.
- Name the copies `dSDE_fresh_md_not_ok` and `dfresh_end_dSDE_md_not_ok`.

**G7.** Copy `dSDE_fresh_end_frontier`, using `SDE_md_end_frontier[OF ok]` directly, without
`sde_ok_md_real`. Unfold `dSDE_fresh_def` and the `dends`/`dend_state` definitions as in the
scalar proof.

#### S5. Thermostat theory: data (scratch for most)

Start the theory `SdL_Dense_Fresh_thermostat_clock.thy` with the dataspace, the locale, the
abbreviations `tc`, `On_b`, `Off_b`, `tc_σ` and the definitions `dfOnT`, `dfOffT`,
`dfmodeT`, `dfbodyT`, `dfsystemT` exactly as in `MS4_Defs` (Appendix).

Also define `heat_rate`, `IcT`, `Dover`, `Dfast`, `Dback` and the abbreviation `Z0` as in
`MS4_Stmts`:

```isabelle
definition "IcT T n = {k ∈ space S. T ≤ get⇘clock⇙ k ∨
   (if even n then get⇘temp⇙ k ≤ 20 else get⇘temp⇙ k = 25)}"
definition "Dover T c = {z ∈ space (S ⊗M M). ereal c < app_sdl (dfdia (dfbodyT T) ftemp) z () ∧
   app_sdl ftemp z () ≤ ereal c}"
definition "Dfast T u = {z ∈ space (S ⊗M M). get⇘temp⇙ (fst z) ≤ 20 ∧
   (∃z'. tr_fin (dtr (dfbodyT T) z ()) = Some z' ∧ 25 ≤ get⇘temp⇙ (fst z') ∧
     get⇘clock⇙ (fst z') < get⇘clock⇙ (fst z) + u)}"
definition "Dback T = {z ∈ space (S ⊗M M).
   (∃z'. tr_fin (dtr (dfbodyT T) z ()) = Some z' ∧ get⇘clock⇙ (fst z') < get⇘clock⇙ (fst z))}"
abbreviation "Z0 Z ≡ put⇘clock⇙ (put⇘temp⇙ Z 20) 0"
```

Data lemmas:

1. **Already proved in scratch:**
   - `MS4_Calc`: `tc_vwb`, `tc_get [simp]`, `tc_get_pair`, `On_slice`, `Off_slice`.
   - `MS4_Ville`: `put_tc_meas`, `On_meas_md`, `On_open`.
   - `MS4_Calc`: `Off_open`.
2. **New: `Off_meas_md`.** `sde_meas_md S tc Off_b tc_σ (temp > 20 ∧ clock < T)⇩e`. Copy
   `On_meas_md` with `<25` replaced by `>20`.
3. **New: `On_coeffs` and `Off_coeffs`.** `sde_coeffs_md tc On_b tc_σ H` for any `H` (and the
   same for `Off_b`). Pattern: `example_2d_coeffs` in `SdL_example_2D`, by
   `rule sde_coeffs_md_global[of 1]`.
   - The drift slice is `λv. (fst v + increase_rate, 1)`, a translation: 1-Lipschitz by
     `lipschitz_onI` and `dist_Pair_Pair`.
   - σ is constant.
4. **New: `On_ok_md` and `Off_ok_md`.** For example,
   `get temp k < 25 ⟹ get clock k < T ⟹ sde_ok_md tc On_b tc_σ (temp < 25 ∧ clock < T)⇩e k`.
   Prove by `unfolding sde_ok_md_def using tc_vwb On_coeffs On_open by blast`; the cooling
   version is analogous.
   - These are the **non-vacuity** lemmas: cite them in #41.
5. **New: `put_tc_space`, `put_clock_space`, `Z0_space`.** Use the lens-independence and
   measurability facts.
   - `Z0_space` follows from `put_temp_space` and the analogous `put_clock_space`
     (`measurable_space[OF clock_put_meas]`, as `put_temp_space` does it).
6. **New: `put_tc_meas1`.** `k ∈ space S ⟹ put⇘tc⇙ k ∈ borel →M S`, from `put_tc_meas` via
   `measurable_Pair1'`, as `put_temp_meas` does it.

#### S6. Calculus (scratch, proved)

Paste from `MS4_Calc`:

- `tc_fst_c2`, `Off_scale_c2_on`, `Off_scale_c2T`, `Off_scale_genT`;
- `ito_c2_on_exp`, `tc_lin`, `tc_exp_c2_on`, `tc_exp_c2`, `tc_exp_gen`.

Paste from `MS4_Ville`:

- `ψ`, `heat_gen`, `heat_ville`.

Add one new lemma, `temp_c2T: sde_c2_md tc H (λk. get⇘temp⇙ k)`. It is needed for
`dshp_rcont_dSDE_fresh_md` with `ftemp`. Proof: as `tc_exp_c2`, with `tc_fst_c2` (U1 for
`fst_blinfun`, `a = 0`) instead of the exponential.

#### S7. Body lemmas (new; pattern = `thermostat_loop` body lemmas)

```isabelle
lemma dfbodyT_blocks:
  "¬ get⇘clock⇙ k < T ⟹ tr_fin (dtr (dfbodyT T) (k, ω) ()) = None ∧
     app_sdl (dfdia (dfbodyT T) f) (k, ω) () = app_sdl f (k, ω) ()"
lemma dfresh_end_bodyT: "k ∈ space S ⟹ ∃P. dfresh_end P (dfbodyT T) k"
lemma dfresh_meas_bodyT: "dfresh_meas (dfbodyT T)"
lemma dshp_rcont_bodyT: "dshp_rcont (dfbodyT T) ftemp"
lemma Z0_space: "Z ∈ space S ⟹ Z0 Z ∈ space S"
lemma dfsystemT_dia:
  "app_sdl (dfdia (dfsystemT T) ftemp) (Z, ω) () =
    max (max (ereal (get⇘temp⇙ Z)) 20) (app_sdl (dfdia (dstar (dfbodyT T)) ftemp) (Z0 Z, ω) ())"
```

New helper lemmas, which are not in scratch; state them as follows.

```isabelle
lemma dfbodyT_fin_pass: "get⇘clock⇙ k < T ⟹
   tr_fin (dtr (dfbodyT T) (k, ω) ()) = tr_fin (dtr (dfmodeT T) (dfupd k, ω) ())"
lemma dfbodyT_ends: "get⇘clock⇙ k < T ⟹ dends (dfbodyT T) k ω =
   (if get⇘temp⇙ k ≤ 20 then dends (dfOnT T) (dfupd k) ω else dends (dfOffT T) (dfupd k) ω)"
lemma dfbodyT_end_state: "get⇘clock⇙ k < T ⟹ dend_state (dfbodyT T) k ω =
   (if get⇘temp⇙ k ≤ 20 then dend_state (dfOnT T) (dfupd k) ω else dend_state (dfOffT T) (dfupd k) ω)"
lemma dfbodyT_not_ends: "¬ get⇘clock⇙ k < T ⟹ ¬ dends (dfbodyT T) k ω"
lemma dfbodyT_dia: "get⇘clock⇙ k < T ⟹ app_sdl (dfdia (dfbodyT T) ftemp) (k, ω) () =
   sup (ereal (get⇘temp⇙ k)) (if get⇘temp⇙ k ≤ 20 then app_sdl (dfdia (dfOnT T) ftemp) (dfupd k, ω) ()
                                 else app_sdl (dfdia (dfOffT T) ftemp) (dfupd k, ω) ())"
lemma dfupd_clock [simp]: "get⇘clock⇙ (dfupd k) = get⇘clock⇙ k"
```

Hints:

- **`dfbodyT_blocks`:**
  - diamond part: `dtest_seq`;
  - `tr_fin` part: `fin_dseq`, plus `dtest` (the test's trace has `tr_fin = None` when the
    guard fails).
- **`dfbodyT_fin_pass`, `dfbodyT_ends`, `dfbodyT_end_state`:** `fin_dseq dtest`, then the
  existing `dfbody_fin`-style facts: `dfupdate_fin`, and `dcond` on `state` after `dfupd`. Copy
  the `dfbody_fin`, `dfbody_ends` and `dfbody_end_state` proofs in `SdL_Dense_Fresh_loop`.
- **`dfbodyT_dia`:** `dtest_seq`, then `dseq_eq`/`dfupdate_dia` as in the existing proofs of
  `dfbody`. Note that `ftemp (dfupd k) = temp k` (`dfupd_temp`).
- **`dfupd_clock`:** `dfupd_def` and lens independence `state ⨝ clock` (from the dataspace;
  `simp add: lens_indep_get` or the dataspace simp set).
- **`dfresh_meas_bodyT`:**
  - `dfresh_meas_seq[OF dfresh_meas_test dfresh_meas_seq[OF dfresh_meas_update dfresh_meas_modeT]]`;
  - `dfresh_meas_modeT` comes by `dfresh_meas_cond` with `dfresh_meas_dSDE_fresh_md[OF On_meas_md]`
    and its `Off` counterpart;
  - test measurability by `simp add: expr_defs; measurable`.
- **`dfresh_end_bodyT`:** copy `dfresh_end_body`.
  - Start with `dfresh_end_test` (written as `dtest (λz. (clock<T)⇩e (fst z))`; unfold
    `dftest` accordingly).
  - Then `dfresh_end_seq` twice, using `dfresh_end_update`, `dfresh_end_dcond_state`, and G6
    with `tc_vwb` and `put_tc_meas1`.
  - `dfresh_meas_pos` of each tail comes from `dfresh_meas_pos[OF …]`.
- **`dshp_rcont_bodyT`:**
  `intro dshp_rcont_seq dshp_rcont_test dshp_rcont_cond dshp_rcont_assign dshp_rcont_dSDE_fresh_md temp_c2T`,
  after unfolding the definitions (pattern `dshp_rcont_body`).
- **`dfsystemT_dia`:** copy `dfsystem_upto_dia`, with `dfend_assign`, a `subst_clock` lemma
  (analogous to `subst_temp`), and `dfsystem_body`-style unfolding. `get temp (Z0 Z) = 20` uses
  lens independence `temp ⨝ clock`.

#### S8. Single-phase lemmas

```isabelle
lemma OnT_temp_bound:
  assumes "get⇘temp⇙ k < 25" "get⇘clock⇙ k < T"
  shows "app_sdl (dfdia (dfOnT T) ftemp) (k, ω) () ≤ 25"
lemma Off_stepT:
  assumes k: "k ∈ space S" and t: "get⇘temp⇙ k ≤ 25" and c: "25 < c"
  shows "emeasure M {ω∈space M. ereal c < app_sdl (dfdia (dfOffT T) ftemp) (k, ω) ()}
    ≤ ennreal (sOff 25 / sOff c)"
lemma body_clock_mono:
  assumes k: "k ∈ space S"
  shows "AE ω in M. dends (dfbodyT T) k ω ⟶ get⇘clock⇙ k ≤ get⇘clock⇙ (dend_state (dfbodyT T) k ω)"
```

**`OnT_temp_bound`.** Use `dSDE_fresh_md_mon[OF tc_vwb]` with `l = 25`.

- The closure of `{fst v < 25 ∧ snd v < T}` is inside `{fst v ≤ 25}`. Use `closure_minimal`
  with a closed half-space, as in `frontier_lt_lt`.
- `ftemp (put tc k v) = fst v` by `tc_get`.

**`Off_stepT`.** Copy `Off_step` verbatim, with these substitutions:

- `dfOff_SDE ↦ dfOffT T`;
- `dfresh_diff ↦ dfresh_diff_md[OF Off_scale_c2T Off_meas_md φm nn Off_scale_genT sc fe pre]`;
- `dshp_rcont_dSDE_fresh ↦ dshp_rcont_dSDE_fresh_md[OF Off_scale_c2T]`;
- `dfresh_meas_Off ↦ dfresh_meas_dSDE_fresh_md[OF Off_meas_md]`.

Note that `dfresh_diff_md` has no `vwb_lens` premise.

**`body_clock_mono`** (the hardest single lemma; outline).

1. **Blocked case.** If `¬ clock k < T`, the claim is trivial by `dfbodyT_not_ends`.
2. Otherwise set `k' = dfupd k` (with `clock k' = clock k`), and let `α` be `dfOnT T` or
   `dfOffT T` according to `temp k ≤ 20`. The two branches are symmetric; do one as a lemma
   with `b ∈ {On_b, Off_b}` abstracted. Both have `snd (b s) = 1`, and the generator below
   only uses that.
3. **Test function.** For `μ > 0`, let
   `φ s = exp (0 * get temp s + (-μ) * get clock s + μ * get clock k)`.
   - It is C² by `tc_exp_c2`.
   - Its generator is `φ s · (−μ·1 + ((0·0.1 + (−μ)·0)²)/2) = −μ φ s ≤ 0`, by `tc_exp_gen`
     and simp (pattern `heat_gen`).
4. **Ville.** `dfresh_diff_md[OF tc_exp_c2 <meas_md> φm _ gen lv fe]`, with `fe` from
   `dfresh_end_assign` and `pre` as in `heat_ville`. For `lv = exp (μ ε)`:
   `P(exp(μ ε) ≤ ⟨dfassign id ;D α⟩φ (k', ·)) ≤ φ k' / exp(μ ε) = exp(−μ ε)`.
5. **Pathwise.** If `α` ends from `k'` with `clock end ≤ clock k − ε`, then
   `φ end ≥ exp(μ ε)`. The diamond is `≥ φ end` (`sdl_le_app[OF dfend_le]` + `dfend_app`, as
   in G1), so `ω` lies in the Ville event.
6. **Null set.** For fixed `ε`, the event `{ends ∧ clock end ≤ clock k − ε}` has measure
   `≤ exp(−μ ε)` for all `μ`. Hence it is 0: take `μ = m/ε`, and use
   `LIMSEQ_le`/`ennreal_le_epsilon`, or the simpler route of choosing `μ` with
   `exp(−μ ε) ≤ δ` for each `δ > 0`, then `ennreal_le_epsilon`.
   - Measurability of the event: it is `dend_in α k' {z. clock (fst z) ≤ clock k − ε}`, so use
     `dfresh_end_pair_sets` with the `dfresh_end` of `α` from G6.
7. **Union over ε.** Then
   `AE ω. ∀m. ¬(ends ∧ clock end ≤ clock k − 1/(m+1))` by `AE_all_countable` and
   `AE_iff_measurable`, which gives the claim.
8. Finally transfer through `dfbodyT_ends` and `dfbodyT_end_state`.

**Alternative**, if Ville is awkward here: a pathwise lemma that the zero-diffusion
coordinate of `SDE_md` integrates its drift. That would need new SDE-solution facts; the Ville
route reuses proved rules and is preferred.

#### S9. Invariant and overshoot

```isabelle
lemma IcT_sets: "IcT T n ∈ sets S"          (* unfold IcT_def; simp; measurable *)
lemma IcT_space: "k ∈ IcT T n ⟹ k ∈ space S" (* IcT_def *)
lemma Z0_IcT: "Z ∈ space S ⟹ Z0 Z ∈ IcT T 0"  (* Z0_space; get temp (Z0 Z) = 20 *)
lemma IcT_step:
  assumes k: "k ∈ IcT T n"
  shows "AE ω in M. dends (dfbodyT T) k ω ⟶ dend_state (dfbodyT T) k ω ∈ IcT T (Suc n)"
lemma overshoot_bound:
  assumes Z: "Z ∈ space S" and c: "25 < c"
  shows "emeasure M {ω∈space M. ereal c < app_sdl (dfdia (dpow (2 * n) (dfbodyT T)) ftemp) (Z0 Z, ω) ()}
    ≤ of_nat n * ennreal (sOff 25 / sOff c)"
```

**`IcT_step`.** Copy `Iloop_step`, with these additions.

- **Blocked case:** if `T ≤ clock k`, use `dfbodyT_not_ends`.
- **Even case** (`temp ≤ 20`, `clock < T`):
  - `ok = On_ok_md` at `dfupd k`;
  - frontier by G7 together with `On_slice` (rewrite the frontier set), then `frontier_lt_lt`;
  - the end has `temp = 25` or `clock = T`, so it lies in `IcT T (Suc n)` (odd).
- **Odd case** (`temp = 25`): analogous, with `Off_ok_md` and `frontier_gt_lt`; the end has
  `temp = 20` (≤ 20) or `clock = T`.
- **End-state space:** `dfresh_end_state_space` with the `dfresh_end` of the SDE from G6.

**`overshoot_bound`.** Apply `dfresh_pow_bound_first[where I="IcT T" and D="Dover T c" and q="λi. if even i then 0 else ennreal (sOff 25 / sOff c)" and n="2*n"]`.

- **`fb`, `mb`, `Z`, `I`, `Z0`, `inv`:** S7 and S9.
- **`D` (measurability of `Dover`):** as `body_event_sets`, using `dfresh_meas_bodyT`,
  `ftemp_meas` and `dshp_rcont_bodyT`, for both diamond terms. The `ftemp` term is
  `get temp ∘ fst`.
- **`DT`:** by `Dover_def`.
- **`f0`:** `ftemp (Z0 Z) = 20 ≤ c`.
- **`q`, the section bound at `k ∈ IcT T i`:**
  - If `T ≤ clock k`, the section is empty, because `dfbodyT_blocks` makes the two
    conditions contradictory.
  - If `i` is even, `dfbodyT_dia` and `OnT_temp_bound` give `⟨body⟩ftemp ≤ 25 < c`, so the
    section is empty.
  - If `i` is odd, `dfbodyT_dia` gives section ⊆ `{c < ⟨dfOffT T⟩ftemp (dfupd k, ·)}`; then
    `emeasure_mono` and `Off_stepT` (with `temp (dfupd k) = 25 ≤ 25`).
  - The section is measurable by `sets_Pair1`.
- **Sum:** `(∑i<2n. if even i then 0 else q) = n * q` by induction on `n`
  (`lessThan_Suc`, and `even (2n)`, `odd (2n+1)`).

#### S10. Many phases (glue proved in scratch; leaf lemmas new)

```isabelle
lemma Dfast_sets: "Dfast T u ∈ sets (S ⊗M M)"
lemma Dback_sets: "Dback T ∈ sets (S ⊗M M)"
lemma Dfast_section:
  assumes k: "k ∈ space S" and β: "0 ≤ β" and u: "0 ≤ u"
  shows "emeasure M (Pair k -` Dfast T u ∩ space M) ≤ ennreal (exp (heat_rate β * u - 5 * β))"
lemma Dback_section: "k ∈ space S ⟹ emeasure M (Pair k -` Dback T ∩ space M) ≤ 0"
lemma good_inv:
  assumes Z: "Z ∈ space S"
  shows "AE ω in M. ∀i. dends (dpow i (dfbodyT T)) (Z0 Z) ω ⟶
    dend_state (dpow i (dfbodyT T)) (Z0 Z) ω ∈ IcT T i"
lemma good_mono:
  assumes Z: "Z ∈ space S"
  shows "AE ω in M. ∀i. ω ∉ dend_in (dpow i (dfbodyT T)) (Z0 Z) (Dback T)"
lemma count_incl: … (scratch, proved)
lemma many_phases_bound:
  assumes Z: "Z ∈ space S" and β: "0 ≤ β" and u: "0 < u" and n: "T < real n * u"
  shows "emeasure M (dend_in (dpow (2 * n) (dfbodyT T)) (Z0 Z) {z ∈ space (S ⊗M M). get⇘clock⇙ (fst z) < T})
    ≤ ennreal (real n * exp (heat_rate β * u - 5 * β) / (real n - T / u))"   (scratch, proved)
```

**`Dfast_sets`, `Dback_sets`.** Rewrite `∃z'. tr_fin (…) = Some z' ∧ P z'` as
`case_option False P (tr_fin …)`. Then use:

- `measurable_case_option_measure`-style reasoning on `dmp_fin` (the measurability of
  `tr_fin` from `dfresh_meas_bodyT`; see `dfresh_meas_def` and
  `sdl_space.dshp_measurable_*`);
- `get temp`/`get clock` measurability.

If a direct lemma exists for `{z. case tr_fin (dtr β z ()) of Some z' ⇒ P z z' | None ⇒ False}`,
find it with `find_theorems name: dmp_fin` and `find_theorems "tr_fin (dtr _ _ _)" measurable`.
Otherwise, write the set as the preimage of `{(z, Some z') | P z z'}` under
`z ↦ (z, map_option … (tr_fin …))`.

This is the riskiest measurability step (Part D).

**`Dfast_section`.** Case split on `k`.

1. **`T ≤ clock k`:** the section is empty, by `dfbodyT_blocks`.
2. **`20 < temp k`:** the section is empty, by `Dfast_def`.
3. **Otherwise:** `k' = dfupd k`. Every `ω` in the section has:
   - `dfOnT` ending from `k'` with `temp' ≥ 25` and `clock' < clock k + u`, by
     `dfbodyT_fin_pass` and `dfbodyT_end_state`;
   - hence `ψ β end ≥ lv`, where `lv = exp (25β − λ (clock k + u))`, `λ = heat_rate β ≥ 0`;
     use `inc_pos`, `exp_le_cancel_iff` and `mult_left_mono`;
   - hence `ω ∈ {lv ≤ ⟨dfassign id ;D dfOnT T⟩ lift ψ (k', ·)}`, as in step 5 of
     `body_clock_mono`.

   Then `heat_ville[OF dfupd_space β _]` gives the bound
   `≤ ψ β k' / lv = exp (β temp k − λ clock k) / exp (25β − λ clock k − λu)`.

   This is `≤ exp (λu − 5β)`, using `temp k ≤ 20`, `β ≥ 0`, `exp_diff` and `exp_le_cancel_iff`.
   Convert from `𝒫` to `emeasure` as at the end of `Off_step`; measurability is as for `E'`
   in `Off_step`.

**`Dback_section`.**

- `T ≤ clock k`: the section is empty.
- Otherwise the section is a null set, by `body_clock_mono` (`dfin_eq` turns `tr_fin = Some z'`
  into `dends` and the end state).
- Use `sets_Pair1[OF Dback_sets]` with `AE_iff_measurable` or `emeasure_eq_0_AE`.

**`good_inv`.**

```isabelle
AE_all_countable[THEN iffD2, OF allI, OF dfresh_pow_inv[OF dfresh_end_bodyT dfresh_meas_pos[OF dfresh_meas_bodyT] Z0_space[OF Z] IcT_sets Z0_IcT[OF Z] IcT_step]]
```

**`good_mono`.**

- For each `i`, `dfresh_pow_hit(2)` with `I = λ_. space S`, `D = Dback T` and `q = 0` gives
  measure 0.
  - The invariant `space S` is as in `many_phases_bound`'s `invS`.
- Then `AE_iff_measurable` per `i` and `AE_all_countable`.

#### S11. Main theorem and corollary (scratch, proved)

Paste `dfsystemT_bound` and `dfsystemT_bound_explicit` from the Appendix. They use only the
lemmas above.

#### S12. Integration

1. Update ROOT(s) per C.1.
2. Add SOUNDNESS #41 (Part F).
3. Tick PLAN MS.4. Record the guard change and the theory names, and note U1/U2 placement
   (upstream, or staged for MD.7).
4. Run builds per Part E.

---------------------------------------------------------------------------------------------

## Part D. Risks

1. **Heap rebuild for U1/U2.** Rebuilding `Ito_Integral` and `SdL_Base` disturbs every
   server started from those heaps, including other agents' servers (`sdl_t457`,
   `sdl_ms4`). Use the C.1.1 fallback unless the orchestrator confirms the servers are idle.
   - Memory budget (one Isabelle server at a time on this machine): stop your own server
     before a full build.
2. **Concurrent ROOT edits.** MS.3 has landed, but other milestones may be editing `ROOT`.
   Re-read it just before editing, and append only.
3. **Numbering.** #41 is free at `37276a1`. If another entry lands first, renumber and update
   the PLAN tick.
4. **Measurability of `Dfast` and `Dback`.** This is the least-tested area: no scratch proof.
   Budget time for it; see the hint in S10.
   - **Fallback:** strengthen `Dfast` and `Dback` to sets written via `dend_in`-style events
     of the *components*. For example, define `Dfast` only through the On-SDE's `tr_fin` from
     `dfupd (fst z)`; `dfresh_meas_dSDE_fresh_md[OF On_meas_md]` then gives `dmp_fin`
     measurability directly.
5. **The `AE` over all iterations** (`good_inv`, `good_mono`). This needs countably many null
   sets; `AE_all_countable` handles it. The dependence on `T` must be fixed (pitfall C.2.3).
6. **`body_clock_mono`.** This is the longest new proof (S8 outline). If it stalls, the two
   SDE branches can be done separately by copy, rather than abstracting the drift.
7. **Strength of the bound.** The bound grows linearly in `T` and inherits the literal drift
   of #16. The cooling escape ratio `sOff 25 / sOff c` is not small unless
   `decrease_rate ≪ 25`. This is the model's real behaviour (#33), not slack in the proof.
   The `heat_rate` term is a Chernoff-type bound, so it is not tight.
   - State all of this in #41, so nobody reads the result as "the thermostat is safe".
8. **The `tc_σ` driver column is `unit`.** `dSDE_fresh` (after T12) is polymorphic in the
   driver index type, but some rules may fix it to `unit`. The scratch rules unified with
   `unit`, so keep it.
9. **No vacuity.** The vector rules have no coefficient premise. `On_ok_md` and `Off_ok_md`
   (S5) must be proved and cited, as #40 does with `example_2d_ok`.

---------------------------------------------------------------------------------------------

## Part E. Validation commands

```bash
source /tmp/claude-1000/s/946293245611/scratchpad/ms4-env.sh  # or set isa/server per AGENTS.md
P=/home/cplaursen/Documents/Isabelle/Isabelle-SdL
$isa ic2 check -n $server $P/SdL_Dense_Fresh_horizon.thy --command-timeout 60
$isa ic2 check status -n $server       # poll until the verdict names Draft/SdL.SdL_Dense_Fresh_horizon
$isa ic2 query sorry $P/SdL_Dense_Fresh_horizon.thy -n $server
$isa ic2 check -n $server $P/SdL_Dense_Fresh_thermostat_clock.thy --command-timeout 60
$isa ic2 check status -n $server
$isa ic2 query sorry $P/SdL_Dense_Fresh_thermostat_clock.thy -n $server
```

`check status` right after submission may still show the previous verdict. Wait until
`theories=` names the target theory.

**Regression check.** The existing thermostat theories must be unchanged:

```bash
cd $P && git diff --stat 37276a1 -- SdL_thermostat.thy SdL_Dense_thermostat.thy \
   SdL_Dense_Fresh_thermostat.thy SdL_Dense_Fresh_loop.thy   # must be empty
grep -n "sorry\|oops\|axiomatization" SdL_Dense_Fresh_horizon.thy SdL_Dense_Fresh_thermostat_clock.thy
```

**Final builds.** Run these once, with no other server running.

- Development build with Isabelle2025-2. If U1/U2 go upstream, first build `Ito_Integral`
  with `-d` set to its directory.
  ```bash
  $ISA_DEV build -b -j 2 -o threads=4 -d <AFP_DEV/upstream dirs per README> -D $P
  ```
- Release build with Isabelle2026, using the release AFP:
  ```bash
  $ISA_RELEASE build -b -j 2 -o threads=4 -d <AFP_RELEASE/upstream dirs per README> -D $P
  ```

Report each build separately. Do not report a 2025-2 check as a 2026 build.

---------------------------------------------------------------------------------------------

## Part F. Draft SOUNDNESS #41

```markdown
### 41. The thermostat bound with a true time horizon (MS.4; closes the restatement of #33)
- #33 bounded the thermostat per number of loop iterations, because the logic then had no
  multi-dimensional SDE in which a clock could evolve with `dt` beside `temp`. With the
  Euclidean `SDE` (T12, #39) the clock is now expressible, and Decision 11 is met with a time
  horizon. The iteration-horizon results of #33 (`dfsystem_upto_bound`, `dfsystem_upto_safe`,
  `dfsystem_SUP`) are kept unchanged as regressions.
- Model (`SdL_Dense_Fresh_thermostat_clock`, locale `thermostat_clock` = `thermostat_loop` +
  a dataspace variable `clock :: real` + `clock_put_meas`, `clock_get_meas`, the analogues of
  the #32 assumptions for `temp`): a 2-D SDE on the lens `temp +⇩L clock` with one driver,
  drift `(temp + increase_rate, 1)` resp. `(temp − decrease_rate, 1)`, diffusion `(0.1, 0)`.
  The drifts are the literal ones of #16.
- Guard: PLAN asked for `clock ≤ T`; the formal guard is `clock < T`, both in the SDE domains
  `(temp < 25 ∧ clock < T)` and `(temp > 20 ∧ clock < T)` and in the loop test
  `dfbodyT T = ?(clock < T) ; (update ; mode)`. An SDE domain must be open (`sde_open`); with
  `clock ≤ T` the SDE is not admissible anywhere and stops at once, which would make every
  bound vacuous. With `<` the SDE stops at the first time `clock = T` — the same stopping time
  a closed guard would give — and the loop body blocks once `clock ≥ T` (Decision 10), so
  `dfsystemT T = [temp ↝ 20, clock ↝ 0] ; (dfbodyT T)*` observes exactly the time
  interval `[0, T]`. Non-vacuity: `On_ok_md`/`Off_ok_md` show `sde_ok_md` whenever the
  domain holds.
- Bound (`dfsystemT_bound`): for `Z ∈ space S`, `temp Z ≤ c`, `25 < c`, `β ≥ 0`, `u > 0` and
  `T < n·u`,
  `P(c < ⟨dfsystemT T⟩ temp) ≤ n · sOff 25 / sOff c + n·exp(λu − 5β) / (n − T/u)` with
  `λ = heat_rate β = β(25 + increase_rate) + β²/200`. Explicit form
  (`dfsystemT_bound_explicit`, `β > 0`):
  `P(c < ⟨dfsystemT T⟩ temp) ≤ (⌈2λT⌉ + 1) · sOff 25 / sOff c + 2·exp(1 − 5β)`.
  Proof: the 2n-th iterate either already exceeds `c` (cooling escapes, bounded per phase by
  the scale function as in #33; heating phases cannot exceed 25) or ends with `clock < T`;
  the latter forces more than `n − T/u` heating phases of duration `< u`, each of which has
  probability at most `exp(λu − 5β)` by Ville's inequality for `exp(β·temp − λ·clock)`
  (a supermartingale on the heating domain).
- Caveats: the bound grows linearly in `T` and is small only when `sOff 25 / sOff c` is
  (i.e. `decrease_rate` well below 25, #16/#33); the phase-count term is a Chernoff-type bound
  and not tight. This is a probability bound for the stated model, not a safety guarantee
  for the thermostat.
- New generic results: `dfdia_star_horizon` (a loop whose body blocks outside a guard),
  `dfresh_pow_bound_first` (union bound over first exceedances), `emeasure_count_ge`
  (Markov for counts), `card_short_steps`, `dfresh_end_dSDE_md_all`,
  `dSDE_fresh_md_end_frontier` (`SdL_Dense_Fresh_horizon`); `ito_c2_on_md_blinfun_affine`,
  `ito_c2_on_md_compose_real_on` (<Ito_Integral `Ito_Dynkin_Vector_Extras` | staged in
  `SdL_Dense_Fresh_horizon` for MD.7>).
```

---------------------------------------------------------------------------------------------

## Appendix. Scratch theories (verbatim; IC2 `ok` on `sdl_ms4`)

The `sorry` lines in `MS4_Stmts` are exactly the lemmas to be proved in S4–S10. Statements
marked as proved there carry their final proofs.

### MS4_U.thy

```isabelle
theory MS4_U
  imports MS4_Base
begin

text \<open>U1: a bounded linear functional plus a constant is C^2.\<close>
lemma ito_c2_on_md_blinfun_affine:
  fixes l :: "'v::euclidean_space \<Rightarrow>\<^sub>L real"
  shows "ito_c2_on_md S (\<lambda>x. l x + a) (\<lambda>_. l) (\<lambda>_. 0)"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x
  show "((\<lambda>x. blinfun_apply l x + a) has_derivative blinfun_apply l) (at x)"
    by (auto intro!: derivative_eq_intros blinfun.bounded_linear_right)
  show "((\<lambda>_. l) has_derivative blinfun_apply 0) (at x)"
    by (simp add: has_derivative_const zero_blinfun.rep_eq)
qed simp

text \<open>U2: ito_c2_on_md_compose_real with the outer function C^2 only on a set containing the range.\<close>
lemma ito_c2_on_md_compose_real_on:
  fixes h :: "'v::euclidean_space \<Rightarrow> real"
  assumes q: "ito_c2_on U q q' q''" and h: "ito_c2_on_md S h Dh D2h" and hU: "h ` S \<subseteq> U"
  shows "ito_c2_on_md S (\<lambda>x. q (h x)) (\<lambda>x. q' (h x) *\<^sub>R Dh x)
    (\<lambda>x. q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))"
  unfolding ito_c2_on_md_def
proof (intro conjI ballI)
  fix x assume x: "x \<in> S"
  have hx: "h x \<in> U" using hU x by blast
  note dh = ito_c2_on_mdD(1,2)[OF h x]
  have dq: "(q has_derivative (*) (q' (h x))) (at (h x))"
    "(q' has_derivative (*) (q'' (h x))) (at (h x))"
    using ito_c2_onD(1,2)[OF q hx] by (simp_all add: has_field_derivative_def)
  have c1: "((\<lambda>x. q (h x)) has_derivative (\<lambda>u. q' (h x) * Dh x u)) (at x)"
    using diff_chain_at[OF dh(1) dq(1)] by (simp add: comp_def)
  then show "((\<lambda>x. q (h x)) has_derivative blinfun_apply (q' (h x) *\<^sub>R Dh x)) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.scaleR_left)
  have c2: "((\<lambda>x. q' (h x)) has_derivative (\<lambda>u. q'' (h x) * Dh x u)) (at x)"
    using diff_chain_at[OF dh(1) dq(2)] by (simp add: comp_def)
  have "((\<lambda>x. q' (h x) *\<^sub>R Dh x) has_derivative (\<lambda>u. q' (h x) *\<^sub>R D2h x u + (q'' (h x) * Dh x u) *\<^sub>R Dh x)) (at x)"
    by (rule has_derivative_scaleR[OF c2 dh(2)])
  then show "((\<lambda>x. q' (h x) *\<^sub>R Dh x) has_derivative
      blinfun_apply (q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))) (at x)"
    by (rule has_derivative_eq_rhs) (simp add: fun_eq_iff blinfun.add_left blinfun.scaleR_left
        blinfun_scaleR_left.rep_eq mult.commute)
next
  have cq: "continuous_on U q'" "continuous_on U q''"
    using ito_c2_on_continuous_on(2)[OF q] ito_c2_onD(3)[OF q] by blast+
  note ch = ito_c2_on_md_continuous_on[OF h] ito_c2_on_mdD(3)[OF h]
  have sl: "continuous_on S (\<lambda>x. blinfun_scaleR_left (Dh x))"
    by (intro bounded_linear.continuous_on[OF bounded_linear_blinfun_scaleR_left] ch)
  have "continuous_on S (\<lambda>x. q' (h x))" "continuous_on S (\<lambda>x. q'' (h x))"
    by (intro continuous_on_compose2[OF cq(1) ch(1) hU] continuous_on_compose2[OF cq(2) ch(1) hU])+
  then show "continuous_on S (\<lambda>x. q' (h x) *\<^sub>R D2h x + q'' (h x) *\<^sub>R (blinfun_scaleR_left (Dh x) o\<^sub>L Dh x))"
    by (intro continuous_intros ch sl)
qed

end
```

### MS4_Gen.thy

```isabelle
theory MS4_Gen
  imports MS4_U
begin

section \<open>Generic horizon lemmas (planned SdL_Dense_Fresh_horizon)\<close>

text \<open>G5: Markov's inequality for a count of events.\<close>
lemma emeasure_count_ge:
  assumes F: "\<And>i. i < n \<Longrightarrow> F i \<in> sets M" and K: "0 < K"
  shows "emeasure M {\<omega>\<in>space M. K \<le> (\<Sum>i<n. indicator (F i) \<omega> :: real)}
    \<le> (\<Sum>i<n. emeasure M (F i)) / ennreal K"
proof -
  define g where "g \<omega> = (\<Sum>i<n. indicator (F i) \<omega> :: ennreal)" for \<omega>
  have gm: "g \<in> borel_measurable M" unfolding g_def using F by (intro borel_measurable_sum) simp
  have eq: "{\<omega>\<in>space M. K \<le> (\<Sum>i<n. indicator (F i) \<omega> :: real)} = {\<omega>\<in>space M. 1 \<le> ennreal (1 / K) * g \<omega>}"
  proof (intro Collect_cong conj_cong refl)
    fix \<omega>
    have "g \<omega> = ennreal (\<Sum>i<n. indicator (F i) \<omega> :: real)"
      unfolding g_def by (simp add: ennreal_indicator[symmetric] sum_ennreal)
    then show "(K \<le> (\<Sum>i<n. indicator (F i) \<omega> :: real)) = (1 \<le> ennreal (1 / K) * g \<omega>)"
      using K by (simp add: ennreal_mult''[symmetric] ennreal_le_iff field_simps sum_nonneg del: ennreal_1)
  qed
  have "emeasure M {\<omega>\<in>space M. 1 \<le> ennreal (1 / K) * g \<omega>} \<le> ennreal (1 / K) * set_nn_integral M (space M) g"
    by (rule nn_integral_Markov_inequality) (use gm in auto)
  also have "set_nn_integral M (space M) g = (\<Sum>i<n. emeasure M (F i))"
  proof -
    have "set_nn_integral M (space M) g = (\<integral>\<^sup>+\<omega>. (\<Sum>i<n. indicator (F i) \<omega>) \<partial>M)"
      unfolding g_def by (intro nn_integral_cong) (simp add: indicator_def)
    also have "\<dots> = (\<Sum>i<n. \<integral>\<^sup>+\<omega>. indicator (F i) \<omega> \<partial>M)"
      by (rule nn_integral_sum) (use F in auto)
    also have "\<dots> = (\<Sum>i<n. emeasure M (F i))"
      by (rule sum.cong) (use F in auto)
    finally show ?thesis .
  qed
  finally show ?thesis unfolding eq using K by (simp add: divide_ennreal_def inverse_ennreal mult.commute divide_inverse)
qed

text \<open>G8: if the increments of @{term C} over @{text "2n"} steps are non-negative and add up to
  less than @{term T}, more than @{text "n - T/u"} of the even-indexed increments are below @{term u}.\<close>
lemma card_short_steps:
  fixes C :: "nat \<Rightarrow> real"
  assumes mono: "\<And>i. i < 2 * n \<Longrightarrow> C i \<le> C (Suc i)" and tot: "C (2 * n) - C 0 < T" and u: "0 < u"
  shows "real n - T / u < real (card {j. j < n \<and> C (Suc (2 * j)) - C (2 * j) < u})"
proof -
  define L where "L = {j. j < n \<and> u \<le> C (Suc (2 * j)) - C (2 * j)}"
  define Sh where "Sh = {j. j < n \<and> C (Suc (2 * j)) - C (2 * j) < u}"
  have fin: "finite L" "finite Sh" unfolding L_def Sh_def by auto
  have part: "L \<union> Sh = {..<n}" "L \<inter> Sh = {}" unfolding L_def Sh_def by auto
  have card: "card L + card Sh = n" using card_Un_disjoint[OF fin part(2)] part(1) by simp
  have tel: "(\<Sum>i<m. C (Suc i) - C i) = C m - C 0" for m by (induction m) simp_all
  have "real (card L) * u = (\<Sum>j\<in>L. u)" by simp
  also have "\<dots> \<le> (\<Sum>j\<in>L. C (Suc (2 * j)) - C (2 * j))" by (rule sum_mono) (simp add: L_def)
  also have "\<dots> \<le> (\<Sum>j<n. C (Suc (2 * j)) - C (2 * j))"
    by (rule sum_mono2) (use mono in \<open>auto simp: L_def\<close>)
  also have "\<dots> \<le> (\<Sum>i<2 * n. C (Suc i) - C i)"
  proof -
    have "(\<Sum>j<n. C (Suc (2 * j)) - C (2 * j)) = (\<Sum>i\<in>(\<lambda>j. 2 * j) ` {..<n}. C (Suc i) - C i)"
      by (subst sum.reindex) (auto simp: inj_on_def)
    also have "\<dots> \<le> (\<Sum>i<2 * n. C (Suc i) - C i)"
      by (rule sum_mono2) (use mono in auto)
    finally show ?thesis .
  qed
  also have "\<dots> < T" using tel tot by simp
  finally have "real (card L) < T / u" using u by (simp add: field_simps)
  then show ?thesis using card by (simp add: Sh_def[symmetric])
qed

text \<open>Frontier of an open box in the plane.\<close>
lemma frontier_lt_lt:
  "v \<in> frontier {v :: real \<times> real. fst v < a \<and> snd v < b} \<Longrightarrow>
     (fst v = a \<and> snd v \<le> b) \<or> (snd v = b \<and> fst v \<le> a)"
proof -
  assume v: "v \<in> frontier {v :: real \<times> real. fst v < a \<and> snd v < b}"
  have op: "open {v :: real \<times> real. fst v < a \<and> snd v < b}"
    by (intro open_Collect_conj open_Collect_less continuous_intros)
  have cl: "closure {v :: real \<times> real. fst v < a \<and> snd v < b} \<subseteq> {v. fst v \<le> a \<and> snd v \<le> b}"
    by (rule closure_minimal) (auto intro!: closed_Collect_conj closed_Collect_le continuous_intros)
  have "v \<in> closure {v :: real \<times> real. fst v < a \<and> snd v < b}" "v \<notin> {v :: real \<times> real. fst v < a \<and> snd v < b}"
    using v op by (auto simp: frontier_def interior_open)
  then show ?thesis using cl by auto
qed

lemma frontier_gt_lt:
  "v \<in> frontier {v :: real \<times> real. a < fst v \<and> snd v < b} \<Longrightarrow>
     (fst v = a \<and> snd v \<le> b) \<or> (snd v = b \<and> a \<le> fst v)"
proof -
  assume v: "v \<in> frontier {v :: real \<times> real. a < fst v \<and> snd v < b}"
  have op: "open {v :: real \<times> real. a < fst v \<and> snd v < b}"
    by (intro open_Collect_conj open_Collect_less continuous_intros)
  have cl: "closure {v :: real \<times> real. a < fst v \<and> snd v < b} \<subseteq> {v. a \<le> fst v \<and> snd v \<le> b}"
    by (rule closure_minimal) (auto intro!: closed_Collect_conj closed_Collect_le continuous_intros)
  have "v \<in> closure {v :: real \<times> real. a < fst v \<and> snd v < b}" "v \<notin> {v :: real \<times> real. a < fst v \<and> snd v < b}"
    using v op by (auto simp: frontier_def interior_open)
  then show ?thesis using cl by auto
qed

end
```

### MS4_Defs.thy

```isabelle
theory MS4_Defs
  imports MS4_Base
begin

declare [[literal_variables]]

dataspace thermostat_clk = thermostat +
  variables clock :: real

locale thermostat_clock = thermostat_loop + thermostat_clk increase_rate decrease_rate temp state clock
  for clock +
  assumes clock_put_meas: "(\<lambda>(k, v). put\<^bsub>clock\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    and clock_get_meas [measurable]: "get\<^bsub>clock\<^esub> \<in> borel_measurable S"
begin

abbreviation "tc \<equiv> temp +\<^sub>L clock"

abbreviation On_b where
  "On_b \<equiv> \<lambda>s. (get\<^bsub>temp\<^esub> s + increase_rate, 1::real)"
abbreviation Off_b where
  "Off_b \<equiv> \<lambda>s. (get\<^bsub>temp\<^esub> s - decrease_rate, 1::real)"
abbreviation tc_\<sigma> where
  "tc_\<sigma> \<equiv> \<lambda>(s::'s) (_::unit). (0.1::real, 0::real)"

definition "dfOnT T \<equiv> dSDE_fresh tc On_b tc_\<sigma> (temp < 25 \<and> clock < T)\<^sub>e"
definition "dfOffT T \<equiv> dSDE_fresh tc Off_b tc_\<sigma> (temp > 20 \<and> clock < T)\<^sub>e"

definition "dfmodeT T \<equiv> dcond (\<lambda>z. (state = On)\<^sub>e (fst z)) (dfOnT T) (dfOffT T)"

definition "dfbodyT T \<equiv> dftest (clock < T)\<^sub>e ;\<^sub>D (dfupdate_state ;\<^sub>D dfmodeT T)"

definition "dfsystemT T \<equiv> dfassign [temp \<leadsto> 20, clock \<leadsto> 0] ;\<^sub>D dstar (dfbodyT T)"

term "dfsystemT T"
term tc_\<sigma>
term On_b
lemma "vwb_lens tc" by (simp add: plus_vwb_lens)

end
end
```

### MS4_Calc.thy

```isabelle
theory MS4_Calc
  imports MS4_Defs MS4_U
begin

declare [[literal_variables]]

context thermostat_clock
begin

lemma tc_vwb: "vwb_lens tc" by (simp add: plus_vwb_lens)

lemma tc_get [simp]:
  "get\<^bsub>temp\<^esub> (put\<^bsub>tc\<^esub> k v) = fst v" "get\<^bsub>clock\<^esub> (put\<^bsub>tc\<^esub> k v) = snd v"
  by (simp_all add: lens_plus_def split_beta lens_indep_get)

lemma tc_get_pair: "get\<^bsub>tc\<^esub> k = (get\<^bsub>temp\<^esub> k, get\<^bsub>clock\<^esub> k)"
  by (simp add: lens_plus_def)

lemma On_slice: "{v. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)} = {v. fst v < 25 \<and> snd v < T}"
  by simp

lemma Off_slice: "{v. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)} = {v. 20 < fst v \<and> snd v < T}"
  by simp

lemma tc_fst_c2: "ito_c2_on_md A (\<lambda>v::real \<times> real. fst v) (\<lambda>_. fst_blinfun) (\<lambda>_. 0)"
  using ito_c2_on_md_blinfun_affine[of A fst_blinfun 0] by simp

abbreviation "sOffd \<equiv> scale_dens decrease_rate 0.1"
abbreviation "sOffd' \<equiv> (\<lambda>y. - (2 * (y - decrease_rate) / 0.1\<^sup>2) * scale_dens decrease_rate 0.1 y)"

lemma Off_scale_c2_on:
  "ito_c2_on_md {v. 20 < fst v \<and> snd v < T} (\<lambda>v. sOff (fst v))
     (\<lambda>v. sOffd (fst v) *\<^sub>R fst_blinfun)
     (\<lambda>v. sOffd (fst v) *\<^sub>R 0 + sOffd' (fst v) *\<^sub>R (blinfun_scaleR_left fst_blinfun o\<^sub>L fst_blinfun))"
  apply (rule ito_c2_on_md_compose_real_on[where U="{20<..}"])
  using scale_fn_c2[of 20 decrease_rate "0.1"] apply simp
  using ito_c2_on_md_blinfun_affine[of "{v. 20 < fst v \<and> snd v < T}" fst_blinfun 0] apply simp
  by auto

lemma Off_scale_c2T: "sde_c2_md tc (temp > 20 \<and> clock < T)\<^sub>e (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))"
  unfolding sde_c2_md_def
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)} (\<lambda>v. sOff (get\<^bsub>temp\<^esub> (put\<^bsub>tc\<^esub> k v))) D D2"
    unfolding Off_slice tc_get using Off_scale_c2_on by blast
  show "continuous_on (closure {v. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)}) (\<lambda>v. sOff (get\<^bsub>temp\<^esub> (put\<^bsub>tc\<^esub> k v)))"
    unfolding tc_get by (rule continuous_on_compose2[OF scale_fn_cont continuous_on_fst]) (auto intro: continuous_intros)
qed

lemma Off_open: "sde_open tc (temp > 20 \<and> clock < T)\<^sub>e"
  unfolding sde_open_def Off_slice by (intro allI open_Collect_conj open_Collect_less continuous_intros)

lemma Off_scale_genT:
  "(temp > 20 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl ((temp > 20 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "20 < get\<^bsub>temp\<^esub> k \<and> get\<^bsub>clock\<^esub> k < T")
    case True
    have pg: "put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k) = k" using tc_vwb by simp
    have "app_sdl (L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) (put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k)) \<omega> =
        ereal (ito_generator_md (\<lambda>u. Off_b (put\<^bsub>tc\<^esub> k u)) (\<lambda>i u. tc_\<sigma> (put\<^bsub>tc\<^esub> k u) i)
          (\<lambda>v. sOffd (fst v) *\<^sub>R fst_blinfun)
          (\<lambda>v. sOffd (fst v) *\<^sub>R 0 + sOffd' (fst v) *\<^sub>R (blinfun_scaleR_left fst_blinfun o\<^sub>L fst_blinfun)) (get\<^bsub>tc\<^esub> k))"
      by (rule L_md_SdL_fun_slice[OF tc_vwb Off_open]) (use Off_scale_c2_on[of T] True in \<open>auto simp: tc_get_pair\<close>)
    also have "\<dots> = 0"
      by (simp add: ito_generator_md_def tc_get_pair blinfun.scaleR_left blinfun_scaleR_left.rep_eq blinfun.diff_left blinfun.minus_left blinfun_apply_blinfun_compose
          scale_dens_def field_simps power2_eq_square)
    finally have "app_sdl (L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) k \<omega> = 0"
      by (simp only: pg)
    then show ?thesis using True
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis
      by (auto simp: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

lemma ito_c2_on_exp: "ito_c2_on UNIV exp exp exp"
  by (simp add: ito_c2_on_def DERIV_exp continuous_on_exp continuous_on_id)

abbreviation "tc_lin a b \<equiv> a *\<^sub>R fst_blinfun + b *\<^sub>R (snd_blinfun :: (real \<times> real) \<Rightarrow>\<^sub>L real)"

lemma tc_lin_apply [simp]: "blinfun_apply (tc_lin a b) v = a * fst v + b * snd v"
  by (simp add: blinfun.add_left blinfun.scaleR_left)

lemma tc_exp_c2_on:
  "ito_c2_on_md A (\<lambda>v. exp (a * fst v + b * snd v + e))
     (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R tc_lin a b)
     (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R 0 + exp (a * fst v + b * snd v + e) *\<^sub>R (blinfun_scaleR_left (tc_lin a b) o\<^sub>L tc_lin a b))"
  using ito_c2_on_md_compose_real[OF ito_c2_on_exp ito_c2_on_md_blinfun_affine[of A "tc_lin a b" e]] by simp

lemma tc_exp_c2: "sde_c2_md tc H (\<lambda>s. exp (a * get\<^bsub>temp\<^esub> s + b * get\<^bsub>clock\<^esub> s + e))"
  unfolding sde_c2_md_def tc_get
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. H (put\<^bsub>tc\<^esub> k v)} (\<lambda>v. exp (a * fst v + b * snd v + e)) D D2"
    using tc_exp_c2_on by blast
  show "continuous_on (closure {v. H (put\<^bsub>tc\<^esub> k v)}) (\<lambda>v. exp (a * fst v + b * snd v + e))"
    by (intro continuous_intros)
qed

lemma tc_exp_gen:
  assumes Hop: "sde_open tc H" and Hk: "H k"
  shows "app_sdl (L_md tc bb (\<lambda>s (_::unit). (s1, s2)) (SdL_fun (\<lambda>s. exp (a * get\<^bsub>temp\<^esub> s + b * get\<^bsub>clock\<^esub> s + e)))) k \<omega>
     = ereal (exp (a * get\<^bsub>temp\<^esub> k + b * get\<^bsub>clock\<^esub> k + e) * (a * fst (bb k) + b * snd (bb k) + (a * s1 + b * s2)\<^sup>2 / 2))"
proof -
  have pg: "put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k) = k" using tc_vwb by simp
  have "app_sdl (L_md tc bb (\<lambda>s (_::unit). (s1, s2)) (SdL_fun (\<lambda>s. exp (a * get\<^bsub>temp\<^esub> s + b * get\<^bsub>clock\<^esub> s + e)))) (put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k)) \<omega>
     = ereal (ito_generator_md (\<lambda>u. bb (put\<^bsub>tc\<^esub> k u)) (\<lambda>(i::unit) u. (s1, s2))
          (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R tc_lin a b)
          (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R 0 + exp (a * fst v + b * snd v + e) *\<^sub>R (blinfun_scaleR_left (tc_lin a b) o\<^sub>L tc_lin a b))
          (get\<^bsub>tc\<^esub> k))"
    by (rule L_md_SdL_fun_slice[OF tc_vwb Hop]) (use tc_exp_c2_on pg Hk in \<open>auto simp: tc_get_pair\<close>)
  also have "\<dots> = ereal (exp (a * get\<^bsub>temp\<^esub> k + b * get\<^bsub>clock\<^esub> k + e) * (a * fst (bb k) + b * snd (bb k) + (a * s1 + b * s2)\<^sup>2 / 2))"
    using pg by (simp add: ito_generator_md_def tc_get_pair blinfun.scaleR_left blinfun_scaleR_left.rep_eq
        blinfun.add_left blinfun_apply_blinfun_compose power2_eq_square algebra_simps)
  finally show ?thesis by (simp only: pg)
qed

end
end
```

### MS4_Ville.thy

```isabelle
theory MS4_Ville
  imports MS4_Stmts
begin

declare [[literal_variables]]

context thermostat_clock
begin

lemma put_tc_meas: "(\<lambda>(k, v). put\<^bsub>tc\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
proof -
  have a: "(\<lambda>p. (fst p, snd (snd p :: real \<times> real))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel"
    unfolding borel_prod[symmetric] by measurable
  have b: "(\<lambda>p. put\<^bsub>clock\<^esub> (fst p) (snd (snd p :: real \<times> real))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using measurable_compose[OF a clock_put_meas] by (simp add: split_beta')
  have c: "(\<lambda>p. (put\<^bsub>clock\<^esub> (fst p) (snd (snd p :: real \<times> real)), fst (snd p))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel"
    using b unfolding borel_prod[symmetric] by measurable
  have "(\<lambda>p. put\<^bsub>temp\<^esub> (put\<^bsub>clock\<^esub> (fst p) (snd (snd p :: real \<times> real))) (fst (snd p))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using measurable_compose[OF c temp_put_meas] by (simp add: split_beta')
  then show ?thesis by (simp add: lens_plus_def split_beta')
qed

lemma On_meas_md: "sde_meas_md S tc On_b tc_\<sigma> (temp < 25 \<and> clock < T)\<^sub>e"
  unfolding sde_meas_md_def
proof (intro conjI allI)
  show "(\<lambda>(k, v). put\<^bsub>tc\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule put_tc_meas)
  show "On_b \<in> borel_measurable S" by measurable
  show "\<And>i. (\<lambda>k. tc_\<sigma> k i) \<in> borel_measurable S" by simp
  show "{k \<in> space S. (temp < 25 \<and> clock < T)\<^sub>e k} \<in> sets S" by (simp; measurable)
  show "get\<^bsub>tc\<^esub> \<in> borel_measurable S" by (simp add: lens_plus_def; measurable)
  have e: "(\<lambda>(k, v). infdist v (- {u. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k u)})) =
      (\<lambda>p. infdist (snd p) (- {u::real \<times> real. fst u < 25 \<and> snd u < T}))"
    by (simp add: split_beta')
  have "continuous_on UNIV (\<lambda>v::real \<times> real. infdist v (- {u. fst u < 25 \<and> snd u < T}))"
    by (intro continuous_intros)
  then have "(\<lambda>v::real \<times> real. infdist v (- {u. fst u < 25 \<and> snd u < T})) \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_onI)
  then show "(\<lambda>(k, v). infdist v (- {u. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    unfolding e by measurable
qed

lemma On_open: "sde_open tc (temp < 25 \<and> clock < T)\<^sub>e"
  unfolding sde_open_def On_slice by (intro allI open_Collect_conj open_Collect_less continuous_intros)

abbreviation "\<psi> \<beta> \<equiv> (\<lambda>s. exp (\<beta> * get\<^bsub>temp\<^esub> s + (- heat_rate \<beta>) * get\<^bsub>clock\<^esub> s + 0))"

lemma heat_gen:
  assumes \<beta>: "0 \<le> \<beta>"
  shows "(temp < 25 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc On_b tc_\<sigma> (SdL_fun (\<psi> \<beta>)) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl ((temp < 25 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc On_b tc_\<sigma> (SdL_fun (\<psi> \<beta>))) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "get\<^bsub>temp\<^esub> k < 25 \<and> get\<^bsub>clock\<^esub> k < T")
    case True
    have g: "app_sdl (L_md tc On_b tc_\<sigma> (SdL_fun (\<psi> \<beta>))) k \<omega> =
        ereal (\<psi> \<beta> k * (\<beta> * fst (On_b k) + (- heat_rate \<beta>) * snd (On_b k) + (\<beta> * 0.1 + (- heat_rate \<beta>) * 0)\<^sup>2 / 2))"
      by (rule tc_exp_gen[OF On_open[of T]]) (use True in simp)
    have "\<beta> * (get\<^bsub>temp\<^esub> k + increase_rate) - heat_rate \<beta> + (\<beta> * 0.1)\<^sup>2 / 2 \<le> 0"
      using True \<beta> by (simp add: heat_rate_def power2_eq_square algebra_simps mult_left_mono)
    then have "\<psi> \<beta> k * (\<beta> * fst (On_b k) + (- heat_rate \<beta>) * snd (On_b k) + (\<beta> * 0.1 + (- heat_rate \<beta>) * 0)\<^sup>2 / 2) \<le> 0"
      by (simp add: mult_nonneg_nonpos)
    then show ?thesis using True g
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis by (auto simp: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

lemma heat_ville:
  assumes k: "k \<in> space S" and \<beta>: "0 \<le> \<beta>" and lv: "0 < lv"
  shows "\<P>(\<omega> in M. ereal lv \<le> app_sdl (dfdia (dfassign id ;\<^sub>D dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (k, \<omega>) ())
    \<le> \<psi> \<beta> k / lv"
proof -
  have \<psi>m: "\<psi> \<beta> \<in> borel_measurable S" by measurable
  have fe: "dfresh_end (sigma (space M) {}) (dfassign id) k" by (rule dfresh_end_assign) (simp_all add: k)
  show ?thesis unfolding dfOnT_def
  proof (rule dfresh_diff_md[OF tc_exp_c2 On_meas_md \<psi>m _ heat_gen[OF \<beta>] lv fe])
    show "\<And>s. 0 \<le> \<psi> \<beta> s" by simp
    show "app_sdl (dfdia (dfassign id) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (k, \<omega>) () \<le> ereal (lv * (\<psi> \<beta> k / lv))" for \<omega>
      using lv by (simp add: dfassign_def dassign SdL_fun.rep_eq)
  qed
qed

end
end
```

### MS4_Stmts.thy

```isabelle
theory MS4_Stmts
  imports MS4_Calc MS4_Gen
begin

declare [[literal_variables]]

context sdl_fresh
begin

text \<open>G4: the end of the (n+1)-th power is the end of the body from the end of the n-th.\<close>
lemma dends_pow_Suc:
  "dends (dpow (Suc i) \<beta>) Z \<omega> \<longleftrightarrow> dends (dpow i \<beta>) Z \<omega> \<and>
     dends \<beta> (dend_state (dpow i \<beta>) Z \<omega>) (dend_outcome (dpow i \<beta>) Z \<omega>)"
  by (auto simp: dends_def dend_state_def dend_outcome_def fin_dseq split: option.splits)

lemma dend_pow_Suc:
  assumes "dends (dpow (Suc i) \<beta>) Z \<omega>"
  shows "tr_fin (dtr \<beta> (dend_state (dpow i \<beta>) Z \<omega>, dend_outcome (dpow i \<beta>) Z \<omega>) ()) =
     Some (dend_state (dpow (Suc i) \<beta>) Z \<omega>, dend_outcome (dpow (Suc i) \<beta>) Z \<omega>)"
  using assms by (auto simp: dends_def dend_state_def dend_outcome_def fin_dseq split: option.splits)

lemma dends_pow_le: "i \<le> n \<Longrightarrow> dends (dpow n \<beta>) Z \<omega> \<Longrightarrow> dends (dpow i \<beta>) Z \<omega>"
proof (induction n)
  case (Suc n) then show ?case using dends_pow_Suc[of n \<beta> Z \<omega>] by (cases "i = Suc n") auto
qed simp

text \<open>G1/G2: the union bound over iterations, counting only the iteration in which a level is
  first exceeded.\<close>
lemma dfresh_pow_incl_first:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> ereal c < app_sdl (dfdia \<beta> f) z () \<Longrightarrow>
       app_sdl f z () \<le> ereal c \<Longrightarrow> z \<in> D"
  shows "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()} \<subseteq>
      {\<omega>\<in>space M. ereal c < app_sdl f (Z, \<omega>) ()} \<union> (\<Union>i<n. dend_in (dpow i \<beta>) Z D)"
proof (induction n)
  case 0
  then show ?case by (simp add: dtest)
next
  case (Suc n)
  obtain P where P: "dfresh_end P (dpow n \<beta>) Z" using dfresh_end_pow[OF fb mb Z] by blast
  have "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow (Suc n) \<beta>) f) (Z, \<omega>) ()} \<subseteq>
      {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()} \<union> dend_in (dpow n \<beta>) Z D"
  proof
    fix \<omega> assume \<omega>: "\<omega> \<in> {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow (Suc n) \<beta>) f) (Z, \<omega>) ()}"
    then have \<omega>M: "\<omega> \<in> space M" and lt: "ereal c < app_sdl (dfdia (dpow n \<beta> ;\<^sub>D \<beta>) f) (Z, \<omega>) ()" by auto
    show "\<omega> \<in> {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()} \<union> dend_in (dpow n \<beta>) Z D"
    proof (cases "ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()")
      case True then show ?thesis using \<omega>M by blast
    next
      case False
      from dseq_event_pred[where T="\<lambda>x. ereal c < x", OF lt False] obtain Z'' where
        Z'': "tr_fin (dtr (dpow n \<beta>) (Z, \<omega>) ()) = Some Z''" "ereal c < app_sdl (dfdia \<beta> f) Z'' ()" by blast
      have en: "dends (dpow n \<beta>) Z \<omega>" and Zeq: "Z'' = (dend_state (dpow n \<beta>) Z \<omega>, dend_outcome (dpow n \<beta>) Z \<omega>)"
        using Z''(1) by (simp_all add: dfin_eq split: if_splits)
      have sp: "Z'' \<in> space (S \<Otimes>\<^sub>M M)"
        using dfresh_end_state_space[OF P \<omega>M en] dfe_sp[OF P \<omega>M en] Zeq by (simp add: space_pair_measure)
      have "app_sdl f Z'' () \<le> app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()"
        using sdl_le_app[OF dfend_le, of "dpow n \<beta>" f "(Z, \<omega>)" "()"] Z''(1) by (simp add: dfend_app)
      then have "app_sdl f Z'' () \<le> ereal c" using False by simp
      then have "Z'' \<in> D" by (rule DT[OF sp Z''(2)])
      then show ?thesis using \<omega>M en Zeq by (simp add: dend_in_def)
    qed
  qed
  then show ?case using Suc.IH by (auto simp: lessThan_Suc)
qed

theorem dfresh_pow_bound_first:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S" and I: "\<And>n. I n \<in> sets S" and Z0: "Z \<in> I 0"
    and inv: "\<And>n k. k \<in> I n \<Longrightarrow> AE \<omega> in M. dends \<beta> k \<omega> \<longrightarrow> dend_state \<beta> k \<omega> \<in> I (Suc n)"
    and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> ereal c < app_sdl (dfdia \<beta> f) z () \<Longrightarrow>
       app_sdl f z () \<le> ereal c \<Longrightarrow> z \<in> D"
    and q: "\<And>n k. k \<in> I n \<Longrightarrow> emeasure M (Pair k -` D \<inter> space M) \<le> q n"
    and f0: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl f (Z, \<omega>) () \<le> ereal c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()} \<le> (\<Sum>i<n. q i)"
proof -
  note hit = dfresh_pow_hit[OF fb mb Z I Z0 inv D q]
  have "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()} \<subseteq> (\<Union>i<n. dend_in (dpow i \<beta>) Z D)"
    using dfresh_pow_incl_first[OF fb mb Z DT, where n=n] f0 by (force simp: not_less)
  then have "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) ()} \<le>
      emeasure M (\<Union>i<n. dend_in (dpow i \<beta>) Z D)"
    by (rule emeasure_mono) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i<n. emeasure M (dend_in (dpow i \<beta>) Z D))"
    by (rule emeasure_subadditive_finite) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i<n. q i)" by (rule sum_mono) (rule hit(2))
  finally show ?thesis .
qed

text \<open>G3: a loop whose body blocks outside a guard: above a level, either the first n
  iterations are, or the n-th iteration ends inside the guard.\<close>
lemma dfdia_star_horizon:
  assumes blk: "\<And>k \<omega>'. \<not> G k \<Longrightarrow> tr_fin (dtr \<beta> (k, \<omega>') ()) = None \<and>
       app_sdl (dfdia \<beta> f) (k, \<omega>') () = app_sdl f (k, \<omega>') ()"
    and lt: "ereal c < app_sdl (dfdia (dstar \<beta>) f) (Z, \<omega>) ()"
  shows "ereal c < app_sdl (dfdia (dpow n \<beta>) f) (Z, \<omega>) () \<or>
    (dends (dpow n \<beta>) Z \<omega> \<and> G (dend_state (dpow n \<beta>) Z \<omega>))"
proof -
  let ?d = "\<lambda>m. app_sdl (dfdia (dpow m \<beta>) f) (Z, \<omega>) ()"
  have step: "?d (Suc m) = sup (?d m) (case tr_fin (dtr (dpow m \<beta>) (Z, \<omega>) ()) of None \<Rightarrow> \<bottom>
      | Some z \<Rightarrow> app_sdl (dfdia \<beta> f) z ())" for m
    by (simp add: dseq_eq sup_sdl_app dfend_app)
  have mono1: "?d m \<le> ?d (Suc m)" for m
    unfolding step by (rule sup_ge1)
  have mono: "?d m \<le> ?d (m + j)" for m j
  proof (induction j)
    case (Suc j)
    have "?d m \<le> ?d (Suc (m + j))" by (rule order_trans[OF Suc.IH mono1])
    then show ?case by (simp only: add_Suc_right)
  qed simp
  show ?thesis
  proof (rule disjCI)
    assume nG: "\<not> (dends (dpow n \<beta>) Z \<omega> \<and> G (dend_state (dpow n \<beta>) Z \<omega>))"
    have claim: "?d (n + j) = ?d n \<and> (0 < j \<longrightarrow> tr_fin (dtr (dpow (n + j) \<beta>) (Z, \<omega>) ()) = None)" for j
    proof (induction j)
      case 0 then show ?case by simp
    next
      case (Suc j)
      show ?case
      proof (cases "tr_fin (dtr (dpow (n + j) \<beta>) (Z, \<omega>) ()) = None")
        case True
        then show ?thesis using Suc.IH by (simp add: dseq_eq sup_sdl_app dfend_app fin_dseq)
      next
        case False
        then have j0: "j = 0" using Suc.IH by auto
        then obtain z where z: "tr_fin (dtr (dpow n \<beta>) (Z, \<omega>) ()) = Some z" using False by auto
        have en: "dends (dpow n \<beta>) Z \<omega>" and zeq: "z = (dend_state (dpow n \<beta>) Z \<omega>, dend_outcome (dpow n \<beta>) Z \<omega>)"
          using z by (simp_all add: dfin_eq split: if_splits)
        have nGz: "\<not> G (fst z)" using nG en zeq by simp
        have b: "tr_fin (dtr \<beta> z ()) = None" "app_sdl (dfdia \<beta> f) z () = app_sdl f z ()"
          using blk[OF nGz, of "snd z"] by simp_all
        have "app_sdl f z () \<le> ?d n"
          using sdl_le_app[OF dfend_le, of "dpow n \<beta>" f "(Z, \<omega>)" "()"] z by (simp add: dfend_app)
        then show ?thesis using j0 z b by (simp add: dseq_eq sup_sdl_app dfend_app fin_dseq sup_absorb1)
      qed
    qed
    obtain m where m: "ereal c < ?d m" using lt by (auto simp: dfdia_star_SUP less_SUP_iff)
    show "ereal c < ?d n"
    proof (cases "m \<le> n")
      case True then show ?thesis using m mono[of m "n - m"] by (simp add: order_less_le_trans)
    next
      case False then show ?thesis using m claim[of "m - n"] by simp
    qed
  qed
qed

end

context sdl_fresh
begin

text \<open>G6/G7: fresh ends of the Euclidean fresh SDE from every state, and its end on the frontier.\<close>
lemma dfresh_end_dSDE_md_all:
  assumes x: "vwb_lens x" and k: "k \<in> space S" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. dfresh_end P (dSDE_fresh x b \<sigma> H) k"
  sorry

lemma dSDE_fresh_md_end_frontier:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  shows "AE \<omega> in M. dends (dSDE_fresh x b \<sigma> H) k \<omega> \<longrightarrow>
    get\<^bsub>x\<^esub> (dend_state (dSDE_fresh x b \<sigma> H) k \<omega>) \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
  sorry

end

context thermostat_clock
begin


definition heat_rate :: "real \<Rightarrow> real" where
  "heat_rate \<beta> = \<beta> * (25 + increase_rate) + \<beta>\<^sup>2 / 200"

definition "IcT T n = {k \<in> space S. T \<le> get\<^bsub>clock\<^esub> k \<or>
   (if even n then get\<^bsub>temp\<^esub> k \<le> 20 else get\<^bsub>temp\<^esub> k = 25)}"

definition "Dover T c = {z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (dfdia (dfbodyT T) ftemp) z () \<and>
   app_sdl ftemp z () \<le> ereal c}"

definition "Dfast T u = {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>temp\<^esub> (fst z) \<le> 20 \<and>
   (\<exists>z'. tr_fin (dtr (dfbodyT T) z ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
     get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> (fst z) + u)}"

definition "Dback T = {z \<in> space (S \<Otimes>\<^sub>M M).
   (\<exists>z'. tr_fin (dtr (dfbodyT T) z ()) = Some z' \<and> get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> (fst z))}"

abbreviation "Z0 Z \<equiv> put\<^bsub>clock\<^esub> (put\<^bsub>temp\<^esub> Z 20) 0"

lemma dfbodyT_blocks:
  "\<not> get\<^bsub>clock\<^esub> k < T \<Longrightarrow> tr_fin (dtr (dfbodyT T) (k, \<omega>) ()) = None \<and>
     app_sdl (dfdia (dfbodyT T) f) (k, \<omega>) () = app_sdl f (k, \<omega>) ()"
  sorry

lemma dfresh_end_bodyT: "k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P (dfbodyT T) k"
  sorry

lemma dfresh_meas_bodyT: "dfresh_meas (dfbodyT T)"
  sorry

lemma dshp_rcont_bodyT: "dshp_rcont (dfbodyT T) ftemp"
  sorry

lemma Z0_space: "Z \<in> space S \<Longrightarrow> Z0 Z \<in> space S"
  sorry

lemma dfsystemT_dia:
  "app_sdl (dfdia (dfsystemT T) ftemp) (Z, \<omega>) () =
    max (max (ereal (get\<^bsub>temp\<^esub> Z)) 20) (app_sdl (dfdia (dstar (dfbodyT T)) ftemp) (Z0 Z, \<omega>) ())"
  sorry

lemma OnT_temp_bound:
  assumes "get\<^bsub>temp\<^esub> k < 25" "get\<^bsub>clock\<^esub> k < T"
  shows "app_sdl (dfdia (dfOnT T) ftemp) (k, \<omega>) () \<le> 25"
  sorry

lemma Off_stepT:
  assumes k: "k \<in> space S" and t: "get\<^bsub>temp\<^esub> k \<le> 25" and c: "25 < c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dfOffT T) ftemp) (k, \<omega>) ()}
    \<le> ennreal (sOff 25 / sOff c)"
  sorry

lemma body_clock_mono:
  assumes k: "k \<in> space S"
  shows "AE \<omega> in M. dends (dfbodyT T) k \<omega> \<longrightarrow> get\<^bsub>clock\<^esub> k \<le> get\<^bsub>clock\<^esub> (dend_state (dfbodyT T) k \<omega>)"
  sorry

lemma IcT_step:
  assumes k: "k \<in> IcT T n"
  shows "AE \<omega> in M. dends (dfbodyT T) k \<omega> \<longrightarrow> dend_state (dfbodyT T) k \<omega> \<in> IcT T (Suc n)"
  sorry

lemma overshoot_bound:
  assumes Z: "Z \<in> space S" and c: "25 < c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow (2 * n) (dfbodyT T)) ftemp) (Z0 Z, \<omega>) ()}
    \<le> of_nat n * ennreal (sOff 25 / sOff c)"
  sorry

lemma IcT_sets: "IcT T n \<in> sets S"
  sorry

lemma IcT_space: "k \<in> IcT T n \<Longrightarrow> k \<in> space S"
  sorry

lemma Z0_IcT: "Z \<in> space S \<Longrightarrow> Z0 Z \<in> IcT T 0"
  sorry

lemma Dfast_sets: "Dfast T u \<in> sets (S \<Otimes>\<^sub>M M)"
  sorry

lemma Dback_sets: "Dback T \<in> sets (S \<Otimes>\<^sub>M M)"
  sorry

lemma Dfast_section:
  assumes k: "k \<in> space S" and \<beta>: "0 \<le> \<beta>" and u: "0 \<le> u"
  shows "emeasure M (Pair k -` Dfast T u \<inter> space M) \<le> ennreal (exp (heat_rate \<beta> * u - 5 * \<beta>))"
  sorry

lemma Dback_section: "k \<in> space S \<Longrightarrow> emeasure M (Pair k -` Dback T \<inter> space M) \<le> 0"
  sorry

lemma good_inv:
  assumes Z: "Z \<in> space S"
  shows "AE \<omega> in M. \<forall>i. dends (dpow i (dfbodyT T)) (Z0 Z) \<omega> \<longrightarrow>
    dend_state (dpow i (dfbodyT T)) (Z0 Z) \<omega> \<in> IcT T i"
  sorry

lemma good_mono:
  assumes Z: "Z \<in> space S"
  shows "AE \<omega> in M. \<forall>i. \<omega> \<notin> dend_in (dpow i (dfbodyT T)) (Z0 Z) (Dback T)"
  sorry

lemma count_incl:
  assumes Z: "Z \<in> space S" and u: "0 < u" and \<omega>: "\<omega> \<in> space M"
    and g1: "\<forall>i. dends (dpow i (dfbodyT T)) (Z0 Z) \<omega> \<longrightarrow> dend_state (dpow i (dfbodyT T)) (Z0 Z) \<omega> \<in> IcT T i"
    and g2: "\<forall>i. \<omega> \<notin> dend_in (dpow i (dfbodyT T)) (Z0 Z) (Dback T)"
    and A: "\<omega> \<in> dend_in (dpow (2 * n) (dfbodyT T)) (Z0 Z) {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T}"
  shows "real n - T / u < (\<Sum>j<n. indicator (dend_in (dpow (2 * j) (dfbodyT T)) (Z0 Z) (Dfast T u)) \<omega>)"
proof -
  let ?\<beta> = "dfbodyT T" and ?Z = "Z0 Z"
  let ?F = "\<lambda>j. dend_in (dpow (2 * j) ?\<beta>) ?Z (Dfast T u)"
  define C where "C i = get\<^bsub>clock\<^esub> (dend_state (dpow i ?\<beta>) ?Z \<omega>)" for i
  have Z': "?Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P ?\<beta> k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos ?\<beta>" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  have enN: "dends (dpow (2 * n) ?\<beta>) ?Z \<omega>" and CT: "C (2 * n) < T"
    using A by (simp_all add: dend_in_def C_def)
  have en: "dends (dpow i ?\<beta>) ?Z \<omega>" if "i \<le> 2 * n" for i by (rule dends_pow_le[OF that enN])
  have sp: "(dend_state (dpow i ?\<beta>) ?Z \<omega>, dend_outcome (dpow i ?\<beta>) ?Z \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
    if "i \<le> 2 * n" for i
  proof -
    obtain P where P: "dfresh_end P (dpow i ?\<beta>) ?Z" using dfresh_end_pow[OF fb mb Z'] by blast
    show ?thesis using dfresh_end_state_space[OF P \<omega> en[OF that]] dfe_sp[OF P \<omega> en[OF that]]
      by (simp add: space_pair_measure)
  qed
  have step: "tr_fin (dtr ?\<beta> (dend_state (dpow i ?\<beta>) ?Z \<omega>, dend_outcome (dpow i ?\<beta>) ?Z \<omega>) ()) =
      Some (dend_state (dpow (Suc i) ?\<beta>) ?Z \<omega>, dend_outcome (dpow (Suc i) ?\<beta>) ?Z \<omega>)" if "i < 2 * n" for i
    using dend_pow_Suc en[of "Suc i"] that by simp
  have mono: "C i \<le> C (Suc i)" if i: "i < 2 * n" for i
  proof (rule ccontr)
    assume "\<not> C i \<le> C (Suc i)"
    then have "(dend_state (dpow i ?\<beta>) ?Z \<omega>, dend_outcome (dpow i ?\<beta>) ?Z \<omega>) \<in> Dback T"
      using sp[of i] step[OF i] i by (auto simp: Dback_def C_def)
    then have "\<omega> \<in> dend_in (dpow i ?\<beta>) ?Z (Dback T)" using \<omega> en[of i] i by (simp add: dend_in_def)
    then show False using g2 by blast
  qed
  have C0: "C 0 = 0" by (simp add: C_def dend_state_def dtest.rep_eq)
  have Cle: "C i \<le> C (2 * n)" if "i \<le> 2 * n" for i
    using that
  proof (induction "2 * n - i" arbitrary: i)
    case 0 then show ?case by simp
  next
    case (Suc d)
    have i: "i < 2 * n" using Suc.hyps(2) by simp
    have "C (Suc i) \<le> C (2 * n)" using Suc.hyps(2) i by (intro Suc.hyps) simp_all
    then show ?case using mono[OF i] by simp
  qed
  define Sh where "Sh = {j. j < n \<and> C (Suc (2 * j)) - C (2 * j) < u}"
  have card: "real n - T / u < real (card Sh)"
    unfolding Sh_def by (rule card_short_steps[where C=C and n=n, OF mono _ u]) (use CT C0 in simp_all)
  have inF: "\<omega> \<in> ?F j" if j: "j \<in> Sh" for j
  proof -
    have jn: "j < n" and short: "C (Suc (2 * j)) - C (2 * j) < u" using j by (simp_all add: Sh_def)
    have i1: "2 * j \<le> 2 * n" "Suc (2 * j) \<le> 2 * n" using jn by simp_all
    have I0: "dend_state (dpow (2 * j) ?\<beta>) ?Z \<omega> \<in> IcT T (2 * j)" using g1 en[OF i1(1)] by blast
    have I1: "dend_state (dpow (Suc (2 * j)) ?\<beta>) ?Z \<omega> \<in> IcT T (Suc (2 * j))" using g1 en[OF i1(2)] by blast
    have c0: "C (2 * j) < T" and c1: "C (Suc (2 * j)) < T" using Cle[OF i1(1)] Cle[OF i1(2)] CT by simp_all
    have t0: "get\<^bsub>temp\<^esub> (dend_state (dpow (2 * j) ?\<beta>) ?Z \<omega>) \<le> 20" using I0 c0 by (simp add: IcT_def C_def)
    have t1: "get\<^bsub>temp\<^esub> (dend_state (dpow (Suc (2 * j)) ?\<beta>) ?Z \<omega>) = 25" using I1 c1 by (simp add: IcT_def C_def)
    have "(dend_state (dpow (2 * j) ?\<beta>) ?Z \<omega>, dend_outcome (dpow (2 * j) ?\<beta>) ?Z \<omega>) \<in> Dfast T u"
      unfolding Dfast_def using sp[OF i1(1)] t0 step[of "2 * j"] jn t1 short by (auto simp: C_def)
    then show ?thesis using \<omega> en[OF i1(1)] by (simp add: dend_in_def)
  qed
  have "real (card Sh) = (\<Sum>j\<in>Sh. indicator (?F j) \<omega> :: real)" using inF by simp
  also have "\<dots> \<le> (\<Sum>j<n. indicator (?F j) \<omega>)" by (rule sum_mono2) (auto simp: Sh_def)
  finally show ?thesis using card by simp
qed

lemma many_phases_bound:
  assumes Z: "Z \<in> space S" and \<beta>: "0 \<le> \<beta>" and u: "0 < u" and n: "T < real n * u"
  shows "emeasure M (dend_in (dpow (2 * n) (dfbodyT T)) (Z0 Z) {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T})
    \<le> ennreal (real n * exp (heat_rate \<beta> * u - 5 * \<beta>) / (real n - T / u))"
proof -
  let ?\<beta> = "dfbodyT T" and ?Z = "Z0 Z" and ?p = "exp (heat_rate \<beta> * u - 5 * \<beta>)"
  let ?G = "{z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T}"
  let ?A = "dend_in (dpow (2 * n) ?\<beta>) ?Z ?G"
  let ?F = "\<lambda>j. dend_in (dpow (2 * j) ?\<beta>) ?Z (Dfast T u)"
  define K where "K = real n - T / u"
  have K: "0 < K" using n u by (simp add: K_def field_simps)
  have Z': "?Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P ?\<beta> k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos ?\<beta>" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  have invS: "AE \<omega> in M. dends ?\<beta> k \<omega> \<longrightarrow> dend_state ?\<beta> k \<omega> \<in> space S" if kS: "k \<in> space S" for k
  proof -
    obtain P where P: "dfresh_end P ?\<beta> k" using fb[OF kS] by blast
    show ?thesis using AE_space by eventually_elim (use dfresh_end_state_space[OF P] in blast)
  qed
  note hitF = dfresh_pow_hit[where I="\<lambda>_. space S" and q="\<lambda>_. ennreal ?p", OF fb mb Z' _ Z' invS Dfast_sets
      Dfast_section[OF _ \<beta> order_less_imp_le[OF u]]]
  have Fs: "\<And>j. ?F j \<in> sets M" using hitF(1) by simp
  have FP: "\<And>j. emeasure M (?F j) \<le> ennreal ?p" using hitF(2) by simp
  define C where "C = {\<omega>\<in>space M. K \<le> (\<Sum>j<n. indicator (?F j) \<omega> :: real)}"
  have Cs: "C \<in> sets M" unfolding C_def using Fs by measurable
  have AE_incl: "AE \<omega> in M. \<omega> \<in> ?A \<longrightarrow> \<omega> \<in> C"
    using good_inv[OF Z, where T=T] good_mono[OF Z, where T=T] AE_space
  proof eventually_elim
    case (elim \<omega>)
    show ?case
    proof
      assume A: "\<omega> \<in> ?A"
      have "real n - T / u < (\<Sum>j<n. indicator (?F j) \<omega>)"
        by (rule count_incl[OF Z u elim(3) elim(1) elim(2) A])
      then show "\<omega> \<in> C" using elim(3) by (simp add: C_def K_def)
    qed
  qed
  have As: "?A \<in> sets M"
  proof -
    obtain P where P: "dfresh_end P (dpow (2 * n) ?\<beta>) ?Z" using dfresh_end_pow[OF fb mb Z'] by blast
    show ?thesis unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P]) measurable
  qed
  have "emeasure M ?A \<le> emeasure M C" by (rule emeasure_mono_AE[OF AE_incl Cs])
  also have "\<dots> \<le> (\<Sum>j<n. emeasure M (?F j)) / ennreal K"
    unfolding C_def by (rule emeasure_count_ge[OF Fs K])
  also have "\<dots> \<le> (\<Sum>j<n. ennreal ?p) / ennreal K"
    by (intro divide_right_mono_ennreal sum_mono FP)
  also have "\<dots> = ennreal (real n * ?p / K)"
    using K by (simp add: ennreal_of_nat_eq_real_of_nat divide_ennreal ennreal_mult[symmetric])
  finally show ?thesis by (simp add: K_def)
qed

theorem dfsystemT_bound:
  assumes Z: "Z \<in> space S" and Zc: "get\<^bsub>temp\<^esub> Z \<le> c" and c: "25 < c"
    and \<beta>: "0 \<le> \<beta>" and u: "0 < u" and n: "T < real n * u"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (dfdia (dfsystemT T) ftemp) (Z, \<omega>) ()}
    \<le> of_nat n * ennreal (sOff 25 / sOff c) + ennreal (real n * exp (heat_rate \<beta> * u - 5 * \<beta>) / (real n - T / u))"
proof -
  let ?\<beta> = "dfbodyT T" and ?Z = "Z0 Z"
  let ?E = "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dfsystemT T) ftemp) (Z, \<omega>) ()}"
  let ?X = "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()}"
  let ?G = "{z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T}"
  let ?A = "dend_in (dpow (2 * n) ?\<beta>) ?Z ?G"
  have Z': "?Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P ?\<beta> k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos ?\<beta>" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  obtain P where P: "dfresh_end P (dpow (2 * n) ?\<beta>) ?Z" using dfresh_end_pow[OF fb mb Z'] by blast
  have Gs: "?G \<in> sets (S \<Otimes>\<^sub>M M)" by measurable
  have As: "?A \<in> sets M" unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P Gs])
  have Xs: "?X \<in> sets M"
  proof -
    have "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dpow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()} =
        space M - {\<omega>\<in>space M. app_sdl (dfdia (dpow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) () \<le> ereal c}" by auto
    moreover have "(\<lambda>\<omega>. app_sdl (dfdia (dpow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()) \<in> borel_measurable M"
    proof -
      have m: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (dfdia (dpow (2 * n) ?\<beta>) ftemp)"
        by (rule sdl_space.dfdia_sdl_measurable[OF sdl_space_unit
              dfresh_meas_pow[OF dfresh_meas_bodyT, unfolded dfresh_meas_def] ftemp_meas dshp_rcont_pow[OF dshp_rcont_bodyT]])
      show ?thesis using sdl_space.sdl_measurable_comp[OF sdl_space_unit m, of "\<lambda>\<omega>. (?Z, \<omega>)" M "\<lambda>_. ()"] Z' by simp
    qed
    ultimately show ?thesis by simp
  qed
  have incl: "?E \<subseteq> ?X \<union> ?A"
  proof
    fix \<omega> assume \<omega>: "\<omega> \<in> ?E"
    then have \<omega>M: "\<omega> \<in> space M" by simp
    have lt: "ereal c < app_sdl (dfdia (dstar ?\<beta>) ftemp) (?Z, \<omega>) ()"
      using \<omega> Zc c by (auto simp: dfsystemT_dia less_max_iff_disj)
    from dfdia_star_horizon[where G="\<lambda>k. get\<^bsub>clock\<^esub> k < T", OF dfbodyT_blocks lt, of "2 * n"]
    show "\<omega> \<in> ?X \<union> ?A"
    proof
      assume "ereal c < app_sdl (dfdia (dpow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()" then show ?thesis using \<omega>M by blast
    next
      assume h: "dends (dpow (2 * n) ?\<beta>) ?Z \<omega> \<and> get\<^bsub>clock\<^esub> (dend_state (dpow (2 * n) ?\<beta>) ?Z \<omega>) < T"
      have "(dend_state (dpow (2 * n) ?\<beta>) ?Z \<omega>, dend_outcome (dpow (2 * n) ?\<beta>) ?Z \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
        using dfresh_end_state_space[OF P \<omega>M] dfe_sp[OF P \<omega>M] h by (simp add: space_pair_measure)
      then show ?thesis using h \<omega>M by (simp add: dend_in_def)
    qed
  qed
  have "emeasure M ?E \<le> emeasure M (?X \<union> ?A)" by (rule emeasure_mono[OF incl]) (use Xs As in auto)
  also have "\<dots> \<le> emeasure M ?X + emeasure M ?A" by (rule emeasure_subadditive[OF Xs As])
  also have "\<dots> \<le> of_nat n * ennreal (sOff 25 / sOff c) + ennreal (real n * exp (heat_rate \<beta> * u - 5 * \<beta>) / (real n - T / u))"
    by (intro add_mono overshoot_bound[OF Z c] many_phases_bound[OF Z \<beta> u n])
  finally show ?thesis .
qed

corollary dfsystemT_bound_explicit:
  assumes Z: "Z \<in> space S" and Zc: "get\<^bsub>temp\<^esub> Z \<le> c" and c: "25 < c" and \<beta>: "0 < \<beta>"
  shows "\<P>(\<omega> in M. ereal c < app_sdl (dfdia (dfsystemT T) ftemp) (Z, \<omega>) ())
    \<le> real (nat \<lceil>2 * heat_rate \<beta> * T\<rceil> + 1) * (sOff 25 / sOff c) + 2 * exp (1 - 5 * \<beta>)"
proof -
  let ?l = "heat_rate \<beta>" and ?q = "sOff 25 / sOff c"
  let ?n = "nat \<lceil>2 * heat_rate \<beta> * T\<rceil> + 1"
  let ?E = "{\<omega>\<in>space M. ereal c < app_sdl (dfdia (dfsystemT T) ftemp) (Z, \<omega>) ()}"
  have l: "0 < ?l" using \<beta> inc_pos by (simp add: heat_rate_def add_pos_nonneg)
  have q: "0 \<le> ?q" by (simp add: scale_fn_nonneg)
  have n2: "2 * ?l * T < real ?n" by linarith
  have u: "0 < 1 / ?l" using l by simp
  have nT: "T < real ?n * (1 / ?l)"
  proof -
    have "?l * T < real ?n"
    proof (cases "0 \<le> T")
      case True then have "?l * T \<le> 2 * ?l * T" using l by simp
      then show ?thesis using n2 by linarith
    next
      case False then have "?l * T < 0" using l by (simp add: mult_pos_neg)
      then show ?thesis by (metis of_nat_0_le_iff order_less_le_trans)
    qed
    then show ?thesis using l by (simp add: field_simps)
  qed
  have k: "real ?n - T / (1 / ?l) = real ?n - ?l * T" by simp
  have pos: "0 < real ?n - ?l * T" using nT l by (simp add: field_simps)
  have ratio: "real ?n * exp (?l * (1 / ?l) - 5 * \<beta>) / (real ?n - ?l * T) \<le> 2 * exp (1 - 5 * \<beta>)"
  proof -
    have e2: "2 * ?l * T = 2 * (?l * T)" by simp
    have "real ?n \<le> 2 * (real ?n - ?l * T)"
    proof -
      obtain N x where N: "N = real ?n" and x: "x = ?l * T" by blast
      have "2 * x < N" using n2 unfolding e2 N x .
      then have "N \<le> 2 * (N - x)" by simp
      then show ?thesis unfolding N x .
    qed
    then have "real ?n / (real ?n - ?l * T) \<le> 2" using pos by (simp add: divide_le_eq)
    then have "real ?n / (real ?n - ?l * T) * exp (1 - 5 * \<beta>) \<le> 2 * exp (1 - 5 * \<beta>)"
      by (rule mult_right_mono) simp
    then show ?thesis using l by (simp add: field_simps)
  qed
  have "emeasure M ?E \<le> of_nat ?n * ennreal ?q + ennreal (real ?n * exp (?l * (1 / ?l) - 5 * \<beta>) / (real ?n - T / (1 / ?l)))"
    by (rule dfsystemT_bound[OF Z Zc c order_less_imp_le[OF \<beta>] u nT])
  also have "\<dots> \<le> ennreal (real ?n * ?q) + ennreal (2 * exp (1 - 5 * \<beta>))"
  proof (rule add_mono)
    show "of_nat ?n * ennreal ?q \<le> ennreal (real ?n * ?q)"
      using q by (simp only: ennreal_of_nat_eq_real_of_nat ennreal_mult[OF of_nat_0_le_iff q] order_refl)
    show "ennreal (real ?n * exp (?l * (1 / ?l) - 5 * \<beta>) / (real ?n - T / (1 / ?l))) \<le> ennreal (2 * exp (1 - 5 * \<beta>))"
      unfolding k by (rule ennreal_leI[OF ratio])
  qed
  also have "\<dots> = ennreal (real ?n * ?q + 2 * exp (1 - 5 * \<beta>))"
    using q by (intro ennreal_plus[symmetric]) (simp_all add: scale_fn_nonneg)
  finally have bnd: "emeasure M ?E \<le> ennreal (real ?n * ?q + 2 * exp (1 - 5 * \<beta>))" .
  then show ?thesis
  proof -
    have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
    have "0 \<le> real ?n * ?q + 2 * exp (1 - 5 * \<beta>)" using q by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
    then show ?thesis using bnd
      by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_le_iff)
  qed
qed

end
end
```

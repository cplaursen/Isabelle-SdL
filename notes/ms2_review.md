# Review of ms2_design.md (read-only; no prover run)

Sources checked: Ito_Integral master `bbba262`; Isabelle-SdL `ai-rewrite`, including the uncommitted
`SdL_SDE_Kernel_MD`, `SdL_SDE_Sem_MD` and `SdL_SDE_Measurable_MD`.

Verdict: the mathematics is sound. Neither U1 nor U2 makes a forbidden move. The split in §2.3 is
correct and the bound is not doubled. Several statements need small corrections, and two interface
choices in §4 should change. Details follow, and each item ends with a ready-to-paste fix.

## 1. U1 / U2

### U1 `indep_freeze_event_le`: type-correct and true. One proof step needs a fix.
- It matches `prob_space.indep_freeze` (Indep_Freeze.thy:14). The `ind` premise must be supplied as
  `natural.indep_set`. `natural` is `filtered_probability_space M past` (Ito_Brownian.thy:67), so
  `ito_natural_future_indep_initial` (Ito_Natural_Freeze.thy:76) is exactly a `prob_space.indep_set M`
  fact. The rule is called as `natural.indep_freeze_event_le`.
- **Proof flaw.** The sketch says "multiply by `c` (`nn_integral_cmult`)" after freezing. That lemma
  needs `f ∈ borel_measurable` (HOL/Analysis/Nonnegative_Lebesgue_Integration.thy:1097). Applied to the
  outer integral, it needs measurability of `(a,p) ↦ ∫⁺ f (a,p) ∂M`, which is the section integral the
  design says it avoids. **Fix:** put the constant inside the frozen function. Use
  `f (a,p) w = ennreal c * indicator {w. a ∧ K p w} w`. Then:
  - LHS: `nn_integral_cmult_indicator`. It needs `{w∈space M. w∈A ∧ K (π w) w} ∈ sets M`, which follows
    from K composed with `w ↦ (π w, w)`, using `measurable_from_subalg` twice.
  - Inner integral: `nn_integral_cmult_indicator`. The section is measurable by `measurable_Pair2` plus
    the subalgebra.
  - Then `nn_integral_mono` against `u' (a,p) = (if a then u p else 0)`, then `nn_integral_distr`.
  This uses no section-integral measurability, so no forbidden move. (That measurability would in
  fact be derivable here from `sigma_finite_measure.borel_measurable_nn_integral`, because sets G ⊆
  sets M, but it is not needed.)
- Final statement: unchanged from the design.

### U2: type-correct against `ito_lsde_param_flow_md` (Ito_Param_Flow_Vector.thy:826), `pflow_good`/`pflow_reg` (Ito_Param_Flow_Regular.thy:236–244), `ville_lsde_md` (Ito_Dynkin_Vector.thy:878) and `ito_lsde_props_md_process` (:666). Fix the following.
1. **`pflow_cross` must be a global definition.** The design defines it inside `context
   relative_brownian_motion`. That makes the constant `relative_brownian_motion.pflow_cross`, a
   locale-qualified name. Its body uses no locale constant. `pflow_good`/`pflow_reg` are global
   (Ito_Param_Flow_Regular.thy, before any `context`). Put `pflow_cross` before `context
   relative_brownian_motion begin` in the new theory.
2. **Write `1 / real (Suc n)`, not `1 / Suc n`.** §2.1 already uses `real (Suc n)`, and coercion
   inference should not be relied on in a `defines`.
3. **"Let `sde_kernel_md_natural_data` become a two-line corollary" points the wrong way.**
   `sde_kernel_md_natural_data` (SdL_SDE_Measurable_MD.thy:80) is joint in `p` and has five
   conclusions. It cannot follow from a fixed-`p` crossing lemma. Instead, move upstream a P-general
   `natural_kernel_md_data` with the same five conclusions. Its premises are `co` plus conjuncts 2–3
   of `natural_kernel_md`, and its proof is lines 93–133 verbatim. Then:
   - `pflow_cross_natural_measurable` becomes the corollary: the `test` block, lines 297–325, with
     `x ∈ G p` taken from the graph clause of `co`.
   - SdL's `sde_kernel_md_natural_data` becomes `natural_kernel_md_data[OF co sde_kernel_md(2,3)]`.
4. **Missing helper.** §2.3(iii) applies U2 with `f = g = sde_test_md …`, the zero extension off the
   closure. The C² premise `f2` is only available for `λu. φ (put Z u)`. There is no
   `ito_c2_on_md_cong` in Ito (definition at Ito_Multi_Formula_Local.thy:1368). Add upstream:
   ```isabelle
   lemma ito_c2_on_md_cong_open:
     "open S ⟹ (⋀x. x ∈ S ⟹ f x = g x) ⟹ ito_c2_on_md S f Df D2f ⟷ ito_c2_on_md S g Df D2f"
   ```
   It follows from `has_derivative_transform_within_open`, about 10 lines.
5. **Natural progressivity is used correctly.** (a) uses only conjuncts 2–3, the
   `natural_driver.ito_param_progressive` clause and the `ito_augment M past t` stopping clause. These
   are what `natural_augment_future_pair_ident` transfers to `ito_natural_future`. The ambient
   conjunct 1 is used only through the per-`x` clause, via `ito_lsde_param_flow_md_good_AE`, in (b).
6. **Forbidden moves: none.**
   - (b) fixes `x` outside AE. It uses `good_AE` for the single start `x`, then
     `ito_lsde_props_md_process` with `ξ = λ_. x`, then `ville_lsde_md(3,4)`, then `AE_E3` and
     `emeasure_mono`/`measure_Un_null_set`.
   - (c) freezes against `ito_natural_future`.
   - No step uses a common null set over starts or continuity in `x`.
   - The inclusion uses `pflow_reg = Y` on `[0,Z)` and `ζ = Z` (good_AE conjuncts 1 and 4). From
     `c - 1/Suc n > c'` it derives `c' < f (Y q)` with `0 ≤ q`, `ennreal q < Z`.
7. **Recommended simplification (optional, structural).** State U2 for the *hit* event: add the
   disjunct `c ≤ f x`. The per-start bound is then:
   - if `c ≤ f x`: `c·μ ≤ c ≤ f x`;
   - otherwise: Ville.

   One freeze then covers §2.3 without the A₀/A₁ split or the separate Markov step, and double
   counting becomes impossible by construction. The design's split is still correct (see §2).

Final U2 statements (corrected):
```isabelle
definition pflow_cross :: "('p ⇒ 'v::euclidean_space set) ⇒ ('p ⇒ 'v ⇒ real ⇒ 'a ⇒ 'v) ⇒
    ('p ⇒ 'v ⇒ 'a ⇒ ennreal) ⇒ 'p ⇒ ('v ⇒ real) ⇒ real ⇒ 'v ⇒ 'a ⇒ bool" where   (* GLOBAL *)
  "pflow_cross G Φ ζ p f c x w ⟷ x ∈ G p ∧ pflow_good G Φ ζ p x w ∧
     (∃q∈ℚ. 0 < q ∧ ennreal q < ζ p x w ∧ c < f (pflow_reg Φ p x q w))"

context relative_brownian_motion begin

abbreviation (input) natural_kernel_md where
  "natural_kernel_md P G b σ Φ ζ ≡ ito_lsde_param_flow_md P G b σ Φ ζ ∧
     natural_driver.ito_param_progressive (P ⊗⇩M borel) (λz. Φ (fst z) (snd z)) ∧
     (∀t≥0. {((p, x), w). p ∈ space P ∧ w ∈ space M ∧ ζ p x w ≤ ennreal t}
        ∈ sets ((P ⊗⇩M borel) ⊗⇩M ito_augment M past t))"

lemma natural_kernel_md_data:   (* = SdL sde_kernel_md_natural_data, K abstract *)
  assumes co: "ito_lsde_param_coeffs P G b σ"
    and prog: "natural_driver.ito_param_progressive (P ⊗⇩M borel) (λz. Φ (fst z) (snd z))"
    and st: "⋀t. 0 ≤ t ⟹ {((p, x), w). p ∈ space P ∧ w ∈ space M ∧ ζ p x w ≤ ennreal t}
               ∈ sets ((P ⊗⇩M borel) ⊗⇩M ito_augment M past t)"
  shows (* the five conclusions of SdL_SDE_Measurable_MD.thy:84–92 with fst K, snd K ↦ Φ, ζ *)

lemma pflow_cross_natural_measurable:
  assumes co: "ito_lsde_param_coeffs P G b σ" and K: "natural_kernel_md P G b σ Φ ζ"
    and p: "p ∈ space P" and f: "f ∈ borel_measurable borel"
  shows "Measurable.pred (borel ⊗⇩M ito_natural_future) (λ(x, w). pflow_cross G Φ ζ p f c x w)"

theorem ville_natural_kernel_md_random:
  assumes co: "ito_lsde_param_coeffs P G b σ" and K: "natural_kernel_md P G b σ Φ ζ"
    and p: "p ∈ space P"
    and f2: "ito_c2_on_md (G p) f Df D2f" and fm: "f ∈ borel_measurable borel"
    and nn: "⋀x. x ∈ G p ⟹ 0 ≤ f x"
    and gen: "⋀x. x ∈ G p ⟹ ito_generator_md (b p) (λ_::unit. σ p) Df D2f x ≤ 0"
    and c: "0 < c"
    and R: "R ∈ borel_measurable (ito_augment M F 0)" and A: "A ∈ sets (ito_augment M F 0)"
  defines "E ≡ {w∈space M. w ∈ A ∧ (c ≤ f (R w) ∨
                 (∀n::nat. pflow_cross G Φ ζ p f (c - 1 / real (Suc n)) (R w) w))}"
  shows "E ∈ sets M"
    and "ennreal c * emeasure M E ≤ (∫⁺w. indicator A w * ennreal (max 0 (f (R w))) ∂M)"
end
```
(If you keep the design's crossing-only `E`, delete the `c ≤ f (R w) ∨` disjunct. Everything else
is unchanged.)

## 2. §2.3: split (i)/(v), premise dropping, `SDE_md_ville_all`

- **The bound is `∫⁺ 1_A φ(start)`, not doubled.** E₀ = A₀ and E₁ ⊆ A₁, with A₀ ∩ A₁ = ∅. So
  `c·μ(E₀∪E₁) ≤ ∫⁺1_{A₀} g∘R + ∫⁺1_{A₁} max 0 (g∘R) = ∫⁺ 1_A g∘R` by `nn_integral_add`; both
  integrands are measurable because g is borel and R is F₀-measurable. On A, `R ω ∈ G ⊆ closure G`
  (AH), so `g (R ω) = φ (put Z (R ω)) ≥ 0`. The claim that applying the Markov and crossing bounds
  both on all of A gives `2∫φ` is right. Inclusion (iv) is correct: `SDE_md_dia_hit` at `k := Z,
  v := R ω`. The hit form in §1.7 removes (i), (ii) and (v) altogether.
- **Dropping `sde_coeffs_md`/`sde_open` is sound and is a strengthening.**
  - If either fails, `sde_ok_md` fails (SdL_SDE_Sem_MD.thy:11). Then `sde_good_md` is false,
    `sde_T_md = 0` and `sde_cross_md` is false, so E₁ = ∅.
  - The diamond at a bad start is `φ(start)`: `SDE_md_stop_zero` and `fdia_eq_Sup_val` (SdL_prob.thy:80)
    leave only t = 0, with `Some k`.
  - The Markov part needs only `g` borel. That comes from continuity on the closure, via
    `sde_c2_md_slice` (vwb `put_put`, no openness) and `borel_measurable_continuous_on_if`.
  - `gen` is consumed only through `L_md_SdL_fun_slice`, which needs `sde_open`. That is available in
    the good branch.
  - `vwb_lens x` is still needed for the measurability of `g`.
- **`SDE_md_ville_all` holds for every Z:**
  - If `H Z`: use `R = λ_. get Z` and `A = space M`. `space (ito_augment M F t) = space M` by
    Ito_Local_Lipschitz_SDE.thy:14, and `put Z (get Z) = Z`.
  - If `¬H Z`: `sde_ok_md` fails and the diamond is `φ Z`. The event is ∅ or all of `space M`; in the
    second case `c ≤ φ Z`.
  - The same case split also removes the `vwb_lens` premise of `_all` (optional).
- **Change the conclusion of `_all` to the superset form** (see §3/T10 below): `∃B∈sets M. {…} ⊆ B ∧
  c * measure M B ≤ φ Z`. The emeasure form is implied: `emeasure_mono` accepts a non-measurable
  subset. The converse fails, and `diff`/`ddiff` need the superset form when the diamond event is not
  known to be measurable.
- Minor: §2.3(iii) "rewrite with `sde_cross_md_pflow`" is right.
  - The `event` step at SdL_SDE_Measurable_MD.thy:326 is exactly the pflow_cross unfolding, with the
    `∃q` conjuncts reordered.
  - The `σ` rewrite `(λi u. σ (put Z u) i) = (λ_::unit u. σ (put Z u) ())` needs `unit_eq`; put it in
    one lemma (T5), as the design says.

## 3. §4 / T10: concrete generic premise shapes

The design's `ville_all` (an emeasure of the possibly non-measurable diamond event) and its
`diff_random_gen` (the "conclusion shape of `SDE_md_ville_random`", with an `AH` premise and an
integral bound) should both change.

- **`ville_all` must be the superset form.** The scalar `diff`/`ddiff` proofs use
  `finite_measure_mono[OF _ B]` with a measurable superset B (SdL_SDE_sem.thy:1626, SdL_Dense_SDE.thy:167).
  With only `emeasure {…} ≤ φ Z`, a non-measurable event gives no information.
- **`diff_random_gen` must not mention H.** The scalar `diff_random`/`ddiff_random` do the `AH` split
  inside the rule. That split uses `sde_open` for the measurability of `AH`
  (SdL_SDE_sem.thy:1974, SdL_Dense_SDE.thy:256) and `SDE_not_ok_fdia` off `AH`. With an AH-shaped
  premise, the generic rule would need slice openness and a stop-outside-H property of β. An
  integral-shaped H-free premise is false or unprovable for the scalar SDE: off the closure,
  `φ ∘ put Z` need not be measurable. The rule needs only `c·μ(E) ≤ B·μ(A)` for `B < c`, which is
  H-free.

Generic definitions (`SdL_SDE_sem`, `context sdl_brownian`, after `fdia_ends_in`, line 1306):
```isabelle
definition ville_at :: "('a, 's) shp ⇒ ('s ⇒ real) ⇒ 's ⇒ bool" where
  "ville_at β φ Z ⟷ (∀c>0. ∃B∈sets M.
     {ω∈space M. ereal c ≤ (⟨β⟩ (SdL_fun φ)) Z ω} ⊆ B ∧ c * measure M B ≤ φ Z)"

abbreviation ville_all :: "('a, 's) shp ⇒ ('s ⇒ real) ⇒ bool" where
  "ville_all β φ ≡ ∀Z. ville_at β φ Z"

definition ville_random :: "('a, 's) shp ⇒ ('v::topological_space ⟹ 's) ⇒ ('s ⇒ real) ⇒ 's ⇒ bool" where
  "ville_random β x φ Z ⟷ (∀c B A R. 0 < c ⟶ 0 ≤ B ⟶ B < c ⟶
     R ∈ borel_measurable (ito_augment M F 0) ⟶ A ∈ sets (ito_augment M F 0) ⟶
     (∀ω∈A. φ (put⇘x⇙ Z (R ω)) ≤ B) ⟶
     (∃E∈sets M. {ω∈space M. ω ∈ A ∧ ereal c ≤ (⟨β⟩ (SdL_fun φ)) (put⇘x⇙ Z (R ω)) ω} ⊆ E ∧
        c * measure M E ≤ B * measure M A))"
```

Generic rules:
```isabelle
theorem diff_gen:                                   (* SdL_SDE_sem *)
  assumes va: "ville_at β φ Z'"
    and "0 < k" "⋀ω. (⟨α⟩ (SdL_fun φ)) Z ω ≤ ereal (k * p)" "0 ≤ SdL_fun φ"
    and "SHP_det_end α Z Z'"
  shows "𝒫(ω in M. ereal k ≤ (⟨α ; β⟩ (SdL_fun φ)) Z ω) ≤ p"

theorem diff_random_gen:                            (* SdL_SDE_sem *)
  assumes vr: "ville_random β x φ Z'"
    and "0 < k" "⋀ω. (⟨α⟩ (SdL_fun φ)) Z ω ≤ ereal (k * p)" "0 ≤ SdL_fun φ"
    and R: "R ∈ borel_measurable (ito_augment M F 0)" and A: "A ∈ sets (ito_augment M F 0)"
    and ends: "⋀ω Z''. SHP_ends_in α Z ω Z'' ⟷ ω ∈ A ∧ Z'' = put⇘x⇙ Z' (R ω)"
  shows "𝒫(ω in M. ereal k ≤ (⟨α ; β⟩ (SdL_fun φ)) Z ω) ≤ p"
  (* p ≥ 1 trivial; else apply vr with c = k, B = k*p (p0, kp<k), A, R; k·μE ≤ kp·μA ≤ kp *)

theorem ddiff_gen:                                  (* SdL_Dense_SDE *)
  assumes st: "SHP_starts β" and va: "ville_at β φ Z'"
    and "0 < k" "⋀ω. app_sdl (dfdia α (SdL_fun φ)) Z ω ≤ ereal (k * p)" "0 ≤ SdL_fun φ"
    and "⋀ω Z''. tr_fin (dtr α Z ω) = Some Z'' ⟹ Z'' = Z'"
  shows "𝒫(ω in M. ereal k ≤ app_sdl (dfdia (α ;⇩D dflow β) (SdL_fun φ)) Z ω) ≤ p"

theorem ddiff_random_gen:                           (* SdL_Dense_SDE *)
  assumes st: "SHP_starts β" and vr: "ville_random β x φ Z'"
    and "0 < k" "⋀ω. app_sdl (dfdia α (SdL_fun φ)) Z ω ≤ ereal (k * p)" "0 ≤ SdL_fun φ"
    and R: "R ∈ borel_measurable (ito_augment M F 0)" and A: "A ∈ sets (ito_augment M F 0)"
    and ends: "⋀ω Z''. tr_fin (dtr α Z ω) = Some Z'' ⟷ ω ∈ A ∧ Z'' = put⇘x⇙ Z' (R ω)"
  shows "𝒫(ω in M. ereal k ≤ app_sdl (dfdia (α ;⇩D dflow β) (SdL_fun φ)) Z ω) ≤ p"

(* SdL_Dense_box: dbox_diff_gen, dbox_diff_safe_gen = current text with dSDE x b σ H ↦ dflow β and
   premises 1–4,8 ↦ st va; proofs call ddiff_gen. *)

(* SdL_Dense_Fresh_SDE, context sdl_fresh *)
theorem dfresh_diff_split_gen:
  assumes st: "SHP_starts β" and bm: "shp_measurable β"
    and rc: "shp_rcont β (SdL_fun φ)"
    and dbs: "⋀k ω s. 0 ≤ s ⟹ ereal s < SHP_time β k ω ⟹ SHP_process β k s ω ≠ None"
    and va: "ville_all β φ"
    and φm: "φ ∈ borel_measurable S" and nn: "⋀s. 0 ≤ φ s"
    and c: "0 < c" and fe: "dfresh_end P α Z"
  shows (* text of dfresh_diff_split with dSDE_fresh x b σ H ↦ dclocked θ β *)
(* likewise dfresh_diff_split_q_gen, dfresh_diff_prob_gen, dfresh_diff_gen, dfresh_box_diff_safe_prob_gen,
   dfresh_box_diff_safe_gen, dfresh_box_diff_gen, dfresh_diff_events_gen: premise block
   (x c2 sm φm nn gen) ↦ (st bm rc dbs va φm nn), same order for the rest. *)
```
Proof of `dfresh_diff_split_gen`, moving only names: `G z = (⟨β⟩ f) (fst z) (snd z)`.
- `Gm`: from `dfdia_sdl_measurable[OF dshp_measurable_dflow[OF st bm] fm dshp_rcont_dflow[OF rc dbs]]`,
  rewritten by `dfdia_dflow[OF st fnn]`.
- `dG`: from `dfdia_dclocked[OF st outcome_indep_SdL_fun fnn]` (SHP_Dense_Fresh.thy:1860).
- `V`: from `va`, by superset, then `emeasure_mono`, then `emeasure_eq_measure`.

Scalar and md instance lemmas, the only places the program appears. Each proves its claim by case
split on `sde_ok` / `sde_ok_md`, using `SDE_not_ok_fdia` (SdL_SDE_sem.thy:607) and `SDE_md_stop_zero`.
```isabelle
lemma SDE_ville_at:  "sde_c2 x H φ ⟹ (⋀s. 0 ≤ φ s) ⟹ (⋀s ω. H s ⟹ app_sdl (L x b σ (SdL_fun φ)) s ω ≤ 0)
                     ⟹ ville_at (SDE x b σ H) φ Z"              (* ok: SDE_ville_aux *)
lemma SDE_ville_random: same premises ⟹ "ville_random (SDE x b σ H) x φ Z'"
  (* ok-data: AH split moved from diff_random (lines ~1960–2010): AH ∈ F₀ by sde_open; off AH diamond = φ ≤ B < c;
     on AH SDE_ville_random_aux with bnd B, ∫ 1_AH φ ≤ B μ(AH) ≤ B μ(A) (integral_mono or not_integrable = 0).
     not (vwb ∧ coeffs ∧ open): nothing is ok, event empty. *)
lemma SDE_md_ville_at:     "sde_c2_md x H φ ⟹ (⋀s. 0 ≤ φ s) ⟹ (⋀s ω. H s ⟹ app_sdl (L_md x b σ (SdL_fun φ)) s ω ≤ 0)
                            ⟹ ville_at (SDE_md x b σ H) φ Z"
lemma SDE_md_ville_random: same ⟹ "ville_random (SDE_md x b σ H) x φ Z'"
  (* AH split + SDE_md_ville_random on AH; not open ⇒ never good *)
```
The rules then keep byte-identical statements. Examples:
```isabelle
theorem ddiff: (unchanged text)
proof -
  have nn: "⋀s. 0 ≤ φ s" using assms(7) by (auto simp: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding dSDE_def
    by (rule ddiff_gen[OF SDE_starts[OF assms(1)] SDE_ville_at[OF assms(4) nn SdL_imp_L_le_0[OF assms(8)]] assms(5-7,9)])
qed
```
```isabelle
dfresh_diff_split: unfolding dSDE_fresh_def
  by (rule dfresh_diff_split_gen[OF SDE_starts[OF x] SDE_measurable[OF sm] SDE_rcont[…c2…]
       SDE_defined_before_stop SDE_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]] φm nn c fe])
```
Other instances:
- `diff`, `diff_random`, `ddiff_random`: the same pattern. The `coeffs`/`open` premises are now unused
  by the scalar Ville lemmas, but they stay in the statements.
- `dfresh_diff_split`, `dbox_*` and `dfresh_box_*`: their scalar proofs can stay as they are, because
  they call the scalar core.

`dfsystem_upto_bound` (SdL_Dense_Fresh_loop.thy:1318):
- Its statement mentions no SDE, and its only rule use is `dfresh_diff[OF _ Off_scale_c2 Off_meas φm nn
  Off_scale_gen sc fe pre]` (line 1160). The premise order is unchanged, so it is untouched under
  T10/T11.
- It also uses scalar internals: `sde_ok`, `SHP_process_SDE`, `SDE_ref_end_frontier` (line 722),
  `SDE_ae_ref`, `SDE_measurable`, `dshp_rcont_dSDE_fresh`. These matter only for T12.

**T12 caveat.** The design says "rule statements unchanged" with `SDE1`. That is false in the text:
`ddiff` would read `dSDE1 x b σ H`. PLAN.md line 363 also expects examples to change `SDE ↦ SDE1`.
Byte-identity under the switch needs a different construction:
- keep the scalar names `SDE`/`dSDE`/`SDE_fresh`/`dSDE_fresh`;
- *redefine* them (with `x :: real ⟹ 's`) as `SDE_md x b (λk _. σ k) H` and so on;
- rename the old constants to `*_sc`;
- md rules use `SDE_md`.

The scalar `ville_*` instance lemmas then go through `sde_c2_md_real`, `L_md_real` (only on H, needing
`sde_open`; a case split on `sde_open` covers the dfresh rules, which lack it) and `sde_meas_md_real`.
Otherwise, take the non-breaking plan (T10/T11 only).

## 4. §3 `fresh_end_clocked_run`: the current scalar proof does use real-only facts

`fresh_end_SDE_ref` (SHP_Fresh.thy:1739–1990) depends on these real-only facts:
- `LL` uses `¦Z (max 0 (min q t)) ω - Z t ω¦` (lines 1784, 1842), and `LL_eq` closes with
  `dist_real_def` (line 1822). Replace the absolute value by `dist (Z (max 0 (min q t)) ω) (Z t ω)`.
  `left_limit_rat_iff` is already metric (Ito_Param_Flow_Regular.thy:439).
- `sde_reach` is real-typed (SdL_SDE_sem.thy:143; used at 1772, 1775, 1791, 1856, 1913, 1937). Use
  `sde_reach_md` (same body) and add the bridge `sde_reach = sde_reach_md` (`ext`/unfold) for the
  scalar instance.
- `sde_sol_props` is real (SdL_SDE_sem.thy:55; used at 1748–1752). Replace it by the explicit
  premises below.
- The helpers `sde_exit_measurable` (:684), `sde_path_measurable` (:710), `sde_reach_measurable` (:754,
  which uses `¦·¦` at 786–817 and `dist_real_def` at 817) and `SDE_ref_process_measurable` (:877) are
  scalar-typed. Their proofs use only stopping, progressivity, positivity and continuity.
  Re-prove them inside the generic lemma for `'v` with `dist`:
  - τ: `borel_measurableI_le` plus the filtration subalgebras;
  - path: `measurable_piecewise_restrict2`.

`A.progressive_ito_stop_adapted` needs `{second_countable_topology, banach}` (Ito_Localization.thy:166),
which `euclidean_space` satisfies. Everything else (`ito_pre_sigma`, `SM.shift_strong_markov`,
`ito_stop`, θ facts) is type-agnostic. The "frozen at left limit" clause is not used.

Recommended statement (state map `u` in place of the lens; no vwb needed):
```isabelle
lemma fresh_end_clocked_run:                        (* SHP_Fresh, context sdl_fresh *)
  fixes Y :: "real ⇒ 'a ⇒ 'v::euclidean_space" and τ :: "'a ⇒ ennreal" and u :: "'v ⇒ 's"
  assumes st: "ito_stopping_time M (ito_augment M F) τ"
    and pr: "progressive_process M (ito_augment M F) 0 Y"
    and pos: "⋀ω. 0 < τ ω"
    and cont: "⋀ω. continuous_on {t. 0 ≤ t ∧ ennreal t < τ ω} (λt. Y t ω)"
    and um: "u ∈ borel →⇩M S"
    and time: "⋀ω. SHP_time β k ω = enn2ereal (τ ω)"
    and proc: "⋀ω t. SHP_process β k t ω = (if sde_reach_md Y τ t ω then Some (u (Y t ω)) else None)"
  shows "fresh_end (ito_pre_sigma M (ito_augment M F) τ) (clocked θ β) k"
```
Instances:
- Scalar: `fresh_end_SDE_ref` with `Y = sde_path …`, `τ = sde_exit …`, `u = put⇘x⇙ k`; `time`/`proc`
  come from `SHP_time_SDE_ref`/`SHP_process_SDE_ref` under `ok` plus the `sde_reach` bridge.
- md: from `SDE_ref_md` (one reference per start) or any β satisfying time/proc at k. Then
  `fresh_end_clocked_null` (SHP_Fresh.thy:1613) with `SDE_md_ae_ref` (whose conclusion has exactly
  this time/proc shape) and the §2.4 per-k measurability.

## 5. Smaller points
- §2.0 `sde_slice_kernel_md_unit`: correct. The param branch restricts `sde_kernel_md(1–3)` at
  `put k 0`; `put (put k 0) v = put k v` needs vwb. U2 uses the ambient conjuncts only through the
  per-x clause.
- §2.2 `SDE_md_dia_hit`: correct, case by case.
  - Bad path: the diamond is `φ u`.
  - `None` value: `c' < 0`, so pick any rational in `(0,T)`; `T > 0` because the path is good.
  - Interior: right-continuity at `t`, including `t = 0`, from `sde_Y_md_continuous`, the open slice
    and `sde_Y_md_domain`.
  - Endpoint: `sde_reach_md_iff`, then `sde_endpoint_md_cross_approx` with `continuous_on_cong`.
  It needs `nn` only in the `None` case.
- §2.4 / §3 / §4.2: fine as stated.

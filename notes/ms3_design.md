# T12 (switch) and MS.3 (2-D example) design

Design written 2026-12-07 against `b9b8638` on `ai-rewrite`, updated for HEAD `c3477bd`
("Remove the paper snippet markers"). That commit deletes only `text_raw` snippet lines,
so theorem statements are the same as at `b9b8638`, but line numbers in SHP, SdL, SdL_SDE,
SdL_SDE_sem, SdL_Platzer_Equiv and SdL_example have shifted slightly. **There are no
paper-snippet constraints any more.** The line numbers below refer to `b9b8638`; locate
things by lemma name.
The user has approved T12 ("You can switch them"), so this note replaces the non-breaking plan of
`notes/ms2_design.md` §4.1. Part A covers T12, the switch to the Euclidean program. Part B
covers MS.3, the original 2-D example, stated on the switched names. Part C lists the
SOUNDNESS entries, Part D the risks.

Checked in the scratchpad on server `sdl_t457` (Isabelle2025-2, `SdL_Base`). These
checks never touched the project files.
- `MS3_Stmts.thy` imports `SdL_Dense_Fresh_example` and `SdL_SDE_Rules_MD`. It has all MS.3
  statements under the current pre-switch names (`SDE_md`, `dSDE_md`, `dSDE_fresh_md`, suffix
  `_md`). Everything is proved except the two `*_fails` copies. IC2 reports `ok` and 2 sorries.
- `T12_Scratch.thy` imports `SdL_SDE_Ville_MD`. It checks the polymorphic `sdl_sde` locale and
  its `sublocale` from `sdl_brownian`, the abbreviation `SDE1`, and the bridges
  `sde_ok_md_real`, `L_md_real_le` (as `L_md_real_imp`), `SDE1_ville_at`, `SDE1_ville_random`
  and `SDE1_mon`. It also proves `diff`/`diff_random` restated on `SDE1`, as `diff1` and
  `diff_random1`. IC2 reports `ok` with 0 sorries.
- `T12_Example.thy` proves `SdL_example.example` with `SDE ↦ SDE1` and the new `diff`. The
  inline generator subgoal is a sorry in the scratch; it is unchanged in the project. IC2
  reports `ok`.

The proofs below come from these files. Names marked NEW are proposals.

---------------------------------------------------------------------------------------------

## Part A. T12: the switch

### A.0 Policy (what "regression" means)

1. **Constants.**
   - `SdL_SDE_sem`: the scalar program `SDE ↦ SDE_sc`. It stays as history, with #28
     semantics, `sde_run_flow` and so on.
   - `SdL_SDE_Sem_MD`: `SDE_md ↦ SDE`.
   - `dSDE` (SHP_Dense), `SDE_fresh` (SHP_Fresh) and `dSDE_fresh` (SHP_Dense_Fresh) are
     retyped to `'v::euclidean_space` with columns `'s ⇒ unit ⇒ 'v`. Their bodies are
     unchanged: `dflow (SDE …)`, `clocked θ (SDE …)` and `dclocked θ (SDE …)`.
   - The wrappers `dSDE_md`, `SDE_fresh_md` and `dSDE_fresh_md` in `SdL_SDE_Rules_MD` are
     deleted.
   - NEW abbreviations, each next to its constant:
     ```isabelle
     abbreviation SDE1 :: "(real ⟹ 's) ⇒ ('s ⇒ real) ⇒ ('s ⇒ real) ⇒ ('s ⇒ bool) ⇒ ('a, 's) shp"
       where "SDE1 x b σ H ≡ SDE x b (λk _. σ k) H"                (* SdL_SDE_Sem_MD *)
     abbreviation "dSDE1 x b σ H ≡ dSDE x b (λk _. σ k) H"          (* SHP_Dense, 'a dshp *)
     abbreviation "SDE_fresh1 x b σ H ≡ SDE_fresh x b (λk _. σ k) H" (* SHP_Fresh *)
     abbreviation "dSDE_fresh1 x b σ H ≡ dSDE_fresh x b (λk _. σ k) H" (* SHP_Dense_Fresh *)
     ```
     Give the last three full type signatures, as for `SDE1`, with `σ :: 's ⇒ real`. Without
     them, `x` becomes `'v` and the abbreviation is useless. `SDE1` typechecks and works in
     scratch: `T12_Example.example1` applies `diff1` to `SDE1 x (- $x / 2)⇩e ($x)⇩e H`, and
     the higher-order instance of `σ` unifies.
2. **Lemma names and statements.** Every lemma at HEAD keeps its name. Its new statement is the
   HEAD statement after this textual substitution, and nothing else:
   - in `SdL_SDE_sem` only: `SDE ↦ SDE_sc`;
   - everywhere else: `SDE ↦ SDE1`, `dSDE ↦ dSDE1`, `SDE_fresh ↦ SDE_fresh1`,
     `dSDE_fresh ↦ dSDE_fresh1`, and then `SDE_md ↦ SDE`, `dSDE_md ↦ dSDE`,
     `SDE_fresh_md ↦ SDE_fresh`, `dSDE_fresh_md ↦ dSDE_fresh`. Apply the md renames second,
     so that `SDE_md` does not become `SDE1_md`.

   Exceptions, all listed in SOUNDNESS #39:
   - (a) `SdL_SDE_sem.diff ↦ diff_sc` and `diff_random ↦ diff_random_sc`, which frees the
     names for the `SDE1` rules.
   - (b) The locale `sdl_sde` (A.2).
   - (c) The wrapper-specific `dSDE_fresh_md_eq` becomes a duplicate of `dSDE_fresh_eq` in
     the general type, so delete it. The other wrapper lemmas keep their `_md` names under
     the general constants.
   - (d) Lemmas that move between theories keep their names: `fresh_end_SDE` and
     `SDE_md_rcont_c2` (A.3).

   Unchanged names keep their semantic content. Statement text is compared after the
   substitution, mechanically, with the script in A.6.
3. **Scalar rules** (`diff`, `diff_random`, `ddiff`, `ddiff_random`, `dbox_diff`,
   `dbox_diff_safe`, `dfresh_diff*`, `dfresh_box_diff*`) keep their scalar premises: `vwb_lens`,
   `sde_coeffs`, `sde_open`, `sde_c2`, `sde_meas` and scalar `L`. They are re-proved as
   instances of the same `_gen` theorems as now. Only the program facts change:
   `SDE_starts ↦ SDE_md_starts`, `SDE_ville_at ↦ SDE1_ville_at`,
   `SDE_ville_random ↦ SDE1_ville_random`, `SDE_measurable[OF sm] ↦
   SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF sm]]`,
   `SDE_rcont_c2[OF c2] ↦ SDE_md_rcont_c2[OF sde_c2_md_real[THEN iffD2, OF c2]]` and
   `SDE_defined_before_stop ↦ SDE_md_defined_before_stop`. Some scalar premises are now
   unused (e.g. `sde_coeffs` in `diff`). That is fine: the statement is kept and the rule is
   simply stronger than needed.
4. **md rules** (`diff_md` … `dfresh_box_diff_md`) keep their names. They state the general
   program with `sde_c2_md`, `L_md` and `sde_meas_md`.
5. The md lemma names `SDE_md_*`, `sde_*_md` and `SHP_process_SDE_md` stay as they are,
   although they now talk about `SDE`. Renaming 100+ lemmas adds risk and gains nothing. Say
   so in a `text` block at the head of `SdL_SDE_Sem_MD`.

### A.1 Bridges: what exists and what is missing

Already exist: `sde_coeffs_md_real`, `sde_c2_md_real`, `L_md_real`, `L_md_SdL_fun_slice`
(SdL_SDE_MD), `sde_meas_md_real` (Kernel_MD), `SDE_md_end_frontier` and `fresh_end_SDE_md`
(Fresh_MD), `SDE_md_not_ok_fdia`, `SDE_md_defined_before_stop`, `SDE_md_ville_at`,
`SDE_md_ville_random` and `SDE_md_ville_random_aux` (Ville_MD), `SDE_md_mon`,
`SDE_md_process_closure`, `SDE_md_stop_zero` and `SDE_md_rcont` (Sem_MD).

Missing. All go in NEW theory `SdL_SDE_Scalar.thy` (imports `SdL_SDE_Ville_MD`). All except
those marked "untested" were proved in `T12_Scratch.thy`, with `SDE_md` in place of `SDE`.

```isabelle
context sdl_brownian begin

lemma sde_ok_md_real: "sde_ok_md x b (λk (_::unit). σ k) H k ⟷ sde_ok x b σ H k"
  by (simp add: sde_ok_md_def sde_ok_def sde_coeffs_md_real)

lemma L_md_real_le:   (* pointwise form; the generator bridge *)
  assumes x: "vwb_lens x" and Hop: "sde_open x H" and c2: "sde_c2 x H φ" and Hs: "H s"
    and gen: "app_sdl (L x b σ (SdL_fun φ)) s (ω::'o) ≤ 0"
  shows "app_sdl (L_md x b (λk (_::unit). σ k) (SdL_fun φ)) s ω ≤ 0"
  by (subst L_md_real[OF x Hop c2 Hs]) (rule gen)
```
Pitfall, found in scratch: annotate `ω::'o`. Otherwise the two `L` occurrences get
independent outcome types and `rule gen` fails with a "terminal proof method" error.

```isabelle
lemma SDE1_ville_at:   (* no vwb/sde_open premise: same premises as scalar SDE_ville_at *)
  assumes c2: "sde_c2 x H φ" and nn: "⋀s. 0 ≤ φ s"
    and gen: "⋀s ω. H s ⟹ app_sdl (L x b σ (SdL_fun φ)) s ω ≤ 0"
  shows "ville_at (SDE1 x b σ H) φ Z"
proof (cases "sde_ok_md x b (λk (_::unit). σ k) H Z")
  case True
  then have x: "vwb_lens x" and op: "sde_open x H" by (simp_all add: sde_ok_md_def)
  show ?thesis
    by (rule SDE_md_ville_at[OF sde_c2_md_real[THEN iffD2, OF c2] nn L_md_real_le[OF x op c2 _ gen]])
next
  case False   (* program stops at once: SDE_md_not_ok_fdia; take B = space M or {} *)
  show ?thesis unfolding ville_at_def
  proof (intro allI impI)
    fix c :: real assume c: "0 < c"
    have eq: "⋀ω. (⟨SDE1 x b σ H⟩ (SdL_fun φ)) Z ω = ereal (φ Z)"
      using SDE_md_not_ok_fdia[OF False] by (simp add: SdL_fun.rep_eq)
    show "∃B∈sets M. {ω∈space M. ereal c ≤ (⟨SDE1 x b σ H⟩ (SdL_fun φ)) Z ω} ⊆ B ∧ c * measure M B ≤ φ Z"
    proof (cases "c ≤ φ Z")
      case True
      have "c * measure M (space M) ≤ φ Z" using True prob_space.prob_space[OF sdl_prob_space] by simp
      then show ?thesis by (intro bexI[of _ "space M"]) auto
    next
      case False then show ?thesis using eq nn by (intro bexI[of _ "{}"]) auto
    qed
  qed
qed

lemma SDE1_ville_random:
  assumes x: "vwb_lens x" and op: "sde_open x H" and c2: "sde_c2 x H φ" and nn: "⋀s. 0 ≤ φ s"
    and gen: "⋀s ω. H s ⟹ app_sdl (L x b σ (SdL_fun φ)) s ω ≤ 0"
  shows "ville_random (SDE1 x b σ H) x φ Z"
  by (rule SDE_md_ville_random[OF sde_c2_md_real[THEN iffD2, OF c2] nn L_md_real_le[OF x op c2 _ gen]])

lemma SDE1_mon:
  assumes "vwb_lens x" "H k" "0 ≤ l"
    and "⋀v. v ∈ closure {u. H (put⇘x⇙ k u)} ⟹ app_sdl f (put⇘x⇙ k v) ω ≤ l"
  shows "(⟨SDE1 x b σ H⟩ f) k ω ≤ l"
  using assms by (rule SDE_md_mon)

lemma SDE1_not_ok_fdia:   (* untested; one line *)
  "¬ sde_ok x b σ H k ⟹ (⟨SDE1 x b σ H⟩ f) k ω = app_sdl f k ω"
  by (rule SDE_md_not_ok_fdia) (simp add: sde_ok_md_real)
```
Also move `SDE_md_rcont_c2` from `SdL_SDE_Rules_MD` (lines 20–31) into `SdL_SDE_Scalar`
unchanged, because `SdL_Dense_Fresh_SDE` needs it.

Scalar `diff`/`diff_random` on `SDE1` are proved in scratch as `diff1` and `diff_random1`.
The proof text is the HEAD proof with one lemma name changed:
```isabelle
theorem diff:   (* statement = HEAD diff with SDE ↦ SDE1 *)
  … by (rule diff_gen[OF SDE1_ville_at[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7,9)])
theorem diff_random:
  … by (rule diff_random_gen[OF SDE1_ville_random[OF assms(1,3,4) nn' SdL_imp_L_le_0[OF assms(8)]]
          assms(5,6,7) R A ends])
```

The scalar `dSDE_ville_aux`, `dSDE_ville` and `dSDE_ville_random_aux` (SdL_Dense_SDE) have a
generator premise only on the slice of `Z`. Derive them from `SDE_md_ville_random_aux`:
- for the deterministic ones, take `A = space M`, `R = λ_. get⇘x⇙ Z` and `B = φ Z`;
  `put⇘x⇙ Z (get⇘x⇙ Z) = Z` by vwb. This copies the proof of `SDE_md_ville_all`, lines
  532–560 of Ville_MD;
- bridge the generator at the states `put⇘x⇙ Z v` by `L_md_real_le` (`ok` gives `vwb` and
  `sde_open`);
- `dSDE_ville` (an exact `𝒫`) follows from the superset form. If the event is measurable,
  use `finite_measure_mono`; otherwise its measure is 0.

No new lemma is needed in Ito_Integral.

### A.2 Locale `sdl_sde` (SdL_SDE.thy)

New text. This was checked in scratch as `sdl_sde_v`, with the sublocale proof below.
```isabelle
locale sdl_sde = sdl_brownian W F S
  for W :: "(real, 'a, real) stochastic_process" and F :: "real ⇒ 'a measure"
    and S :: "'s measure" +
  fixes SDE :: "('v::euclidean_space ⟹ 's) ⇒ ('s ⇒ 'v) ⇒ ('s ⇒ unit ⇒ 'v) ⇒ ('s ⇒ bool) ⇒ ('a, 's) shp"
  assumes SDE_starts: "SHP_starts (SDE x b σ H)"
    and mon': "⟦vwb_lens x; sde_open x H;
               ⋀v. v ∈ closure {v. H (put⇘x⇙ k v)} ⟹ app_sdl f (put⇘x⇙ k v) ω ≤ l;
               H k; 0 ≤ l⟧ ⟹ (⟨SDE x b σ H⟩ f) k ω ≤ l"
```
Keep the `\<comment>` annotations on the four arguments. In `SdL_SDE_Scalar`, the sublocale
moves from `SdL_SDE_sem` line 674 (delete it there):
```isabelle
sublocale sdl_brownian ⊆ sde: sdl_sde W F S SDE
proof
  show "SHP_starts (SDE x b σ H)" for x :: "'v::euclidean_space ⟹ 's" and b σ H
    by (rule SDE_md_starts)
  show "(⟨SDE x b σ H⟩ f) k ω ≤ l"
    if "vwb_lens x" "sde_open x H"
       "⋀v. v ∈ closure {v. H (put⇘x⇙ k v)} ⟹ app_sdl f (put⇘x⇙ k v) ω ≤ l" "H k" "0 ≤ l"
    for x :: "'v::euclidean_space ⟹ 's" and H k f ω l and b σ
    using that by (intro SDE_md_mon) auto
qed
```
The extra type variable `'v` in a sublocale expression was accepted (scratch `ok`). Nothing
uses the `sde.` facts at HEAD (grep).

### A.3 Import changes

Only the second edge changes the import chain: `SHP_Fresh` must see the vector program.

| theory | HEAD imports | after T12 |
|---|---|---|
| NEW `SdL_SDE_Scalar` | — | `SdL_SDE_Ville_MD` |
| `SHP_Fresh` | `SdL_SDE_sem Ito_Integral.Shift_Strong_Markov` | `SdL_SDE_Scalar Ito_Integral.Shift_Strong_Markov` |
| `SHP_Fresh_Star` | `SHP_Fresh` | `SHP_Fresh SdL_SDE_Fresh_MD` |
| `SdL_example` | `SdL_SDE_sem` | `SdL_SDE_Scalar` |
| `SdL_thermostat` | `SdL_SDE_sem` | `SdL_SDE_Scalar` |
| `SdL_SDE_Rules_MD` | `SdL_SDE_Fresh_MD SdL_Dense_Fresh_SDE` | unchanged |

There are no cycles:
- `Kernel_MD`, `Sem_MD`, `Measurable_MD` and `Ville_MD` import neither `SHP_Fresh` nor
  anything after it.
- `SdL_SDE_Fresh_MD` imports `SHP_Fresh` and `Ville_MD`, which is still acyclic.
- No md theory mentions the scalar constant (grep at HEAD), so `SDE ↦ SDE_sc` stays inside
  `SdL_SDE_sem`.

Moves:
- `fresh_end_SDE` (SHP_Fresh 2023) moves to the end of `SdL_SDE_Fresh_MD`, because its new
  proof needs `fresh_end_SDE_md`:
  ```isabelle
  lemma fresh_end_SDE:   (* statement = HEAD with SDE_fresh ↦ SDE_fresh1 *)
    assumes ok: "sde_ok x b σ H k" and put: "put⇘x⇙ k ∈ borel →⇩M S"
    shows "∃P. fresh_end P (SDE_fresh1 x b σ H) k"
    using fresh_end_SDE_md[OF sde_ok_md_real[THEN iffD2, OF ok] put] by (simp add: SDE_fresh_def)
  ```
  `fresh_end_SDE_ref` (about `SDE_ref`, scalar) stays in SHP_Fresh, unchanged.
- `SDE_md_rcont_c2` moves from Rules_MD to `SdL_SDE_Scalar`.
- Optional: move `SDE_fresh_md_starts` from Rules_MD into SHP_Fresh, after `SDE_fresh`, and
  `dfdia_dSDE_md` and `dSDE_md_mon` into SHP_Dense after `dSDE`. Then the scalar lemmas
  there become one-line instances. Do the same for the other md adapters (Rules_MD 33–118):
  put each where its scalar counterpart is, if the lemmas its proof uses are imported there.
  `dshp_rcont_dflow` and `dshp_measurable_dflow` are in SdL_Dense_SDE; `dfdia_dclocked`,
  `dfresh_end_dflow` and `dfresh_meas_dclocked` are in SHP_Dense_Fresh; `dshp_rcont_dclocked`
  is in SdL_Dense_Fresh_SDE. The plain alternative is to leave the adapters in Rules_MD and
  port the scalar proofs directly; both are acceptable. Moving avoids duplicated proof text.

### A.4 Per-theory port recipes

Program-fact replacements used throughout:

| HEAD (scalar) | after switch |
|---|---|
| `SDE_starts[OF x]` | `SDE_md_starts` |
| `SDE_fresh_starts[OF x]` | `SDE_fresh_md_starts` (moved/new in SHP_Fresh; proof as Rules_MD 75–76) |
| `SDE_process_closure[OF ok]` + `¬ok` case via `SHP_process_SDE` | `SDE_md_process_closure[OF x Hk]` (covers both cases; drop the case split) |
| `SHP_process_SDE`, `SHP_time_SDE` (not-ok stop) | `SDE_md_stop_zero` / `SHP_process_SDE_md`, `SHP_time_SDE_md` with `¬ sde_good_md` from `¬ sde_ok_md` (`sde_good_md_def`), and `sde_ok_md_real` |
| `SDE_not_ok_fdia` | `SDE1_not_ok_fdia` |
| `SDE_mon` | `SDE1_mon` (fewer premises; `apply (rule …)` subgoal order changes) |
| `SDE_measurable[OF sm]` | `SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF sm]]` |
| `SDE_rcont_c2[OF c2]` (Dense_Fresh_SDE 255) | `SDE_md_rcont_c2[OF sde_c2_md_real[THEN iffD2, OF c2]]` |
| `SDE_ville_at`, `SDE_ville_random` | `SDE1_ville_at`, `SDE1_ville_random` |
| `SDE_ville_aux`, `SDE_ville`, `SDE_ville_random_aux` | via `SDE_md_ville_random_aux` (A.1) |
| `SDE_end_frontier` (loop 745) | its proof: `using SDE_md_end_frontier[OF sde_ok_md_real[THEN iffD2, OF ok]] by simp` |
| `fresh_end_SDE` in `dfresh_end_dSDE` | `dfresh_end_dSDE_md[OF sde_ok_md_real[THEN iffD2, OF ok] put]` |
| `sde_ok_def` (to derive `vwb_lens x` from `ok`) | unchanged (scalar `sde_ok` stays in statements) |

Theory by theory (statement inventory from the HEAD grep):
- **SdL_SDE.thy**: the locale only (A.2).
- **SdL_SDE_sem**:
  - Rename the constant `SDE ↦ SDE_sc` (definition at 531, every use in this file).
  - Rename `diff ↦ diff_sc` and `diff_random ↦ diff_random_sc`.
  - Delete the sublocale at 674–686.
  - Proofs are unchanged.
  - Update the `text` that says this is "the" program.
- **SdL_SDE_Kernel_MD, Measurable_MD**: no text change; recheck only.
- **SdL_SDE_Sem_MD**: rename the definition `SDE_md ↦ SDE` and all its uses, including the
  `SDE_md_rep` statement. Add `SDE1`.
- **SdL_SDE_Ville_MD**: rename the uses `SDE_md ↦ SDE`.
- **SdL_SDE_Scalar** (NEW): everything in A.1 and A.2.
- **SHP_Fresh**:
  - Retype `SDE_fresh` and add `SDE_fresh1`.
  - `SDE_fresh_starts`: from `SDE_fresh_md_starts`.
  - `consumes_SDE_fresh` and `fdia_SDE_fresh`: proofs unchanged; the statements become the
     `1` instances.
  - `SDE_fresh_mon`: replace the `sde_ok` case split by `SDE_md_process_closure[OF assms(1,3)]`.
    The `None` case uses `0 ≤ l`.
  - `fresh_meas_SDE_fresh`: as in the table.
  - `fresh_end_SDE`: moves out.
- **SdL_SDE_Fresh_MD**: rename `SDE_md ↦ SDE` in the text. Note that
  `clocked θ (SDE x b σ H)` is now `SDE_fresh x b σ H`; you may fold it with
  `SDE_fresh_def[symmetric]`, but nothing requires it. Add `fresh_end_SDE`.
- **SHP_Fresh_Star**: import only.
- **SHP_Fresh_Model**: recheck only.
- **SHP_Dense**:
  - Retype `dSDE` and add `dSDE1`.
  - `dfdia_dSDE`: `unfolding dSDE_def by (rule dfdia_dflow[OF SDE_md_starts])`.
  - `dSDE_mon`: from `dSDE_md_mon` (Rules_MD 36–47, proof verbatim), keeping the `sde_open`
    premise unused.
- **SdL_Dense_measurable**: recheck.
- **SdL_Dense_SDE**:
  - `dSDE_ville_aux`, `dSDE_ville` and `dSDE_ville_random_aux`: A.1.
  - `ddiff` and `ddiff_random`: `SDE_md_starts` and `SDE1_ville_at`/`SDE1_ville_random`.
  - `SDE_defined_before_stop`: `by (rule SDE_md_defined_before_stop)`.
  - `dshp_rcont_dSDE`, `dshp_measurable_dSDE` and `dshp_measurable_dSDE_meas`: as the md
    adapters (Rules_MD 49–58). Check the premises against HEAD (`dshp_rcont_dSDE` may
    assume `vwb_lens`; keep it).
- **SdL_Dense_box**: `dbox_diff` and `dbox_diff_safe` take `SDE_md_starts` and
  `SDE1_ville_at`.
- **SdL_Dense_example**:
  - Text only: `dSDE ↦ dSDE1` in `dSHP_example_def`.
  - `dexample_generator` and `dexample` are unchanged.
- **SdL_Dense_thermostat**:
  - `dOn_SDE` and `dOff_SDE` use `dSDE1`.
  - Line 56: `states_dflow[OF SDE_md_starts]`.
  - The not-ok branch uses `SDE_md_stop_zero` or `SHP_process_SDE_md` and `sde_ok_md_real`.
- **SHP_Dense_Fresh**:
  - Retype `dSDE_fresh` and add `dSDE_fresh1`.
  - `dSDE_fresh_eq`: unchanged.
  - `dfresh_end_dSDE`: as in the table.
  - `dfdia_dSDE_fresh`: `dfdia_dclocked[OF SDE_md_starts oi f0]` and the new `dfdia_dSDE`.
  - `dSDE_fresh_mon`: as `dSDE_fresh_md_mon` (Rules_MD 85–98), with no case split.
- **SdL_Dense_Fresh_SDE**: replace the program facts in `dSDE_ville_all` (case `sde_ok`: use
  the new `dSDE_ville`; not ok: unchanged), `SDE_rcont_c2`, `dshp_rcont_dSDE_fresh`,
  `dfresh_diff_events`, `dfresh_diff_split(_q)`, `dfresh_diff_prob`, `dfresh_diff` and
  `dfresh_box_diff*`.
- **SdL_SDE_Rules_MD**:
  - Delete the three wrapper definitions, `dSDE_fresh_md_eq` and (if moved)
    `SDE_md_rcont_c2`.
  - In every proof, `unfolding dSDE_md_def ↦ dSDE_def`,
    `dSDE_fresh_md_def ↦ dSDE_fresh_def`, `dSDE_fresh_md_eq ↦ dSDE_fresh_eq` and
    `SDE_fresh_md_def ↦ SDE_fresh_def`.
  - Statements change only by A.0.2.
- **SdL_example**: `SDE ↦ SDE1` in `example_SDE`. The theorems are unchanged. Validated in
  scratch (`T12_Example`).
- **SdL_thermostat**:
  - `On_SDE` and `Off_SDE` use `SDE1`.
  - `On_SDE_temp_bound` proof: `rule SDE_mon ↦ SDE1_mon`, which has no `sde_open` subgoal.
    Re-check the `apply` script.
  - `SDE_not_ok_fdia ↦ SDE1_not_ok_fdia`.
- **SdL_Dense_Fresh_example**: `dSDE_fresh ↦ dSDE_fresh1` in `dfSHP_example_def`; nothing
  else.
- **SdL_Dense_Fresh_thermostat**: `dSDE_fresh1` in the definitions. Line 58 is unchanged
  (`sde_ok_def`).
- **SdL_Dense_Fresh_loop**:
  - `SDE_ref_end_frontier`: unchanged (scalar reference).
  - `SDE_end_frontier`: as in the table.
  - `dSDE_fresh_fin`: `SDE_fresh_starts[OF x]`, or `SDE_fresh_md_starts`.
  - `dSDE_fresh_not_ok`: the simp set gets `SHP_process_SDE_md SHP_time_SDE_md`, with
    `¬ sde_good_md` from `n` via `sde_ok_md_real`/`sde_good_md_def`.
  - Lines 1035/1039:
    `dfresh_meas_dclocked[OF SDE_md_starts SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF On_meas]]]`.
  - `dfsystem_upto_bound`: **statement must be byte-identical** (it does not mention the
    program).
- **SdL_Dense_Platzer**, **SdL_Platzer_Equiv**, **SdL_prob**: recheck only.

### A.5 Landing points

The session does not build between L1 and L5, because retyping a constant breaks every
theory below it. A landing point is therefore an IC2 check of a prefix of theories. Do not
commit until L6 passes. Then make one commit of named files (AGENTS: never `-a`).

The server must be started from `SdL_Base` (not `SdL`): `-l SdL_Base` plus the project `-d`.
Never load an `SdL` heap. Once per server, plant an error to confirm a check really
processes the files.

| step | edit | IC2-check these theories (all must be `ok`, 0 sorry) | Who |
|---|---|---|---|
| T12.1 | SdL_SDE (locale), SdL_SDE_sem (rename, sublocale out), Sem_MD/Ville_MD (`SDE_md ↦ SDE`, `SDE1`), NEW SdL_SDE_Scalar (A.1, A.2, `diff`, `diff_random`), SdL_example, SdL_thermostat (imports, `SDE1`) | SdL_SDE, SdL_SDE_sem, SdL_SDE_MD, Kernel_MD, Sem_MD, Measurable_MD, Ville_MD, SdL_SDE_Scalar, SdL_example, SdL_thermostat | Sonnet |
| T12.2 | SHP_Fresh, SdL_SDE_Fresh_MD (+`fresh_end_SDE`), SHP_Fresh_Star (import) | + SHP_Fresh, SdL_SDE_Fresh_MD, SHP_Fresh_Star, SHP_Fresh_Model | Sonnet |
| T12.3 | SHP_Dense, SdL_Dense_SDE, SdL_Dense_box, SdL_Dense_example, SdL_Dense_thermostat | + SHP_Dense, SdL_Dense_measurable, SdL_Dense_SDE, SdL_Dense_box, SdL_Dense_example, SdL_Dense_thermostat | Sonnet |
| T12.4 | SHP_Dense_Fresh, SdL_Dense_Fresh_SDE | + SHP_Dense_Fresh, SdL_Dense_Fresh_SDE, SdL_Dense_Platzer | Sonnet |
| T12.5 | SdL_SDE_Rules_MD, SdL_Dense_Fresh_example, SdL_Dense_Fresh_thermostat, SdL_Dense_Fresh_loop | + those four | Sonnet; Opus look if the loop fights back |
| T12.6 | ROOT: add `SdL_SDE_Scalar` after `SdL_SDE_Ville_MD`. SOUNDNESS #39. PLAN (MS T12 tick). Regression script (A.6) over all files. Isabelle2025-2 full `SdL` build, then Isabelle2026 `SdL` build (Ito unchanged, so no Ito rebuild). Commit. | full session | Sonnet; Opus reviews #39 |

Check each step's list with `"$isa" ic2 check -n $server <abs path> --command-timeout 60`.
Check the last theory of the step: its imports pull in the others, and the status reports
all theories. Then run `ic2 check status` until it reaches a terminal state, and
`ic2 query sorry` on each edited file. At each step, run A.6 on that step's files: any
statement diff outside the substitution and the listed exceptions is a bug.

### A.6 Regression check against HEAD (`c3477bd`)

Run this from the project root after each landing point. It prints every lemma whose
statement (header up to the first `proof`/`by`/`unfolding`/`using`/`apply`) differs from
HEAD's after the substitution. Moved lemmas are matched by name across all files.
```python
# /tmp/.../scratchpad/regress.py   usage: python3 -I regress.py *.thy
import re, subprocess, sys
HEAD = "c3477bd"
start = re.compile(r'^\s*(lemma|theorem|corollary|definition|abbreviation)\s+([A-Za-z0-9_\']+)')
stop = re.compile(r'^\s*(proof|by|unfolding|using|apply|including|text|\(\*)')
def stmts(src):
    out, L, i = {}, src.split('\n'), 0
    while i < len(L):
        m = start.match(L[i])
        if m:
            j = i + 1
            while j < len(L) and not stop.match(L[j]) and not start.match(L[j]): j += 1
            out[m.group(2)] = ' '.join(' '.join(L[i:j]).split()); i = j
        else: i += 1
    return out
def subst(f, s):
    w = lambda a, b, t: re.sub(r'(?<![A-Za-z_])' + a + r'(?![A-Za-z_0-9])', b, t)
    if f == 'SdL_SDE_sem.thy': return w('SDE', 'SDE_sc', s)
    for a, b in [('dSDE_fresh', 'dSDE_fresh1'), ('SDE_fresh', 'SDE_fresh1'), ('dSDE', 'dSDE1'), ('SDE', 'SDE1'),
                 ('dSDE_fresh_md', 'dSDE_fresh'), ('SDE_fresh_md', 'SDE_fresh'), ('dSDE_md', 'dSDE'), ('SDE_md', 'SDE')]:
        s = w(a, b, s)
    return s
old, new = {}, {}
for f in sys.argv[1:]:
    try: src = subprocess.run(['git', 'show', f'{HEAD}:{f}'], capture_output=True, text=True, check=True).stdout
    except subprocess.CalledProcessError: src = ''
    for n, s in stmts(src).items(): old[n] = (f, subst(f, s))
    for n, s in stmts(open(f).read()).items(): new[n] = (f, s)
ren = {'diff_sc': 'diff', 'diff_random_sc': 'diff_random'}
for n, (f, s) in sorted(new.items()):
    o = old.get(ren.get(n, n))
    if o and o[1] != s: print(f'CHANGED {n} ({o[0]} -> {f})\n  HEAD: {o[1]}\n  NOW : {s}')
for n in sorted(set(old) - set(new) - set(ren.values())): print(f'GONE {n} ({old[n][0]})')
```
Expected output at T12.6:
- `CHANGED` for the definitions `SDE_fresh`, `dSDE`, `dSDE_fresh` and `SDE` (retyped);
- `CHANGED` for `diff` and `diff_random`: in SdL_SDE_sem they are now `diff_sc` and
  `diff_random_sc`, and the new ones live in SdL_SDE_Scalar with `SDE1`. Check that the
  new text equals the HEAD text with `SDE ↦ SDE1`;
- `GONE` for `dSDE_md`, `SDE_fresh_md`, `dSDE_fresh_md` and `dSDE_fresh_md_eq`;
- nothing else.

The locale is not a lemma; diff `SdL_SDE.thy` by hand. Lines from `sorry`-free scalar
examples (`example`, `dexample`, `dexample_fails`, `dfexample`, `dfexample_fails`,
`On_SDE_temp_bound`, `dfsystem_upto_bound`, `dexample_step*`) must not appear.

---------------------------------------------------------------------------------------------

## Part B. MS.3: the original 2-D example (after T12)

### B.0 What the original said, what is there now

- `d38c2e7:SdL_example.thy` has
  `abbreviation example_SDE ≡ SDE (λ_. [x ↝ -x/2, y ↝ -y/2]) (λ_ _ _. [x ↝ -y, y ↝ x]) H`.
  Its coefficients are substitutions on the whole state, so `x` and `y` both move. It also has
  `lemma example: assumes "prob_space M" shows "𝒫(x in M. SdL_system Z x ≥ 1) ≤ 1/3"`, with
  `SdL_system = ⟨(?x²+y²≤1/3 ; x := x/2) ; example_SDE⟩ (x²+y²)`. The proof stated an `L`
  computation with `sorry`.
- HEAD keeps the program shape, but `example_SDE ≡ SDE x (- $x / 2)⇩e ($x)⇩e H`. This is a
  scalar stand-in, `dx = -x/2 dt + x dW`, chosen so that the generator of `x²+y²` is still 0
  (PLAN Phase 3.1, lines 165–169). **No SOUNDNESS entry records this stand-in**; #40 below
  closes it.
- The dense and fresh versions (`dexample`, `dfexample`) add the precondition
  `x²+y² ≤ 1/3` at `Z` (Decision 14, SOUNDNESS #24/#25) and `Z ∈ space S` (#32).

MS.3 adds the 2-D versions **beside** the scalar ones. All existing theorems stay
byte-identical, apart from the T12 `SDE ↦ SDE1` text.

### B.1 Names and placement

Suffix `_2d`. The original name `example` is taken by the scalar regression.

| new theory | imports | ROOT position |
|---|---|---|
| `SdL_example_2D` | `SdL_example SdL_SDE_Rules_MD` | after `SdL_SDE_Rules_MD` |
| `SdL_Dense_example_2D` | `SdL_Dense_example SdL_example_2D` | after `SdL_example_2D` |
| `SdL_Dense_Fresh_example_2D` | `SdL_Dense_Fresh_example SdL_Dense_example_2D` | after `SdL_Dense_example_2D` |

`SdL_SDE_Rules_MD` is needed because `diff_md`, `ddiff_md` and `dfresh_diff_md` live there.
It pulls in the dense/fresh stack, which is acceptable. Do not move `diff_md` up for this.

Every statement and proof below is **exactly** the checked scratch text (`MS3_Stmts.thy`),
with the pre-switch names renamed:
- programs: `SDE_md ↦ SDE`, `dSDE_md ↦ dSDE`, `dSDE_fresh_md ↦ dSDE_fresh`;
- lemmas: `example_md_* ↦ example_2d_*`, `example_md ↦ example_2d`,
  `dexample_md ↦ dexample_2d`, `dfexample_md ↦ dfexample_2d`;
- definitions: `SHP_example_md ↦ SHP_example_2d` and the same for every other `*_md`;
- abbreviations: `example_b_md ↦ example_b_2d`, `example_σ_md ↦ example_σ_2d`;
- the locale `SdL_example_fresh_md ↦ SdL_example_fresh_2d`.

If MS.3 runs **before** T12, use the scratch text verbatim (`_md` program names). It is
already proved.

### B.2 Steps

**S1. Lens and slice facts** (`SdL_example_2D`, `context SdL_example`). Proved.
```isabelle
lemma example_2d_lens: "vwb_lens (x +⇩L y)"
  by (simp add: plus_vwb_lens)

lemma example_2d_get [simp]:
  "get⇘x⇙ (put⇘x +⇩L y⇙ k v) = fst v" "get⇘y⇙ (put⇘x +⇩L y⇙ k v) = snd v"
  using indeps vwbs by (simp_all add: lens_plus_def lens_indep_get split_beta)

lemma example_2d_phi_slice: "(x⇧2 + y⇧2)⇩e (put⇘x +⇩L y⇙ k v) = (v - 0) ∙ (v - 0)"
  by (simp add: inner_prod_def power2_eq_square)

lemma example_2d_H_slice: "{v. H (put⇘x +⇩L y⇙ k v)} = {v. v ∙ v < 10}"
  by (simp add: inner_prod_def power2_eq_square)
```
`indeps`/`vwbs` are the dataspace facts (`x ⨝ y`, `y ⨝ x`, `vwb_lens x/y`). The form
`(v - 0) ∙ (v - 0)` is chosen to match the library lemma `ito_c2_on_md_dist_sq` (S3) without
rewriting.

**S2. SDE data, program, coefficients** (`context SdL_example_sde`). Proved.
```isabelle
abbreviation example_b_2d :: "'s ⇒ real × real" where
  "example_b_2d ≡ (λs. (- get⇘x⇙ s / 2, - get⇘y⇙ s / 2))"
abbreviation example_σ_2d :: "'s ⇒ unit ⇒ real × real" where
  "example_σ_2d ≡ (λs _. (- get⇘y⇙ s, get⇘x⇙ s))"
abbreviation "example_SDE_2d ≡ SDE (x +⇩L y) example_b_2d example_σ_2d H"

definition "SHP_example_2d ≡ ((SHP_test (x⇧2 + y⇧2 ≤ 1/3)⇩e ; SHP_assign [x ↝ x/2]) ; example_SDE_2d)"
definition "SdL_system_2d ≡ ⟨SHP_example_2d⟩ (SdL_fun (x⇧2 + y⇧2)⇩e)"

lemma example_2d_coeffs: "sde_coeffs_md (x +⇩L y) example_b_2d example_σ_2d H"
proof (rule sde_coeffs_md_global[of 1])
  fix k i
  show "1-lipschitz_on UNIV (λv. example_b_2d (put⇘x +⇩L y⇙ k v))"
  proof -
    have e: "(λv. example_b_2d (put⇘x +⇩L y⇙ k v)) = (λv. (- 1/2) *⇩R v)" by (auto simp: fun_eq_iff)
    have "(1 * 1)-lipschitz_on UNIV (λv::real × real. (- 1/2) *⇩R v)"
      by (rule lipschitz_on_cmult_upper[OF lipschitz_on_id]) simp
    then show ?thesis unfolding e by simp
  qed
  show "1-lipschitz_on UNIV (λv. example_σ_2d (put⇘x +⇩L y⇙ k v) i)"
    by (rule lipschitz_onI) (auto simp: dist_Pair_Pair dist_real_def add.commute power2_commute)
qed

lemma example_2d_open: "sde_open (x +⇩L y) H"
  unfolding sde_open_def example_2d_H_slice by (intro allI open_Collect_less continuous_intros)

lemma example_2d_ok: "H k ⟹ sde_ok_md (x +⇩L y) example_b_2d example_σ_2d H k"
  unfolding sde_ok_md_def using example_2d_lens example_2d_coeffs example_2d_open by blast
```
`example_2d_ok` is the **non-vacuity witness**. The md rules carry no `sde_coeffs`/`sde_open`
premise, so without it the theorems would also hold for an SDE that never runs. Keep it;
SOUNDNESS #40 cites it.

Pitfall, found in scratch: `simp` normalises the abbreviation `example_b_2d` to
`(- (get x s / 2), …)` inside goals. After that, a fact stated with the abbreviation no longer
rewrites (`simp add: foo_eq` fails). Use `using foo_eq[OF …] by simp` (both sides normalised),
or `blast` on the unfolded definition, as above. A direct `lipschitz_onI` + `auto` proof
for `b` produced `(aa/2 - a/2)² + … ≤ (a-aa)² + …`, which neither `smt` nor `algebra_simps`
closed in 20 s; hence the scaled-identity route.

**S3. C² and generator** (`context SdL_example_sde`). Proved.
```isabelle
lemma example_2d_c2_on:
  "ito_c2_on_md {v. H (put⇘x +⇩L y⇙ k v)} (λv. (x⇧2 + y⇧2)⇩e (put⇘x +⇩L y⇙ k v))
     (λv. 2 *⇩R blinfun_inner_left (v - 0)) (λ_. 2 *⇩R Blinfun blinfun_inner_left)"
proof -
  have e: "(λv. (x⇧2 + y⇧2)⇩e (put⇘x +⇩L y⇙ k v)) = (λv. (v - 0) ∙ (v - 0))"
    by (rule ext) (rule example_2d_phi_slice)
  show ?thesis unfolding e by (rule ito_c2_on_md_dist_sq)
qed

lemma example_2d_c2: "sde_c2_md (x +⇩L y) H (x⇧2 + y⇧2)⇩e"
  unfolding sde_c2_md_def
proof (intro allI impI conjI)
  fix k
  show "∃D D2. ito_c2_on_md {v. H (put⇘x +⇩L y⇙ k v)} (λv. (x⇧2 + y⇧2)⇩e (put⇘x +⇩L y⇙ k v)) D D2"
    by (intro exI) (rule example_2d_c2_on)
  show "continuous_on (closure {v. H (put⇘x +⇩L y⇙ k v)}) (λv. (x⇧2 + y⇧2)⇩e (put⇘x +⇩L y⇙ k v))"
    unfolding example_2d_phi_slice by (intro continuous_intros)
qed

lemma example_2d_generator_eq:   (* "the generator of x² + y² is 0" *)
  "H k ⟹ app_sdl (L_md (x +⇩L y) example_b_2d example_σ_2d (SdL_fun (x⇧2 + y⇧2)⇩e)) k ω = 0"
proof -
  assume Hk: "H k"
  have pg: "put⇘x +⇩L y⇙ k (get⇘x +⇩L y⇙ k) = k" using example_2d_lens by simp
  have "app_sdl (L_md (x +⇩L y) example_b_2d example_σ_2d (SdL_fun (x⇧2 + y⇧2)⇩e)) (put⇘x +⇩L y⇙ k (get⇘x +⇩L y⇙ k)) ω =
      ereal (ito_generator_md (λu. example_b_2d (put⇘x +⇩L y⇙ k u)) (λi u. example_σ_2d (put⇘x +⇩L y⇙ k u) i)
        (λv. 2 *⇩R blinfun_inner_left (v - 0)) (λ_. 2 *⇩R Blinfun blinfun_inner_left) (get⇘x +⇩L y⇙ k))"
    by (rule L_md_SdL_fun_slice[OF example_2d_lens example_2d_open example_2d_c2_on]) (simp only: pg Hk)
  also have "… = 0"
  proof -
    have bl: "blinfun_apply (Blinfun blinfun_inner_left) = (blinfun_inner_left :: real × real ⇒ _)"
      by (rule Blinfun_inverse) (simp add: bounded_linear_blinfun_inner_left)
    have g: "get⇘x +⇩L y⇙ k = (get⇘x⇙ k, get⇘y⇙ k)" by (simp add: lens_plus_def)
    show ?thesis
      by (simp add: ito_generator_md_def bl g blinfun.scaleR_left blinfun_inner_left.rep_eq inner_prod_def algebra_simps)
  qed
  finally show ?thesis by (simp add: pg zero_ereal_def)
qed

lemma example_2d_generator:
  "H ⟶⇩S L_md (x +⇩L y) example_b_2d example_σ_2d (SdL_fun (x⇧2 + y⇧2)⇩e) ≤ 0"
proof (rule SdL_leqI)
  fix k ω
  show "app_sdl (H ⟶⇩S L_md (x +⇩L y) example_b_2d example_σ_2d (SdL_fun (x⇧2 + y⇧2)⇩e)) k ω ≤ app_sdl 0 k ω"
  proof (cases "H k")
    case True
    then show ?thesis using example_2d_generator_eq[OF True, of ω] True
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed
```
The math: `D v = 2⟨v,·⟩` and `D2 = 2⟨·,·⟩`, so `Df(b) = 2⟨v, -v/2⟩ = -|v|²`. With
`σ = (-y, x)`, `½ D2(σ,σ) = |σ|² = |v|²`; the sum is 0. Library facts found with
`find_theorems`: `ito_c2_on_md_dist_sq`, `ito_generator_md_def`, `blinfun_inner_left.rep_eq`,
`Blinfun_inverse`, `blinfun.scaleR_left`, `lipschitz_on_cmult_upper` and `lipschitz_on_id`.
Pitfalls:
- `Blinfun_inverse[OF bounded_linear_blinfun_inner_left[unfolded mem_Collect_eq[symmetric]]]`
  inside `simp` timed out (>30 s), so use the separate fact `bl`;
- the `H` side condition of `L_md_SdL_fun_slice` needs `simp only: pg Hk`, because plain
  `simp` unfolds `H`.

**S4. The theorem `example_2d`** (`SdL_example_2D`). Proved. It reuses `example_step` and
`example_det_end` from `SdL_example`.
```isabelle
lemma example_2d:
  shows "𝒫(ω in M. SdL_system_2d Z ω ≥ 1) ≤ 1/3"
proof -
  let ?f = "SdL_fun (x⇧2 + y⇧2)⇩e"
  have "𝒫(ω in M. ereal 1 ≤ (⟨(SHP_test (x⇧2 + y⇧2 ≤ 1/3)⇩e ; SHP_assign [x ↝ x/2]) ; example_SDE_2d⟩ ?f) Z ω) ≤ 1/3"
  proof (rule diff_md[OF example_2d_c2 _ _ _ example_2d_generator example_det_end])
    show "0 < (1::real)" by simp
    show "0 ≤ ?f" by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix ω
    show "(⟨SHP_test (x⇧2 + y⇧2 ≤ 1/3)⇩e ; SHP_assign [x ↝ x/2]⟩ ?f) Z ω ≤ ereal (1 * (1/3))"
      by (rule example_step)
  qed
  then show ?thesis unfolding SdL_system_2d_def SHP_example_2d_def by (simp only: one_ereal_def[symmetric])
qed
```
This is the original statement: no precondition, and no `prob_space M` assumption, which the
locale now gives.

Check S1–S4 with
`"$isa" ic2 check -n $server $project/SdL_example_2D.thy --command-timeout 60`, then
`ic2 check status` and `ic2 query sorry`.

**S5. Dense version** (`SdL_Dense_example_2D`, `context SdL_example_sde`). `dexample_2d` is
proved; `dexample_2d_fails` copies the proof of `dexample_fails` with `dSdL_system ↦
dSdL_system_2d`.
```isabelle
definition "dSHP_example_2d ≡
  ((dtest (x⇧2 + y⇧2 ≤ 1/3)⇩e ;⇩D dassign [x ↝ x/2]) ;⇩D dSDE (x +⇩L y) example_b_2d example_σ_2d H)"
definition "dSdL_system_2d ≡ dfdia dSHP_example_2d (SdL_fun (x⇧2 + y⇧2)⇩e)"

lemma dexample_2d:
  assumes pre: "get⇘x⇙ Z ^ 2 + get⇘y⇙ Z ^ 2 ≤ 1/3"
  shows "𝒫(ω in M. dSdL_system_2d Z ω ≥ 1) ≤ 1/3"
proof -
  let ?f = "SdL_fun (x⇧2 + y⇧2)⇩e"
  have "𝒫(ω in M. ereal 1 ≤ app_sdl (dfdia dSHP_example_2d ?f) Z ω) ≤ 1/3"
    unfolding dSHP_example_2d_def
  proof (rule ddiff_md[OF example_2d_c2 _ _ _ example_2d_generator dexample_end])
    show "0 < (1::real)" by simp
    show "0 ≤ ?f" by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix ω
    show "app_sdl (dfdia (dtest (x⇧2 + y⇧2 ≤ 1/3)⇩e ;⇩D dassign [x ↝ x/2]) ?f) Z ω ≤ ereal (1 * (1/3))"
      by (rule dexample_step[OF pre])
  qed
  then show ?thesis unfolding dSdL_system_2d_def by (simp only: one_ereal_def[symmetric])
qed

lemma dexample_2d_fails:
  assumes "1 ≤ get⇘x⇙ Z ^ 2 + get⇘y⇙ Z ^ 2"
  shows "𝒫(ω in M. dSdL_system_2d Z ω ≥ 1) = 1"
  (* proof of dexample_fails verbatim, dSdL_system ↦ dSdL_system_2d *)
```

**S6. Fresh version** (`SdL_Dense_Fresh_example_2D`). New locale, adding one assumption:
```isabelle
locale SdL_example_fresh_2d = SdL_example_fresh +
  assumes put_y_meas: "(λ(k, v). put⇘y⇙ k v) ∈ S ⊗⇩M borel →⇩M S"
begin
```
`put_xy_meas` and `example_2d_sde_meas` are proved; the proofs are below. Use the
`borel_prod[symmetric]` unfolding: `measurable` cannot split `borel :: (real × real) measure`
otherwise.
```isabelle
lemma put_xy_meas: "(λ(k, v). put⇘x +⇩L y⇙ k v) ∈ S ⊗⇩M borel →⇩M S"
proof -
  have a: "(λp. (fst p, snd (snd p :: real × real))) ∈ S ⊗⇩M borel →⇩M S ⊗⇩M borel"
    unfolding borel_prod[symmetric] by measurable
  have b: "(λp. put⇘y⇙ (fst p) (snd (snd p :: real × real))) ∈ S ⊗⇩M borel →⇩M S"
    using measurable_compose[OF a put_y_meas] by (simp add: split_beta')
  have c: "(λp. (put⇘y⇙ (fst p) (snd (snd p :: real × real)), fst (snd p))) ∈ S ⊗⇩M borel →⇩M S ⊗⇩M borel"
    using b unfolding borel_prod[symmetric] by measurable
  have "(λp. put⇘x⇙ (put⇘y⇙ (fst p) (snd (snd p :: real × real))) (fst (snd p))) ∈ S ⊗⇩M borel →⇩M S"
    using measurable_compose[OF c put_x_meas] by (simp add: split_beta')
  then show ?thesis by (simp add: lens_plus_def split_beta')
qed

lemma example_2d_sde_meas: "sde_meas_md S (x +⇩L y) example_b_2d example_σ_2d H"
  unfolding sde_meas_md_def
proof (intro conjI allI)
  show "(λ(k, v). put⇘x +⇩L y⇙ k v) ∈ S ⊗⇩M borel →⇩M S" by (rule put_xy_meas)
  show "example_b_2d ∈ borel_measurable S" by measurable
  show "⋀i. (λk. example_σ_2d k i) ∈ borel_measurable S" by measurable
  show "{k ∈ space S. H k} ∈ sets S" by (simp add: expr_defs; measurable)
  show "get⇘x +⇩L y⇙ ∈ borel_measurable S" by (simp add: lens_plus_def; measurable)
  have e: "(λ(k, v). infdist v (- {u. H (put⇘x +⇩L y⇙ k u)})) = (λp. infdist (snd p) (- {u::real × real. u ∙ u < 10}))"
    by (simp add: example_2d_H_slice split_beta' inner_prod_def power2_eq_square)
  have "continuous_on UNIV (λv::real × real. infdist v (- {u. u ∙ u < 10}))"
    by (intro continuous_intros)
  then have "(λv::real × real. infdist v (- {u. u ∙ u < 10})) ∈ borel_measurable borel"
    by (rule borel_measurable_continuous_onI)
  then show "(λ(k, v). infdist v (- {u. H (put⇘x +⇩L y⇙ k u)})) ∈ borel_measurable (S ⊗⇩M borel)"
    unfolding e by measurable
qed
```
The slice of `H` does not depend on `k`, so the scalar closed form `example_infdist` has no
analogue here. Continuity of `infdist` suffices.

Program and theorem. `dfexample_2d` is proved; `dfexample_2d_fails` copies the proof of
`dfexample_fails`.
```isabelle
definition "dfSHP_example_2d ≡
  ((dftest (x⇧2 + y⇧2 ≤ 1/3)⇩e ;⇩D dfassign [x ↝ x/2]) ;⇩D dSDE_fresh (x +⇩L y) example_b_2d example_σ_2d H)"
definition "dfSdL_system_2d ≡ dfdia dfSHP_example_2d (lift_sdl (SdL_fun (x⇧2 + y⇧2)⇩e))"

theorem dfexample_2d:
  assumes pre: "get⇘x⇙ Z ^ 2 + get⇘y⇙ Z ^ 2 ≤ 1/3" and Z: "Z ∈ space S"
  shows "𝒫(ω in M. app_sdl dfSdL_system_2d (Z, ω) () ≥ 1) ≤ 1/3"
proof -
  let ?f = "SdL_fun (x⇧2 + y⇧2)⇩e"
  obtain P where fe: "dfresh_end P (dftest (x⇧2 + y⇧2 ≤ 1/3)⇩e ;⇩D dfassign [x ↝ x/2]) Z"
    using dfexample_fresh_end[OF Z] by blast
  have "𝒫(ω in M. ereal 1 ≤ app_sdl (dfdia dfSHP_example_2d (lift_sdl ?f)) (Z, ω) ()) ≤ 1/3"
    unfolding dfSHP_example_2d_def
  proof (rule dfresh_diff_md[OF example_2d_c2 example_2d_sde_meas example_phi_meas _ example_2d_generator _ fe])
    show "⋀s. 0 ≤ (x⇧2 + y⇧2)⇩e s" by simp
    show "0 < (1::real)" by simp
    fix ω assume "ω ∈ space M"
    show "app_sdl (dfdia (dftest (x⇧2 + y⇧2 ≤ 1/3)⇩e ;⇩D dfassign [x ↝ x/2]) (lift_sdl ?f)) (Z, ω) () ≤ ereal (1 * (1/3))"
      by (rule dfexample_step[OF pre])
  qed
  then show ?thesis unfolding dfSdL_system_2d_def by (simp only: one_ereal_def[symmetric])
qed

lemma dfexample_2d_fails:
  assumes "1 ≤ get⇘x⇙ Z ^ 2 + get⇘y⇙ Z ^ 2"
  shows "𝒫(ω in M. app_sdl dfSdL_system_2d (Z, ω) () ≥ 1) = 1"
  (* proof of dfexample_fails verbatim with dfSdL_system ↦ dfSdL_system_2d *)
end
```

**S7. Integration.**
- ROOT: add the three theories after `SdL_SDE_Rules_MD`.
- SOUNDNESS #40 (Part C).
- PLAN: tick MS.3.
- Full `SdL` build with Isabelle2025-2, then with Isabelle2026.
- Run A.6: the scalar example theorems must not appear.
- Commit the named files.

If MS.3 is done before T12, do S1–S7 with the `_md` program names, then let T12 rename
them. A.6 treats the S-theorems like any other lemma.

---------------------------------------------------------------------------------------------

## Part C. SOUNDNESS entries

**#39 Switch to the Euclidean program (T12).** It records:
- The program `SDE` (and `dSDE`, `SDE_fresh`, `dSDE_fresh`) is now the vector program of #37.
  On per-start null sets its pointwise semantics differs from #28. There is no uniform null
  set (`sde_run_flow`) for the new program.
- The scalar program is kept as `SDE_sc` in `SdL_SDE_sem`, with its lemmas. The rules
  `diff`/`diff_random` there are now `diff_sc`/`diff_random_sc`.
- Locale `sdl_sde`: the program is polymorphic in `'v::euclidean_space` with `unit`
  columns, and `SDE_starts` loses its `vwb_lens` premise (a strengthening).
- Every other lemma keeps its statement up to `SDE ↦ SDE1` etc. (A.0), checked by A.6.
  Scalar rules keep their premises, some now unused, e.g. `sde_coeffs` in `diff`.
- Internal scalar facts with no counterpart for the new program: `sde_run_flow`,
  `sde_regb`, `sde_pflow` and `SDE_reach_approx`.
- Name the new bridges `SDE1_ville_at` (no `vwb`/`sde_open` premise) and
  `SDE1_ville_random`.

**#40 The original 2-D example is restored (MS.3).** It records:
- Original: `d38c2e7` `example` with the substitution-valued 2-D SDE.
- Since Phase 3 the scalar `dx = -x/2 dt + x dW` (generator of `x²+y²` still 0) had stood in
  for it, with **no entry** until now.
- Now `example_2d`, `dexample_2d` and `dfexample_2d` use `SDE (x +⇩L y)` with `b = (-x/2,
  -y/2)`, `σ = (-y, x)` and one driver.
  - `example_2d` has the original statement, with `prob_space M` from the locale.
  - The dense and fresh versions have the preconditions of #24/#25 (precondition at `Z`)
    and #32 (`Z ∈ space S`).
  - The fresh version adds `put⇘y⇙` measurability (`SdL_example_fresh_2d`), as #32 did for
    `put⇘x⇙`. It is needed for `put⇘x +⇩L y⇙` and not implied by the dataspace (witness of
    #28: trivial sigma-algebra).
- Representation change: the coefficients are vectors on the lens `x +⇩L y` instead of
  substitutions on the whole state. The dynamics are the same.
- Non-vacuity: the md rules have no coefficient premise, so a bound would hold trivially for
  a program that stops at once. `example_2d_ok` shows `sde_ok_md` on `H`.
- The scalar examples stay as regressions.

MS.4's thermostat entry, planned as #40 in `ms2_design.md` §5, therefore becomes **#41**.
MS.3 lands first. If MS.4 lands first, swap the numbers.

---------------------------------------------------------------------------------------------

## Part D. Risks and open points

1. **Paper snippets.** They were removed in `c3477bd`, so no snippet constraint applies.
2. **Session cannot build between T12.1 and T12.5.** Use prefix checks and one final commit.
   If a worker stops midway, the hand-over must name the last green landing point. RESUME.md
   is untracked; use it for this.
3. **Hidden uses of the scalar `SHP_process_SDE` in proofs.**
   - The grep inventory covers statements. Proofs may use more scalar internals:
     `SHP_process_SDE`, `SHP_time_SDE`, `SDE_rep`, `sde_ok_props`, `SDE_process_closure`.
     The known places are in SHP_Fresh 480–525, SHP_Dense 863–900, SHP_Dense_Fresh
     1879–1910, SdL_Dense_thermostat ≈56, the loop 760–800, SdL_thermostat 57–65 and
     SdL_Dense_Fresh_SDE 164–200.
   - Use the A.4 table. If a proof needs `sde_ok x b σ H k ⟹ SHP_process (SDE1 …) k 0 ω =
     Some k`, it is `SHP_process_SDE_md` plus the `sde_good_md` case. On the md side there is
     a null-set case "ok but not good", where the run stops at once (#37). AE statements
     (loop) absorb it. **Pointwise statements for `ok` states that relied on the scalar run
     being defined at every outcome would be false**. None was found in statements; watch
     for it in proofs, e.g. "the SDE is not stuck at time 0 when ok".
4. **`dfsystem_upto_bound`** (loop 1318).
   - Its proof goes through `dfresh_end_body`, `dfresh_meas_body`, `dSDE_fresh_end_frontier`
     and `dfresh_diff_prob`-style rules. All of these are covered by bridges.
   - The scale-function proof (`Off_scale_c2`, `Off_scale_gen`) is scalar `sde_c2`/`L` and
     reaches the program only through the scalar rules.
   - The rest of the loop works with the noise and the end-state distribution. If it uses
     the scalar `sde_exit`/`sde_path` as the end time of the program, rather than only
     through `SDE_ref_end_frontier`, that part needs `sde_reference_md`. The grep shows
     `sde_exit`/`sde_path` only in `SDE_ref_end_frontier`, which stays.
5. **Abbreviation folding in goals.** `SDE1` is a parse-time abbreviation. Instances where
   `σ` is itself `λk _. …` (e.g. `(0.1)⇩e`) beta-reduce to the same term. The scratch
   `example1` confirms this for `($x)⇩e`. If a goal shows `SDE x b (λk _. 0.1) H` where a
   lemma expects `SDE1 x b (λs. 0.1) H`, they are the same term. `rule` works; only
   pretty-printing differs.
6. **ROOT pitfall (AGENTS).** IC2 treats theories in a parent heap's ROOT as loaded. The
   server uses `SdL_Base`, which contains no SdL theory, so this is safe. Plant one error per
   server anyway.
7. **MS.3 statements under T12.** The scratch theorems are under the pre-switch names. After
   T12 only the program names change (B.1). Nothing in S1–S6 uses `sde_ok`, scalar `L`, or
   an internal that T12 changes, so the proofs should carry over unchanged.
8. **No new library lemma** is needed in Ito_Integral or Brownian_Motion. All MS.3 calculus
   is covered by `ito_c2_on_md_dist_sq`, `L_md_SdL_fun_slice` and `sde_coeffs_md_global`.

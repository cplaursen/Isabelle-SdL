# Removing the safe-event premise `evs` from the safety rules (Decision 22, item 1)

Status: design, 2026-12-10. All statements below are type-checked **and proved** (no `sorry`)
in the scratch theory `/tmp/claude-1000/s/398945433458/scratchpad/safe/Safe_Scratch.thy`
(imports `SdL_Fresh.SdL_SDE_Rules_MD`; IC2 server `sdl_s`, Isabelle2025-2, verdict `ok`,
`query sorry`: 0, diagnostics: 0 errors). The proofs can be pasted into the theories as they are.

## 1. Problem

Each safety rule concludes

    1 - p ≤ 𝒫(ω in M. ∀v ∈ tr_states (SHP_trace (α ; β) Z ω). safe v)

and takes the premise `evs`: this "always safe" event is in `sets M`. For an arbitrary `safe`, the
event quantifies over uncountably many positions. It is measurable only under completion or a
début/section theorem, so `evs` cannot be discharged in general. In Isabelle `measure M X = 0`
for `X ∉ sets M`, so without `evs` the old conclusion would be false.

Rules that have `evs` (and the box-event premise `ev`, where present):

| rule | file | context | `ev` | `evs` |
|---|---|---|---|---|
| `dbox_diff_safe_gen` | `SDE/SdL_box.thy` | `sdl_filtered` | yes | yes |
| `dbox_diff_safe` | `SDE/SdL_box.thy` | `sdl_brownian` | yes | yes |
| `dfresh_box_diff_safe_prob` | `Fresh/SdL_Fresh_SDE.thy` | `sdl_fresh` | (`pre`: prefix event measurable) | yes |
| `dfresh_box_diff_safe` | `Fresh/SdL_Fresh_SDE.thy` | `sdl_fresh` | no | yes |
| `dfresh_box_diff_safe_prob_gen` | `Fresh/SdL_Fresh_SDE.thy` | `sdl_fresh_base` | (`pre`) | yes |
| `dfresh_box_diff_safe_gen` | `Fresh/SdL_Fresh_SDE.thy` | `sdl_fresh_base` | no | yes |
| `dbox_diff_safe_md` | `Fresh/SdL_SDE_Rules_MD.thy` | `sdl_multi_brownian` | yes | yes |
| `dfresh_box_diff_safe_prob_md` | `Fresh/SdL_SDE_Rules_MD.thy` | `sdl_multi_fresh` | (`pre`) | yes |
| `dfresh_box_diff_safe_md` | `Fresh/SdL_SDE_Rules_MD.thy` | `sdl_multi_fresh` | no | yes |

**Consumers.** A grep over all `.thy` files (Examples, Platzer, Syntax included) finds none
outside these three files. The only consumers are the `_md` wrappers, which call the `_gen`
rules, and the scalar `dfresh_box_diff_safe`, which calls `dfresh_box_diff_safe_prob`. The
thermostat's `dfsystem_upto_safe` (`Examples/SdL_Fresh_loop.thy`) proves its own safe event
measurable inline, because its safe set is a sublevel set of the formula, and it does not use
these rules. So the change cannot break Examples, Platzer or Syntax.

## 2. Options evaluated (Decision 6 ranking)

### (A) Inner-event form: chosen

Conclude that a **measurable** event `A` of probability at least `1 - p` exists on which every
visited state is safe:

    ∃A∈sets M. 1 - p ≤ measure M A ∧ (∀ω∈A. ∀v ∈ tr_states (SHP_trace (α ; β) Z ω). safe v)

Equivalently, the inner probability of the safe event is at least `1 - p`, and the supremum is
attained. The rule has **no measurability premise on `safe`, the safe event or the box/diamond
event**, and no hypothesis on `safe` at all beyond `unsafe` (`¬ safe s ⟹ k ≤ φ s`). With `evs`
it gives the old conclusion by monotonicity (`prob_inner_le`), so every old rule becomes a
corollary with its text unchanged.

Why no measurability premise is needed:

- **Superdense, deterministic-end prefix (`dbox_diff_safe*`).** `ddiff_gen` computes a cover:
  `ville_at` gives a measurable `B ⊇ {k ≤ ⟨α;dflow β⟩φ}` with `k·measure B ≤ φ Z' ≤ k·p`. The
  current proof then measures the (possibly non-measurable) event itself. The new lemma
  `ddiff_gen_cover` returns `B`. The degenerate cases are `B = space M` (`1 ≤ p`) and `B = {}`
  (empty event; `0 ≤ p` follows from `bd` and `pos`). Take `A = space M - B`. Off `B` the
  diamond is `< k`, so each visited `v` has `φ v < k` (`dfdia_app`, `SUP_upper`), so `safe v`
  (`unsafe`). So the box-event premise `ev` is not needed either. It was only needed to turn
  `P(diamond event) ≤ p` into a lower bound on the complement.
- **Fresh (`dfresh_box_diff_safe*`).** The existing proof already builds the cover:
  `dfresh_diff_split_q(_gen)` gives a measurable `B` with `measure B ≤ q` and
  `{c ≤ ⟨α;SDE⟩φ} ⊆ Pre ∪ B`, where `Pre = {c ≤ ⟨α⟩φ}`, and `dfresh_unsafe_reaches` gives
  `space M - Safe ⊆ Pre ∪ B`. `evs` was used only in the final `prob_compl` step. Take
  `A = space M - (C ∪ B)`.
- **The `pre` premise of the `_prob` rules** (`Pre ∈ sets M`) is about the arbitrary prefix `α`,
  so it cannot be discharged. It *can* be generalised per Decision 6: the inner `_prob` rules
  take any measurable cover `C ⊇ Pre`, with `C ∈ sets M`, and bound by `measure M C`. With
  `C = Pre` (`pre`, `order_refl`) this is the old bound. The `k·p` rules (`dfresh_box_diff_safe*`)
  use `C = {}` through `dfresh_prefix_empty`, as now.
- Can `ev`/`pre` be discharged from `dfdia_sdl_measurable`/`dfdia_borel_measurable` under the
  rules' other premises? No. That needs `shp_measurable (α ; β)` and `shp_rcont (α ; β) f`, and
  the rules leave the prefix `α` arbitrary. With (A) this is moot for `ev` and `evs`.

### (B) Measurability for structured safe sets: feasible only as a helper

- What `tr_states` covers: every position `(j, s)` with `0 ≤ s ≤ tr_dur j` of every segment
  `j ≤ tr_len`, including zero-duration (point) segments and the initial state (Decision 14).
  `dfdia_seg_Sup` writes the diamond as a countable sup over segments of sups over the closed
  interval `[0, dur_j]`. Under `shp_rcont`, `sup_interval_measurable` reduces each interval to
  countably many times plus the right end point, so point segments are covered.
- **Sublevel sets of a right-continuous formula: proved.** If `safe v ⟷ app_sdl f v ω ≤ c` with
  `f` jointly measurable and right-continuous along `α`, then the safe event equals
  `{⟨α⟩f ≤ c}`, which is measurable (`dfdia_sublevel_sets`, below). This covers what
  `dfsystem_upto_safe` does inline. For a closed safe set `K` of a metric component
  `get x`, take `f s = infdist (get x s) K`. It is continuous, so `dshp_rcont_dSDE`,
  `SDE_md_rcont_c2` and the closure lemmas (`dshp_rcont_seq` and others) apply, given the same
  property for the prefix.
- **Open safe sets (closed unsafe set)** give `∀v. f v < c`, which is not a sublevel event: the
  sup over an infinite trace or a right-continuous segment need not be attained. This would
  need lower semicontinuity in `sup_interval_measurable`, a generalisation of `fdia_measurable`
  in the Time layer. That is research-level (O) and not needed.
- **Arbitrary Borel `safe`**: needs the début theorem or a completed `M`. It is out of scope.

(B) always adds hypotheses (on `safe` and on `α`). (A) adds none and implies the (B)
conclusions together with `evs`. **Decision: (A)**, plus the cheap (B) helper
`dfdia_sublevel_sets`, so that users who need the old equality form can discharge `evs` in the
common case.

### Rejected alternatives

- Outer/inner measure as a new constant (`inner_prob M Q = ⨆{measure M A | A ∈ sets M, A ⊆ Q}`):
  this is equivalent to (A), but it adds a definition and a library of lemmas. The
  existential is standard and is already the form of `dfresh_diff_split_q`.
- Stating on `completion M`: changes the measure space of every consumer. (A) implies the
  completion statement whenever the safe event is null-measurable, so nothing is lost.
- Cover form `∃B∈sets M. measure M B ≤ p ∧ (∀ω∈space M - B. …)`: equivalent (`A = space M - B`).
  (A) is preferred because it keeps the `1 - p ≤ …` shape of the old conclusion.

## 3. Exact statements

Names: `_inner` (inner-probability form). The premises are exactly the old ones minus `ev`/`evs`.
In the `_prob` rules, `pre` is replaced by the cover `C`/`preC`. The unused premises of
SOUNDNESS #39 (`vwb_lens`, `sde_coeffs`, `sde_open` in the scalar `sdl_brownian` rules) are
kept for uniformity. Decision 22 item 4 drops them in one sweep.

### 3.1 `SDE/SdL_SDE_Trace.thy`, context `sdl_filtered`, after `ddiff_gen`

```isabelle
lemma ddiff_gen_cover:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B
    \<and> measure M B \<le> p"
```
Proof (scratch lines 17–83): the body of `ddiff_gen`, returning `B` (`ville_at_def`, `dseq_event`,
`dfdia_dflow`, `dfdia_fin_le`, `pos`, `mult_le_cancel_left_pos`); `space M` if `1 ≤ p`; `{}` if
the event is empty.

Optional (S): reprove `ddiff_gen` from `ddiff_gen_cover`. If the event is in `sets M`, use
`finite_measure_mono`. Otherwise use `measure_notin_sets`, and `0 ≤ measure M B ≤ p`. This
removes the duplicated proof body. Its statement is unchanged.

### 3.2 `SDE/SdL_box.thy`

Before the box rules, a generic lemma (e.g. in a `context prob_space` block at the start of the
section "The box form of the differential rule"):

```isabelle
lemma (in prob_space) prob_inner_le:
  assumes A: "A \<in> sets M" and AQ: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> Q \<omega>" and Q: "{\<omega>\<in>space M. Q \<omega>} \<in> sets M"
  shows "measure M A \<le> \<P>(\<omega> in M. Q \<omega>)"
  by (rule finite_measure_mono[OF _ Q]) (use AQ sets.sets_into_space[OF A] in blast)
```

In the Measurability section (`context sdl_space`), the (B) helper:

```isabelle
lemma dfdia_sublevel_sets:
  assumes "shp_measurable \<alpha>" "sdl_measurable f" "shp_rcont \<alpha> f" "k \<in> space S"
  shows "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega> \<le> c} \<in> sets M"
```
Proof: the set equals `{⟨α⟩f k ω ≤ c}` (`dfdia_app`, `SUP_le_iff`); `dfdia_borel_measurable`.

Context `sdl_filtered`:

```isabelle
theorem dbox_diff_safe_gen_inner:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v)"
```
Proof: `ddiff_gen_cover` (obtain via `using ddiff_gen_cover[OF st va k0 bd fnn0] de by (metis
(no_types, lifting))`; note that `[OF … de]` mis-instantiates the two-variable premise `de`, and
`by blast` then times out); `A = space M - B`; `prob_space.prob_compl`; per state `dfdia_app` +
`SUP_upper` + `unsafe`.

`dbox_diff_safe_gen` keeps its text. New proof: `have "∃A∈sets M. …" by (rule
dbox_diff_safe_gen_inner[OF st va k0 bd fnn0 de unsafe])`, `then obtain A … by blast`, then
`prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs]`. `ev` is now unused.

Context `sdl_brownian`:

```isabelle
theorem dbox_diff_safe_inner:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE1 x b \<sigma> H) Z \<omega>). safe v)"
```
Proof: `unfolding SDE_def by (rule dbox_diff_safe_gen_inner[OF SDE_md_starts SDE1_ville_at[OF
assms(4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7,9) unsafe])`.
`dbox_diff_safe` keeps its text. Its 30-line direct proof is replaced by the corollary pattern
above (`dbox_diff_safe_inner[OF assms(1-9) unsafe]`, `evs`).

### 3.3 `Fresh/SdL_Fresh_SDE.thy`

Context `sdl_fresh_base` (after `dfresh_unsafe_reaches`, before the old `_gen` rules):

```isabelle
theorem dfresh_box_diff_safe_prob_gen_inner:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and C: "C \<in> sets M" and preC: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<subseteq> C"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - (measure M C + q) \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v))"

theorem dfresh_box_diff_safe_gen_inner:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v))"
```

Context `sdl_fresh` (scalar), same shape with `x c2 sm \<phi>m nn gen` in place of
`st bm rc dbs va \<phi>m nn` and `SDE_fresh1 x b \<sigma> H` in place of `dclocked \<theta> \<beta>`:

```isabelle
theorem dfresh_box_diff_safe_prob_inner:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and C: "C \<in> sets M" and preC: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<subseteq> C"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - (measure M C + q) \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"

theorem dfresh_box_diff_safe_inner:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
```

Proofs:
- `_prob_inner`: obtain `B` from `dfresh_diff_split_q(_gen)[OF … c fe q exp]`;
  `measure_Un_le[OF C B(1)]`; `prob_space.prob_compl` on `C ∪ B`; per state
  `dfresh_unsafe_reaches[where safe=safe and φ=φ, OF unsafe v]` with `B(2)`, `preC`;
  `A = space M - (C ∪ B)`.
- The `k·p` `_inner` rules: case `1 ≤ p`: `A = {}`. Otherwise the prefix event is `⊆ {}` by
  `dfresh_prefix_empty[OF nn k pre]` (`by (simp only: not_le)`), then `_prob_inner` with
  `C = {}` (`sets.empty_sets`), `dfresh_prefix_p0[OF nn k pre]`, `dfresh_prefix_exp[OF nn k pre]`.
- The old rules `dfresh_box_diff_safe_prob(_gen)` keep their text. New proof: `_prob_inner[OF … pre
  order_refl q exp unsafe]`, obtain `A`, `prob_inner_le[… evs]` (scratch
  `dfresh_box_diff_safe_prob_gen'`). The old `dfresh_box_diff_safe(_gen)` keep their text
  *and* their current proofs (they call the `_prob` rule), or use the same corollary pattern
  from their `_inner` versions. Either works. Prefer the corollary pattern, so that the
  `1 ≤ p` case split happens only once.

### 3.4 `Fresh/SdL_SDE_Rules_MD.thy`

Context `sdl_multi_brownian`, after `dbox_diff_safe_md`:

```isabelle
theorem dbox_diff_safe_md_inner:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE x b \<sigma> H) Z \<omega>). safe v)"
```
Context `sdl_multi_fresh`: `dfresh_box_diff_safe_prob_md_inner` (premises of
`dfresh_box_diff_safe_prob_md` with `pre` replaced by `C`/`preC`, `evs` dropped; conclusion
`∃A∈sets M. 1 - (measure M C + q) ≤ measure M A ∧ (∀ω∈A. ∀v ∈ tr_states (SHP_trace (α ;
SDE_fresh x b σ H) (Z, ω) ()). safe (fst v))`) and `dfresh_box_diff_safe_md_inner` (premises of
`dfresh_box_diff_safe_md` minus `evs`; conclusion with `1 - p`). Proofs are one-liners over the
`_gen_inner` rules, exactly as the existing `_md` proofs (scratch lines 300–361). The old `_md`
rules are unchanged: they call the old `_gen` rules, which still exist.

## 4. Which old rules become corollaries

All nine rules in the table keep their **exact text**. `dbox_diff_safe_gen`, `dbox_diff_safe`,
`dfresh_box_diff_safe_prob(_gen)` and `dfresh_box_diff_safe(_gen)` get new short proofs from
their `_inner` versions plus `evs`. The three `_md` rules are unchanged: they call the `_gen`
rules. No statement changes, so no inherited statement is weakened or strengthened. The
original development (`d38c2e7`) has no safety rule at all (only the false `temp_safe`,
SOUNDNESS #16).

Side effect: in `dbox_diff_safe_gen`, `dbox_diff_safe` and `dbox_diff_safe_md` the box-event
premise `ev` becomes unused. Dropping it is a strengthening that changes the text, so it is not
done silently here. It joins the unused-premise sweep of Decision 22 item 4 (see Open
question 1).

## 5. Record text

### SOUNDNESS.md (append; next number)

```
### 43. The safety rules no longer need the safe event to be measurable (PLAN Decision 22, item 1)
No soundness defect. The safety rules of our own design (the original development has none)
concluded `1 - p ≤ 𝒫(ω in M. ∀v ∈ tr_states (SHP_trace (α ; β) Z ω). safe v)` under the premise
that this event is in `sets M`. For an arbitrary `safe` the event quantifies over uncountably many
trace positions and need not be measurable without completion or a début theorem, so the premise
could not be discharged in general. Without it the conclusion would be false (a non-measurable set
has measure 0 in Isabelle).
- New rules, `_inner` forms, with no measurability premise on the safe event or on the box event:
  `∃A∈sets M. 1 - p ≤ measure M A ∧ (∀ω∈A. ∀v ∈ tr_states (…). safe v)`, an attained inner-probability
  bound. `dbox_diff_safe_gen_inner`, `dbox_diff_safe_inner` (SdL_box), `dbox_diff_safe_md_inner`,
  `dfresh_box_diff_safe_prob_md_inner`, `dfresh_box_diff_safe_md_inner` (SdL_SDE_Rules_MD),
  `dfresh_box_diff_safe_prob(_gen)_inner`, `dfresh_box_diff_safe(_gen)_inner` (SdL_Fresh_SDE).
  The `_prob` forms also replace the measurability of the prefix event by any measurable cover `C`
  of it, bounding by `measure M C`.
- Key lemma: `ddiff_gen_cover` (SdL_SDE_Trace) returns the measurable cover of the diamond event
  that `ddiff_gen` already built from `ville_at`; the fresh rules use `dfresh_diff_split_q(_gen)`.
- The old rules `dbox_diff_safe(_gen,_md)`, `dfresh_box_diff_safe(_prob)(_gen,_md)` keep their
  text and are corollaries through `prob_inner_le`. In `dbox_diff_safe(_gen,_md)` the box-event
  premise `ev` is now unused; it is dropped with the other unused premises (Decision 22, item 4).
- Helper for the old form: `dfdia_sublevel_sets` (SdL_box) proves the safe event measurable when
  `safe` is a sublevel set `f ≤ c` of a measurable formula that is right-continuous along the
  program, e.g. `infdist` to a closed set.
```

### PLAN.md

- 6F.5, replace the "Open: the safe event …" bullet by:
  `Closed (Decision 22.1, SOUNDNESS #43): the _inner rules need no safe-event premise; the old
  rules are corollaries.` Keep the sentence on `dfresh_end_seq`/`dfresh_end_dSDE`.
- 6F.5 "Boxes" bullet: replace "only the safe event must be measurable, unlike `dbox_diff_safe`"
  with "no measurability premise in the `_inner` form".
- Decision 22: mark item (1) done with the date and `SOUNDNESS #43`. Add to item (4): "`ev` in
  `dbox_diff_safe(_gen,_md)`" (if Open question 1 is answered "defer").

### Theory prose

- `SdL_box.thy`, text before `dbox_diff_gen`: mention the `_inner` forms.
- `SdL_Fresh_SDE.thy` lines 29–30 and 235–236 (section overviews), and line 766–767
  ("Unlike `dbox_diff_safe`, only the safe event needs to be measurable"): reword to name the
  `_inner` forms as primary, with the old forms as corollaries under `evs`.
- `SdL_SDE_Rules_MD.thy` header: add the three `_md_inner` rules.

## 6. Steps

All proofs exist in the scratch theory, so every step is routine (S). The parent runs each
`ic2 check` (one in flight), on a server whose heap is below the edited session: `sdl_s`
(heap `SdL_Superdense`) processes `SdL_SDE`/`SdL_Fresh` from source.

1. **S**: `SDE/SdL_SDE_Trace.thy`: add `ddiff_gen_cover` after `ddiff_gen` (optionally reprove
   `ddiff_gen` from it; its text is unchanged).
   Validate: `chk.sh …/SDE/SdL_SDE_Trace.thy`.
2. **S**: `SDE/SdL_box.thy`: add `prob_space.prob_inner_le`, `dfdia_sublevel_sets` (in the
   `sdl_space` measurability block), `dbox_diff_safe_gen_inner`, `dbox_diff_safe_inner`. Replace
   the proofs of `dbox_diff_safe_gen` and `dbox_diff_safe` by the corollary pattern. Update the
   prose. Validate: `chk.sh …/SDE/SdL_box.thy`.
3. **S**: `Fresh/SdL_Fresh_SDE.thy`: add the four `_inner` rules (the `_gen` ones in
   `sdl_fresh_base` before `dfresh_box_diff_safe_prob_gen`, the scalar ones in `sdl_fresh`
   before `dfresh_box_diff_safe_prob`). Reprove the four old rules as corollaries. Update the
   prose. Validate: `chk.sh …/Fresh/SdL_Fresh_SDE.thy`.
4. **S**: `Fresh/SdL_SDE_Rules_MD.thy`: add the three `_md_inner` rules and update the header.
   Validate: `chk.sh …/Fresh/SdL_SDE_Rules_MD.thy`.
5. **S**: statement-preservation check. A scratch theory importing `SdL_Fresh.SdL_SDE_Rules_MD`
   restates the nine old rules verbatim (as `lemma … by (rule old_name)`), as in #42, and
   `ic2 query sorry` on the four edited files returns 0.
6. **S**: records: SOUNDNESS #43, PLAN (6F.5, Decision 22), as in §5. Commit only the named
   files on `ai-rewrite`.
7. **S** (parent, final): stop idle servers, then run the full build
   `(cd $D/Isabelle-SdL && $ISA build -j 1 -o threads=2 -d $UTP -d ../Brownian_Motion -d ../Ito_Integral -d . SdL_Syntax)`
   (covers Examples, Platzer and Syntax), and the Isabelle2026 release build if final
   integration is due.

Optional, not required for Decision 22.1:
- **S**: the same cover trick gives `dbox_diff_gen_inner` / `dfresh_box_diff(_gen)_inner` /
  `dbox_diff_md_inner` for the *box-event* rules (`∃A∈sets M. 1 - p ≤ measure M A ∧ A ⊆ {-k < [α;β](-φ)}`),
  removing `ev` there too.
- **O**: generalise `sup_interval_measurable`/`fdia_measurable` from right-continuity to right
  lower semicontinuity, so that open-safe/closed-unsafe sets also get a measurable safe event.
  This is not needed once (A) is in place.

## 7. Open questions for the user

1. With the `_inner` rules in place, `ev` is unused in `dbox_diff_safe(_gen,_md)`. Should it be
   dropped now (a strengthening, recorded in #43), or deferred to the unused-premise sweep of
   Decision 22 item 4? Recommendation: defer, so that this change has no statement changes.
2. Naming: `_inner` (proposed), or another suffix such as `_ev`/`_exists`?
3. Should the box-event `_inner` rules (optional step above) be included in the same change?

## 7. Decisions (user, 2026-12-10)

1. **Drop `ev` from the safety rules now.** `dbox_diff_safe_gen`, `dbox_diff_safe` and
   `dbox_diff_safe_md` lose the box-event premise `ev`. This is a strengthening (fewer
   premises, same conclusion), recorded in SOUNDNESS #43. Every other old statement keeps its
   exact text.
2. **Suffix `_inner`** as proposed.
3. **Include the box-event inner rules.** Add `_inner` versions of `dbox_diff_gen`,
   `dbox_diff`, `dbox_diff_md` and of `dfresh_box_diff` (and its `_gen`/`_md` forms where they
   exist). They conclude `∃A∈sets M. 1 - p ≤ measure M A ∧ (∀ω∈A. - ereal k < app_sdl (dfbox …) …)`
   with no `ev`, from `ddiff_gen_cover` / `dfresh_diff_split_q(_gen)`. The old box rules keep
   their text, including `ev` (their conclusion is a probability, so measurability is needed).

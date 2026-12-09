theory SdL_Fresh_horizon
  imports SdL_Fresh_loop "SdL_Fresh.SdL_SDE_Rules_MD"
begin

section \<open> Time horizons for loops of fresh programs \<close>

text \<open> Generic lemmas for MS.4 (the thermostat with a clock): a first-exceedance union bound, a
  horizon cut for a loop whose body blocks outside a guard, Markov's inequality for a count of
  events, and the Euclidean fresh SDE ending on the frontier of its domain. \<close>

declare [[literal_variables]]

subsection \<open> Counting lemmas and frontiers of boxes \<close>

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


subsection \<open> Horizon lemmas for fresh loops \<close>

context sdl_fresh
begin

text \<open>G4: the end of the (n+1)-th power is the end of the body from the end of the n-th.\<close>
lemma dends_pow_Suc:
  "dends (SHP_pow (Suc i) \<beta>) Z \<omega> \<longleftrightarrow> dends (SHP_pow i \<beta>) Z \<omega> \<and>
     dends \<beta> (dend_state (SHP_pow i \<beta>) Z \<omega>) (dend_outcome (SHP_pow i \<beta>) Z \<omega>)"
  by (auto simp: dends_def dend_state_def dend_outcome_def fin_dseq split: option.splits)

lemma dend_pow_Suc:
  assumes "dends (SHP_pow (Suc i) \<beta>) Z \<omega>"
  shows "tr_fin (SHP_trace \<beta> (dend_state (SHP_pow i \<beta>) Z \<omega>, dend_outcome (SHP_pow i \<beta>) Z \<omega>) ()) =
     Some (dend_state (SHP_pow (Suc i) \<beta>) Z \<omega>, dend_outcome (SHP_pow (Suc i) \<beta>) Z \<omega>)"
  using assms by (auto simp: dends_def dend_state_def dend_outcome_def fin_dseq split: option.splits)

lemma dends_pow_le: "i \<le> n \<Longrightarrow> dends (SHP_pow n \<beta>) Z \<omega> \<Longrightarrow> dends (SHP_pow i \<beta>) Z \<omega>"
proof (induction n)
  case (Suc n) then show ?case using dends_pow_Suc[of n \<beta> Z \<omega>] by (cases "i = Suc n") auto
qed simp

text \<open>G1/G2: the union bound over iterations, counting only the iteration in which a level is
  first exceeded.\<close>
lemma dfresh_pow_incl_first:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> ereal c < app_sdl (SdL_fdia \<beta> f) z () \<Longrightarrow>
       app_sdl f z () \<le> ereal c \<Longrightarrow> z \<in> D"
  shows "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()} \<subseteq>
      {\<omega>\<in>space M. ereal c < app_sdl f (Z, \<omega>) ()} \<union> (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
proof (induction n)
  case 0
  then show ?case by (simp add: test)
next
  case (Suc n)
  obtain P where P: "dfresh_end P (SHP_pow n \<beta>) Z" using dfresh_end_pow[OF fb mb Z] by blast
  have "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow (Suc n) \<beta>) f) (Z, \<omega>) ()} \<subseteq>
      {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()} \<union> dend_in (SHP_pow n \<beta>) Z D"
  proof
    fix \<omega> assume \<omega>: "\<omega> \<in> {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow (Suc n) \<beta>) f) (Z, \<omega>) ()}"
    then have \<omega>M: "\<omega> \<in> space M" and lt: "ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta> ; \<beta>) f) (Z, \<omega>) ()" by auto
    show "\<omega> \<in> {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()} \<union> dend_in (SHP_pow n \<beta>) Z D"
    proof (cases "ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()")
      case True then show ?thesis using \<omega>M by blast
    next
      case False
      from dseq_event_pred[where T="\<lambda>x. ereal c < x", OF lt False] obtain Z'' where
        Z'': "tr_fin (SHP_trace (SHP_pow n \<beta>) (Z, \<omega>) ()) = Some Z''" "ereal c < app_sdl (SdL_fdia \<beta> f) Z'' ()" by blast
      have en: "dends (SHP_pow n \<beta>) Z \<omega>" and Zeq: "Z'' = (dend_state (SHP_pow n \<beta>) Z \<omega>, dend_outcome (SHP_pow n \<beta>) Z \<omega>)"
        using Z''(1) by (simp_all add: dfin_eq split: if_splits)
      have sp: "Z'' \<in> space (S \<Otimes>\<^sub>M M)"
        using dfresh_end_state_space[OF P \<omega>M en] dfe_sp[OF P \<omega>M en] Zeq by (simp add: space_pair_measure)
      have "app_sdl f Z'' () \<le> app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()"
        using sdl_le_app[OF dfend_le, of "SHP_pow n \<beta>" f "(Z, \<omega>)" "()"] Z''(1) by (simp add: dfend_app)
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
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> ereal c < app_sdl (SdL_fdia \<beta> f) z () \<Longrightarrow>
       app_sdl f z () \<le> ereal c \<Longrightarrow> z \<in> D"
    and q: "\<And>n k. k \<in> I n \<Longrightarrow> emeasure M (Pair k -` D \<inter> space M) \<le> q n"
    and f0: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl f (Z, \<omega>) () \<le> ereal c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()} \<le> (\<Sum>i<n. q i)"
proof -
  note hit = dfresh_pow_hit[OF fb mb Z I Z0 inv D q]
  have "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()} \<subseteq> (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
    using dfresh_pow_incl_first[OF fb mb Z DT, where n=n] f0 by (force simp: not_less)
  then have "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()} \<le>
      emeasure M (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
    by (rule emeasure_mono) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i<n. emeasure M (dend_in (SHP_pow i \<beta>) Z D))"
    by (rule emeasure_subadditive_finite) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i<n. q i)" by (rule sum_mono) (rule hit(2))
  finally show ?thesis .
qed

text \<open>G3: a loop whose body blocks outside a guard: above a level, either the first n
  iterations are, or the n-th iteration ends inside the guard.\<close>
lemma dfdia_star_horizon:
  assumes blk: "\<And>k \<omega>'. \<not> G k \<Longrightarrow> tr_fin (SHP_trace \<beta> (k, \<omega>') ()) = None \<and>
       app_sdl (SdL_fdia \<beta> f) (k, \<omega>') () = app_sdl f (k, \<omega>') ()"
    and lt: "ereal c < app_sdl (SdL_fdia (SHP_star \<beta>) f) (Z, \<omega>) ()"
  shows "ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) () \<or>
    (dends (SHP_pow n \<beta>) Z \<omega> \<and> G (dend_state (SHP_pow n \<beta>) Z \<omega>))"
proof -
  let ?d = "\<lambda>m. app_sdl (SdL_fdia (SHP_pow m \<beta>) f) (Z, \<omega>) ()"
  have step: "?d (Suc m) = sup (?d m) (case tr_fin (SHP_trace (SHP_pow m \<beta>) (Z, \<omega>) ()) of None \<Rightarrow> \<bottom>
      | Some z \<Rightarrow> app_sdl (SdL_fdia \<beta> f) z ())" for m
    by (simp add: seq_eq sup_sdl_app dfend_app)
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
    assume nG: "\<not> (dends (SHP_pow n \<beta>) Z \<omega> \<and> G (dend_state (SHP_pow n \<beta>) Z \<omega>))"
    have claim: "?d (n + j) = ?d n \<and> (0 < j \<longrightarrow> tr_fin (SHP_trace (SHP_pow (n + j) \<beta>) (Z, \<omega>) ()) = None)" for j
    proof (induction j)
      case 0 then show ?case by simp
    next
      case (Suc j)
      show ?case
      proof (cases "tr_fin (SHP_trace (SHP_pow (n + j) \<beta>) (Z, \<omega>) ()) = None")
        case True
        then show ?thesis using Suc.IH by (simp add: seq_eq sup_sdl_app dfend_app fin_dseq)
      next
        case False
        then have j0: "j = 0" using Suc.IH by auto
        then obtain z where z: "tr_fin (SHP_trace (SHP_pow n \<beta>) (Z, \<omega>) ()) = Some z" using False by auto
        have en: "dends (SHP_pow n \<beta>) Z \<omega>" and zeq: "z = (dend_state (SHP_pow n \<beta>) Z \<omega>, dend_outcome (SHP_pow n \<beta>) Z \<omega>)"
          using z by (simp_all add: dfin_eq split: if_splits)
        have nGz: "\<not> G (fst z)" using nG en zeq by simp
        have b: "tr_fin (SHP_trace \<beta> z ()) = None" "app_sdl (SdL_fdia \<beta> f) z () = app_sdl f z ()"
          using blk[OF nGz, of "snd z"] by simp_all
        have "app_sdl f z () \<le> ?d n"
          using sdl_le_app[OF dfend_le, of "SHP_pow n \<beta>" f "(Z, \<omega>)" "()"] z by (simp add: dfend_app)
        then show ?thesis using j0 z b by (simp add: seq_eq sup_sdl_app dfend_app fin_dseq sup_absorb1)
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

subsection \<open> The Euclidean fresh SDE: a fresh end from every state, and its end on the frontier \<close>

context sdl_fresh
begin

lemma dSDE_fresh_md_fin:
  assumes x: "vwb_lens x"
  shows "tr_fin (SHP_trace (SDE_fresh x b \<sigma> H) (k, \<omega>) ()) = (if SHP_time (SDE_time x b \<sigma> H) k \<omega> = \<infinity> then None else
     map_option (\<lambda>k'. (k', \<theta> (real_of_ereal (SHP_time (SDE_time x b \<sigma> H) k \<omega>)) \<omega>))
       (SHP_process (SDE_time x b \<sigma> H) k (real_of_ereal (SHP_time (SDE_time x b \<sigma> H) k \<omega>)) \<omega>))"
  unfolding dSDE_fresh_eq dflow_fields_starts[OF SDE_fresh_md_starts]
  by (simp add: SDE_fresh_time_def SHP_process_clocked)

lemma dSDE_fresh_md_not_ok:
  assumes x: "vwb_lens x" and n: "\<not> sde_ok_md x b \<sigma> H k"
  shows "SHP_trace (SDE_fresh x b \<sigma> H) (k, \<omega>) () =
    Trace (\<lambda>j s. if j = 0 then (if s = 0 then Some (k, \<omega>) else None) else None) (\<lambda>_. 0) 0 (Some (k, \<omega>))"
proof -
  have ng: "\<not> sde_good_md x b \<sigma> H k \<omega>'" for \<omega>' using n by (simp add: sde_good_md_def)
  show ?thesis
    unfolding dSDE_fresh_eq dflow_fields_starts[OF SDE_fresh_md_starts]
    using ng by (simp add: SDE_fresh_time_def SHP_process_clocked SHP_process_SDE_md SHP_time_SDE_md sde_T_md_def \<theta>_0 fun_eq_iff
        zero_ereal_def zero_ennreal.rep_eq)
qed

lemma dfresh_end_dSDE_md_not_ok:
  assumes x: "vwb_lens x" and n: "\<not> sde_ok_md x b \<sigma> H k" and k: "k \<in> space S"
  shows "dfresh_end (sigma (space M) {}) (SDE_fresh x b \<sigma> H) k"
proof -
  define P0 where "P0 = sigma (space M) ({} :: 'a set set)"
  define t where "t = SDE_fresh x b \<sigma> H"
  have Mp: "prob_space M" by unfold_locales
  have setsP0: "sets P0 = {{}, space M}" unfolding P0_def by (simp add: sigma_sets_empty_eq)
  have spP0: "space P0 = space M" unfolding P0_def by simp
  have sub: "subalgebra M P0" unfolding subalgebra_def using setsP0 spP0 by auto
  have one: "measure M (space M) = 1" using Mp by (rule prob_space.prob_space)
  note tr = dSDE_fresh_md_not_ok[OF x n, folded t_def]
  have ends: "dends t k \<omega>" "dend_outcome t k \<omega> = \<omega>" for \<omega>
    by (simp_all add: dends_def dend_outcome_def tr)
  have pos: "dpstate t k \<omega> j s = (if j = 0 \<and> s = 0 then Some k else None)" for \<omega> j s
    by (auto simp: dpstate_def tr_pos_def tr zero_enat_def zero_ereal_def)
  have fin: "map_option fst (tr_fin (SHP_trace t (k, \<omega>) ())) = Some k" for \<omega>
    by (simp add: tr)
  have "dfresh_end P0 t k"
  proof (rule dfresh_endI)
    show "{\<omega> \<in> space M. dends t k \<omega>} \<in> sets P0" by (simp add: ends setsP0)
    show "(\<lambda>\<omega>. tr_len (SHP_trace t (k, \<omega>) ())) \<in> P0 \<rightarrow>\<^sub>M count_space UNIV" by (simp add: tr)
    show "(\<lambda>\<omega>. tr_dur (SHP_trace t (k, \<omega>) ()) j) \<in> borel_measurable P0" for j by (simp add: tr)
    show "(\<lambda>\<omega>. dpstate t k \<omega> j s) \<in> P0 \<rightarrow>\<^sub>M option_measure S" for j s
      unfolding pos using k by (intro measurable_const) (simp add: space_option_measure)
    show "(\<lambda>\<omega>. map_option fst (tr_fin (SHP_trace t (k, \<omega>) ()))) \<in> P0 \<rightarrow>\<^sub>M option_measure S"
      unfolding fin using k by (intro measurable_const) (simp add: space_option_measure)
    show "dend_outcome t k \<omega> \<in> space M" if "\<omega> \<in> space M" "dends t k \<omega>" for \<omega> using that by (simp add: ends)
    show "{\<omega> \<in> space M. dends t k \<omega> \<and> dend_outcome t k \<omega> \<in> B} \<in> sets M" if "B \<in> sets M" for B
      using that sets.sets_into_space[OF that] by (auto simp: ends Collect_conj_eq Int_absorb1)
    show "measure M (A \<inter> {\<omega> \<in> space M. dends t k \<omega> \<and> dend_outcome t k \<omega> \<in> B}) =
        measure M (A \<inter> {\<omega> \<in> space M. dends t k \<omega>}) * measure M B" if A: "A \<in> sets P0" and B: "B \<in> sets M" for A B
    proof -
      have Bsp: "B \<subseteq> space M" using B by (rule sets.sets_into_space)
      then have "{\<omega> \<in> space M. \<omega> \<in> B} = B" by auto
      then show ?thesis using A one Bsp by (auto simp: setsP0 ends Int_absorb1)
    qed
  qed (fact sub)
  then show ?thesis by (simp add: P0_def t_def)
qed

lemma dfresh_end_dSDE_md_all:
  assumes x: "vwb_lens x" and k: "k \<in> space S" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. dfresh_end P (SDE_fresh x b \<sigma> H) k"
proof (cases "sde_ok_md x b \<sigma> H k")
  case True then show ?thesis by (rule dfresh_end_dSDE_md[OF _ put])
next
  case False then show ?thesis using dfresh_end_dSDE_md_not_ok[OF x False k] by blast
qed

lemma dSDE_fresh_md_end_frontier:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  shows "AE \<omega> in M. dends (SDE_fresh x b \<sigma> H) k \<omega> \<longrightarrow>
    get\<^bsub>x\<^esub> (dend_state (SDE_fresh x b \<sigma> H) k \<omega>) \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
proof -
  have x: "vwb_lens x" using ok by (simp add: sde_ok_md_def)
  show ?thesis
    using SDE_md_end_frontier[OF ok]
    by eventually_elim (auto simp: dends_def dend_state_def dSDE_fresh_md_fin[OF x])
qed

end

end

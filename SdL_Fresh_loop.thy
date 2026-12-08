theory SdL_Fresh_loop
  imports SdL_Fresh_thermostat
begin

section \<open> Loops of fresh programs, probabilistic choice, and the thermostat loop \<close>

subsection \<open> Probabilistic choice: pathwise rules \<close>

text \<open> A conditional distributes over a continuation, so a choice followed by @{term \<gamma>} is the
  choice between the two branches followed by @{term \<gamma>}. \<close>

lemma dcond_seq: "SHP_cond b \<alpha> \<beta> ; \<gamma> = SHP_cond b (\<alpha> ; \<gamma>) (\<beta> ; \<gamma>)"
proof (rule SHP_trace_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "SHP_trace (SHP_cond b \<alpha> \<beta> ; \<gamma>) k \<omega> = SHP_trace (SHP_cond b (\<alpha> ; \<gamma>) (\<beta> ; \<gamma>)) k \<omega>"
    by (simp add: SHP_seq.rep_eq SHP_cond.rep_eq)
qed

lemma dfoplus_seq: "dfoplus V d p \<alpha> \<beta> ; \<gamma> = dfoplus V d p (\<alpha> ; \<gamma>) (\<beta> ; \<gamma>)"
  by (simp add: dfoplus_def dcond_seq SHP_seq_assoc)

text \<open> The box forms of @{thm [source] dfdia_foplus} and @{thm [source] dfend_foplus}. \<close>

lemma dfbox_foplus:
  "app_sdl (dfbox (dfoplus V d p \<alpha> \<beta>) f) (k, \<omega>) u =
   inf (app_sdl f (k, \<omega>) u)
       (if V \<omega> \<le> p then app_sdl (dfbox \<alpha> f) (k, d \<omega>) u else app_sdl (dfbox \<beta> f) (k, d \<omega>) u)"
  by (simp add: dfbox_dual uminus_app dfdia_foplus ereal_uminus_sup ereal_uminus_max)

lemma dfend_box_foplus:
  "app_sdl (dfend_box (dfoplus V d p \<alpha> \<beta>) f) (k, \<omega>) u =
   (if V \<omega> \<le> p then app_sdl (dfend_box \<alpha> f) (k, d \<omega>) u else app_sdl (dfend_box \<beta> f) (k, d \<omega>) u)"
  by (simp add: dfend_box_dual uminus_app dfend_foplus)

context sdl_fresh
begin

subsection \<open> Restarting after a prefix, for any level event \<close>

text \<open> The diamond of a sequence is the supremum of two values in a linear order, so it is one of
  them: whatever property of its value holds, holds for the prefix or for the continuation from
  the end state of the prefix. \<close>

lemma dseq_event_pred:
  assumes T: "T (app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) Z \<omega>)" and nT: "\<not> T (app_sdl (SdL_fdia \<alpha> f) Z \<omega>)"
  shows "\<exists>Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<and> T (app_sdl (SdL_fdia \<beta> f) Z'' \<omega>)"
proof -
  have e: "app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) Z \<omega> = sup (app_sdl (SdL_fdia \<alpha> f) Z \<omega>) (app_sdl (dfend \<alpha> (SdL_fdia \<beta> f)) Z \<omega>)"
    by (simp add: seq_eq sup_sdl_app)
  show ?thesis
  proof (cases "tr_fin (SHP_trace \<alpha> Z \<omega>)")
    case None
    then have "app_sdl (dfend \<alpha> (SdL_fdia \<beta> f)) Z \<omega> = \<bottom>" by (simp add: dfend_app)
    then show ?thesis using T nT e by simp
  next
    case (Some Z'')
    then have "app_sdl (dfend \<alpha> (SdL_fdia \<beta> f)) Z \<omega> = app_sdl (SdL_fdia \<beta> f) Z'' \<omega>" by (simp add: dfend_app)
    then show ?thesis using T nT e Some by (auto simp: sup_max max_def split: if_splits)
  qed
qed

text \<open> The event that the diamond of @{term "\<alpha> ; \<beta>"} has a property lies in the event for
  @{term \<alpha>} together with the event that @{term \<alpha>} ends in a point of a set @{term D} of extended
  states that contains every start point from which @{term \<beta>} has the property. \<close>

lemma dfresh_seq_split:
  assumes fe: "dfresh_end P \<alpha> Z"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> T (app_sdl (SdL_fdia \<beta> f) z ()) \<Longrightarrow> z \<in> D"
  shows "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) (Z, \<omega>) ())} \<subseteq>
      {\<omega>\<in>space M. T (app_sdl (SdL_fdia \<alpha> f) (Z, \<omega>) ())} \<union>
      {\<omega>\<in>space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D}"
proof
  fix \<omega> assume \<omega>: "\<omega> \<in> {\<omega>\<in>space M. T (app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) (Z, \<omega>) ())}"
  then have \<omega>M: "\<omega> \<in> space M" and T: "T (app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) (Z, \<omega>) ())" by auto
  show "\<omega> \<in> {\<omega>\<in>space M. T (app_sdl (SdL_fdia \<alpha> f) (Z, \<omega>) ())} \<union>
      {\<omega>\<in>space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D}"
  proof (cases "T (app_sdl (SdL_fdia \<alpha> f) (Z, \<omega>) ())")
    case True
    then show ?thesis using \<omega>M by blast
  next
    case False
    from dseq_event_pred[OF T False] obtain Z'' where Z'': "tr_fin (SHP_trace \<alpha> (Z, \<omega>) ()) = Some Z''"
      "T (app_sdl (SdL_fdia \<beta> f) Z'' ())" by blast
    have en: "dends \<alpha> Z \<omega>" and Zeq: "Z'' = (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>)"
      using Z''(1) by (simp_all add: dfin_eq split: if_splits)
    have sp: "(dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
      using dfresh_end_state_space[OF fe \<omega>M en] dfe_sp[OF fe \<omega>M en] by (simp add: space_pair_measure)
    have "(dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D" using DT[OF sp] Z''(2) Zeq by simp
    then show ?thesis using \<omega>M en by blast
  qed
qed

text \<open> The restart bound: if @{term \<alpha>} ends almost surely in @{term I} (when it ends), and from
  every state of @{term I} a fresh outcome lies in the section of @{term D} with probability at
  most @{term q}, then @{term \<alpha>} ends in a point of @{term D} with probability at most @{term q}. \<close>

lemma dfresh_restart_bound:
  assumes fe: "dfresh_end P \<alpha> Z" and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
    and inv: "AE \<omega> in M. dends \<alpha> Z \<omega> \<longrightarrow> dend_state \<alpha> Z \<omega> \<in> I"
    and q: "\<And>k. k \<in> I \<Longrightarrow> emeasure M (Pair k -` D \<inter> space M) \<le> q"
  shows "emeasure M {\<omega>\<in>space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D} \<le> q"
proof -
  have "emeasure M {\<omega>\<in>space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D} =
      (\<integral>\<^sup>+\<omega>. indicator {\<omega> \<in> space M. dends \<alpha> Z \<omega>} \<omega> * emeasure M (Pair (dend_state \<alpha> Z \<omega>) -` D \<inter> space M) \<partial>M)"
    by (rule dfresh_end_restart_event[OF fe D])
  also have "\<dots> \<le> (\<integral>\<^sup>+\<omega>. q \<partial>M)"
  proof (rule nn_integral_mono_AE)
    show "AE \<omega> in M. indicator {\<omega> \<in> space M. dends \<alpha> Z \<omega>} \<omega> * emeasure M (Pair (dend_state \<alpha> Z \<omega>) -` D \<inter> space M) \<le> q"
      using inv
    proof eventually_elim
      case (elim \<omega>)
      then show ?case using q by (cases "dends \<alpha> Z \<omega>") (auto simp: indicator_def)
    qed
  qed
  also have "\<dots> = q" using prob_space.emeasure_space_1[OF sdl_prob_space] by simp
  finally show ?thesis .
qed

text \<open> Invariants of end states compose: if @{term \<alpha>} ends almost surely in @{term I} and
  @{term \<beta>} ends, from every state of @{term I}, almost surely in @{term J}, then so does
  @{term "\<alpha> ; \<beta>"}. \<close>

lemma dfresh_seq_inv:
  assumes fe: "dfresh_end P \<alpha> Z" and mb: "dfresh_meas_pos \<beta>" and J: "J \<in> sets S"
    and inv\<alpha>: "AE \<omega> in M. dends \<alpha> Z \<omega> \<longrightarrow> dend_state \<alpha> Z \<omega> \<in> I"
    and inv\<beta>: "\<And>k. k \<in> I \<Longrightarrow> AE \<omega> in M. dends \<beta> k \<omega> \<longrightarrow> dend_state \<beta> k \<omega> \<in> J"
  shows "AE \<omega> in M. dends (\<alpha> ; \<beta>) Z \<omega> \<longrightarrow> dend_state (\<alpha> ; \<beta>) Z \<omega> \<in> J"
proof -
  define g where "g z = (case tr_fin (SHP_trace \<beta> z ()) of None \<Rightarrow> False | Some z' \<Rightarrow> fst z' \<notin> J)" for z
  have gm: "g \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    unfolding g_def
  proof (rule measurable_case_option_measure[OF dmp_fin[OF mb]])
    show "(\<lambda>(v, x). fst v \<notin> J) \<in> (S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M count_space UNIV"
      using J by (simp add: case_prod_unfold) measurable
  qed simp
  define D where "D = {z \<in> space (S \<Otimes>\<^sub>M M). g z}"
  have D: "D \<in> sets (S \<Otimes>\<^sub>M M)" unfolding D_def using gm by measurable
  have Dk: "emeasure M (Pair k -` D \<inter> space M) \<le> 0" if k: "k \<in> I" for k
  proof -
    have sec: "Pair k -` D \<inter> space M \<in> sets M"
      using sets_Pair1[OF D] by (simp add: Int_absorb2 sets.sets_into_space)
    have ae: "AE \<omega> in M. \<omega> \<notin> Pair k -` D \<inter> space M"
      using inv\<beta>[OF k] by eventually_elim (auto simp: D_def g_def dfin_eq)
    have e: "{\<omega> \<in> space M. \<not> \<omega> \<notin> Pair k -` D \<inter> space M} = Pair k -` D \<inter> space M" by auto
    show ?thesis using AE_iff_measurable[OF sec e, THEN iffD1, OF ae] by simp
  qed
  define B where "B = {\<omega>\<in>space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D}"
  have BM: "B \<in> sets M" unfolding B_def by (rule dfresh_end_pair_sets[OF fe D])
  have B0: "emeasure M B \<le> 0" unfolding B_def by (rule dfresh_restart_bound[OF fe D inv\<alpha> Dk])
  have Bnull: "B \<in> null_sets M" using BM B0 by (simp add: null_sets_def)
  have "AE \<omega> in M. \<omega> \<notin> B" using AE_not_in[OF Bnull] .
  then show ?thesis using AE_space
  proof eventually_elim
    case (elim \<omega>)
    then have \<omega>M: "\<omega> \<in> space M" and nB: "\<omega> \<notin> B" by auto
    show ?case
    proof
      assume en: "dends (\<alpha> ; \<beta>) Z \<omega>"
      then obtain z' where z': "tr_fin (SHP_trace (\<alpha> ; \<beta>) (Z, \<omega>) ()) = Some z'" by (auto simp: dends_def)
      then obtain Z'' where Z'': "tr_fin (SHP_trace \<alpha> (Z, \<omega>) ()) = Some Z''" "tr_fin (SHP_trace \<beta> Z'' ()) = Some z'"
        by (auto simp: fin_dseq split: option.splits)
      have ena: "dends \<alpha> Z \<omega>" and Zeq: "Z'' = (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>)"
        using Z''(1) by (simp_all add: dfin_eq split: if_splits)
      show "dend_state (\<alpha> ; \<beta>) Z \<omega> \<in> J"
      proof (rule ccontr)
        assume nJ: "dend_state (\<alpha> ; \<beta>) Z \<omega> \<notin> J"
        have "fst z' \<notin> J" using nJ z' by (simp add: dend_state_def)
        then have "g Z''" using Z''(2) by (simp add: g_def)
        moreover have "Z'' \<in> space (S \<Otimes>\<^sub>M M)"
          using dfresh_end_state_space[OF fe \<omega>M ena] dfe_sp[OF fe \<omega>M ena] Zeq by (simp add: space_pair_measure)
        ultimately have "\<omega> \<in> B" using \<omega>M ena Zeq by (simp add: B_def D_def)
        then show False using nB by blast
      qed
    qed
  qed
qed

subsection \<open> Powers and the loop: a union bound over iterations \<close>

text \<open> The event that the run of @{term \<alpha>} from @{term Z} ends in a point of @{term D}. \<close>

definition dend_in :: "('a, 's) fshp \<Rightarrow> 's \<Rightarrow> ('s \<times> 'a) set \<Rightarrow> 'a set" where
"dend_in \<alpha> Z D = {\<omega>\<in>space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D}"

text \<open> Invariants along the iterations, which may depend on the iteration count: if the body,
  started in @{term "I n"}, ends almost surely in @{term "I (Suc n)"}, then the n-th power ends
  almost surely in @{term "I n"}. \<close>

lemma dfresh_pow_inv:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S" and I: "\<And>n. I n \<in> sets S" and Z0: "Z \<in> I 0"
    and inv: "\<And>n k. k \<in> I n \<Longrightarrow> AE \<omega> in M. dends \<beta> k \<omega> \<longrightarrow> dend_state \<beta> k \<omega> \<in> I (Suc n)"
  shows "AE \<omega> in M. dends (SHP_pow n \<beta>) Z \<omega> \<longrightarrow> dend_state (SHP_pow n \<beta>) Z \<omega> \<in> I n"
proof (induction n)
  case 0
  have "dend_state (SHP_pow 0 \<beta>) Z \<omega> = Z" for \<omega>
    by (simp add: dend_state_def SHP_test.rep_eq)
  then show ?case using Z0 by (intro AE_I2) simp
next
  case (Suc n)
  obtain P where P: "dfresh_end P (SHP_pow n \<beta>) Z" using dfresh_end_pow[OF fb mb Z] by blast
  show ?case unfolding SHP_pow.simps by (rule dfresh_seq_inv[OF P mb I Suc.IH inv])
qed

text \<open> The n-th power ends in @{term D} with probability at most @{term "q n"}, if from every
  state of @{term "I n"} a fresh outcome lies in the section of @{term D} with probability at most
  @{term "q n"}. \<close>

lemma dfresh_pow_hit:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S" and I: "\<And>n. I n \<in> sets S" and Z0: "Z \<in> I 0"
    and inv: "\<And>n k. k \<in> I n \<Longrightarrow> AE \<omega> in M. dends \<beta> k \<omega> \<longrightarrow> dend_state \<beta> k \<omega> \<in> I (Suc n)"
    and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
    and q: "\<And>n k. k \<in> I n \<Longrightarrow> emeasure M (Pair k -` D \<inter> space M) \<le> q n"
  shows "dend_in (SHP_pow n \<beta>) Z D \<in> sets M" and "emeasure M (dend_in (SHP_pow n \<beta>) Z D) \<le> q n"
proof -
  obtain P where P: "dfresh_end P (SHP_pow n \<beta>) Z" using dfresh_end_pow[OF fb mb Z] by blast
  show "dend_in (SHP_pow n \<beta>) Z D \<in> sets M" unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P D])
  show "emeasure M (dend_in (SHP_pow n \<beta>) Z D) \<le> q n"
    unfolding dend_in_def by (rule dfresh_restart_bound[OF P D dfresh_pow_inv[OF fb mb Z I Z0 inv] q])
qed

text \<open> Pathwise union: the event that the n-th power has the property lies in the event that the
  start point has it, together with the events that one of the earlier powers ends in @{term D}. \<close>

lemma dfresh_pow_incl:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> T (app_sdl (SdL_fdia \<beta> f) z ()) \<Longrightarrow> z \<in> D"
  shows "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ())} \<subseteq>
      {\<omega>\<in>space M. T (app_sdl f (Z, \<omega>) ())} \<union> (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
proof (induction n)
  case 0
  then show ?case by (simp add: test)
next
  case (Suc n)
  obtain P where P: "dfresh_end P (SHP_pow n \<beta>) Z" using dfresh_end_pow[OF fb mb Z] by blast
  have "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (SHP_pow (Suc n) \<beta>) f) (Z, \<omega>) ())} \<subseteq>
      {\<omega>\<in>space M. T (app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ())} \<union> dend_in (SHP_pow n \<beta>) Z D"
    unfolding SHP_pow.simps dend_in_def by (rule dfresh_seq_split[OF P DT])
  then show ?case using Suc.IH by (auto simp: lessThan_Suc)
qed

text \<open> The union bound over the first n iterations (a time-inhomogeneous invariant @{term I} and
  per-iteration bounds @{term q}). \<close>

theorem dfresh_pow_bound:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S" and I: "\<And>n. I n \<in> sets S" and Z0: "Z \<in> I 0"
    and inv: "\<And>n k. k \<in> I n \<Longrightarrow> AE \<omega> in M. dends \<beta> k \<omega> \<longrightarrow> dend_state \<beta> k \<omega> \<in> I (Suc n)"
    and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> T (app_sdl (SdL_fdia \<beta> f) z ()) \<Longrightarrow> z \<in> D"
    and q: "\<And>n k. k \<in> I n \<Longrightarrow> emeasure M (Pair k -` D \<inter> space M) \<le> q n"
    and f0: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> \<not> T (app_sdl f (Z, \<omega>) ())"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ())} \<le> (\<Sum>i<n. q i)"
proof -
  note hit = dfresh_pow_hit[OF fb mb Z I Z0 inv D q]
  have "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ())} \<subseteq> (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
    using dfresh_pow_incl[OF fb mb Z DT, where n=n] f0 by blast
  then have "emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ())} \<le>
      emeasure M (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
    by (rule emeasure_mono) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i<n. emeasure M (dend_in (SHP_pow i \<beta>) Z D))"
    by (rule emeasure_subadditive_finite) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i<n. q i)" by (rule sum_mono) (rule hit(2))
  finally show ?thesis .
qed

text \<open> The loop, without a horizon: the diamond of the loop is the supremum over the powers
  (@{thm [source] dfdia_star_SUP}), so the loop exceeds a level only if some power does, and the
  per-iteration bounds add up. This is useful when they are summable; for the thermostat they are
  not, and the bound over all iterations is trivial (PLAN.md, Decision 11). \<close>

theorem dfresh_star_bound:
  assumes fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P \<beta> k" and mb: "dfresh_meas_pos \<beta>"
    and Z: "Z \<in> space S" and I: "\<And>n. I n \<in> sets S" and Z0: "Z \<in> I 0"
    and inv: "\<And>n k. k \<in> I n \<Longrightarrow> AE \<omega> in M. dends \<beta> k \<omega> \<longrightarrow> dend_state \<beta> k \<omega> \<in> I (Suc n)"
    and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
    and DT: "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> ereal c < app_sdl (SdL_fdia \<beta> f) z () \<Longrightarrow> z \<in> D"
    and q: "\<And>n k. k \<in> I n \<Longrightarrow> emeasure M (Pair k -` D \<inter> space M) \<le> q n"
    and f0: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl f (Z, \<omega>) () \<le> ereal c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_star \<beta>) f) (Z, \<omega>) ()} \<le> (\<Sum>i. q i)"
proof -
  note hit = dfresh_pow_hit[OF fb mb Z I Z0 inv D q]
  have "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_star \<beta>) f) (Z, \<omega>) ()} \<subseteq> (\<Union>i. dend_in (SHP_pow i \<beta>) Z D)"
  proof
    fix \<omega> assume \<omega>: "\<omega> \<in> {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_star \<beta>) f) (Z, \<omega>) ()}"
    then obtain n where n: "ereal c < app_sdl (SdL_fdia (SHP_pow n \<beta>) f) (Z, \<omega>) ()" and \<omega>M: "\<omega> \<in> space M"
      by (auto simp: dfdia_star_SUP less_SUP_iff)
    have "\<omega> \<in> {\<omega>\<in>space M. ereal c < app_sdl f (Z, \<omega>) ()} \<union> (\<Union>i<n. dend_in (SHP_pow i \<beta>) Z D)"
      using dfresh_pow_incl[OF fb mb Z DT, where n=n] n \<omega>M by blast
    then show "\<omega> \<in> (\<Union>i. dend_in (SHP_pow i \<beta>) Z D)" using f0[OF \<omega>M] by (auto simp: not_less)
  qed
  then have "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_star \<beta>) f) (Z, \<omega>) ()} \<le>
      emeasure M (\<Union>i. dend_in (SHP_pow i \<beta>) Z D)"
    by (rule emeasure_mono) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i. emeasure M (dend_in (SHP_pow i \<beta>) Z D))"
    by (rule emeasure_subadditive_countably) (use hit(1) in auto)
  also have "\<dots> \<le> (\<Sum>i. q i)" by (rule suminf_le) (use hit(2) in auto)
  finally show ?thesis .
qed

subsection \<open> Probabilistic choice: the draw is independent of the remaining outcome \<close>

text \<open> The integral form of @{text distr} (SOUNDNESS.md, entry 31): a quantity computed from the
  current draw and the remaining outcome after it averages as the draw ranges uniformly over
  [0, 1] and the remaining outcome independently over @{term M}. This is
  @{thm [source] prob_space.indep_freeze} (Ito_Integral) with the independence
  @{thm [source] U_indep} of the draw and the shift @{term \<delta>}. \<close>

lemma draw_nn_integral:
  fixes h :: "real \<Rightarrow> 'a \<Rightarrow> ennreal"
  assumes h: "(\<lambda>(u, \<omega>). h u \<omega>) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
  shows "(\<integral>\<^sup>+\<omega>. h (U \<omega>) (\<delta> \<omega>) \<partial>M) = (\<integral>\<^sup>+u. (\<integral>\<^sup>+\<omega>. h u \<omega> \<partial>M) \<partial>uniform_measure lborel {0..1})"
proof -
  have Mp: "prob_space M" by (rule sdl_prob_space)
  define G where "G = vimage_algebra (space M) \<delta> M"
  define H where "H = vimage_algebra (space M) U borel"
  have \<delta>sp: "\<delta> \<in> space M \<rightarrow> space M" using measurable_space[OF \<delta>_measurable] by blast
  have Usp: "U \<in> space M \<rightarrow> space borel" by simp
  have subG: "subalgebra M G"
    unfolding subalgebra_def G_def using measurable_sets[OF \<delta>_measurable]
    by (auto simp: sets_vimage_algebra2[OF \<delta>sp])
  have subH: "subalgebra M H"
    unfolding subalgebra_def H_def using measurable_sets[OF U_measurable]
    by (auto simp: sets_vimage_algebra2[OF Usp])
  have ind: "prob_space.indep_set M (sets G) (sets H)"
    using U_indep unfolding G_def H_def prob_space.indep_sets2_eq[OF Mp]
    by (metis Int_commute mult.commute)
  have \<delta>G: "\<delta> \<in> G \<rightarrow>\<^sub>M M" unfolding G_def by (rule measurable_vimage_algebra1[OF \<delta>sp])
  have UH: "U \<in> H \<rightarrow>\<^sub>M borel" unfolding H_def by (rule measurable_vimage_algebra1[OF Usp])
  have f: "(\<lambda>(p, w). h p (\<delta> w)) \<in> borel_measurable (borel \<Otimes>\<^sub>M G)"
  proof -
    have "(\<lambda>z. (fst z, \<delta> (snd z))) \<in> borel \<Otimes>\<^sub>M G \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M M" using \<delta>G by measurable
    from measurable_compose[OF this h] show ?thesis by (simp add: case_prod_unfold)
  qed
  have "(\<integral>\<^sup>+\<omega>. h (U \<omega>) (\<delta> \<omega>) \<partial>M) = (\<integral>\<^sup>+ p. (\<integral>\<^sup>+ w. h p (\<delta> w) \<partial>M) \<partial>distr M borel U)"
    by (rule prob_space.indep_freeze[OF Mp subG subH ind f UH])
  also have "\<dots> = (\<integral>\<^sup>+ p. (\<integral>\<^sup>+ w. h p w \<partial>M) \<partial>uniform_measure lborel {0..1})"
  proof -
    have "(\<integral>\<^sup>+ w. h p (\<delta> w) \<partial>M) = (\<integral>\<^sup>+ w. h p w \<partial>M)" for p
    proof -
      have hp: "h p \<in> borel_measurable M" using h by measurable
      show ?thesis using nn_integral_distr[OF \<delta>_measurable, of "h p"] \<delta>_preserving hp by simp
    qed
    then show ?thesis using U_uniform by simp
  qed
  finally show ?thesis .
qed

text \<open> The choice between two continuations by the draw: weights @{term p} and
  @{term "1 - p"}. \<close>

lemma draw_choice_nn_integral:
  fixes G1 G2 :: "'a \<Rightarrow> ennreal"
  assumes G1: "G1 \<in> borel_measurable M" and G2: "G2 \<in> borel_measurable M" and p: "0 \<le> p" "p \<le> 1"
  shows "(\<integral>\<^sup>+\<omega>. (if U \<omega> \<le> p then G1 (\<delta> \<omega>) else G2 (\<delta> \<omega>)) \<partial>M) =
    ennreal p * (\<integral>\<^sup>+\<omega>. G1 \<omega> \<partial>M) + ennreal (1 - p) * (\<integral>\<^sup>+\<omega>. G2 \<omega> \<partial>M)"
proof -
  define h where "h u \<omega> = (if u \<le> p then G1 \<omega> else G2 \<omega>)" for u \<omega>
  have hm: "(\<lambda>(u, \<omega>). h u \<omega>) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
    unfolding h_def using G1 G2 by (simp add: case_prod_unfold) measurable
  define a where "a = (\<integral>\<^sup>+\<omega>. G1 \<omega> \<partial>M)"
  define b where "b = (\<integral>\<^sup>+\<omega>. G2 \<omega> \<partial>M)"
  have inner: "(\<integral>\<^sup>+\<omega>. h u \<omega> \<partial>M) = a * indicator {..p} u + b * indicator {p<..} u" for u
    by (simp add: h_def a_def b_def indicator_def)
  have U01: "emeasure lborel {0..1::real} = 1" by simp
  have e1: "emeasure (uniform_measure lborel {0..1}) {..p} = ennreal p"
    using p by (simp add: emeasure_uniform_measure Int_commute divide_ennreal_def)
  have i2: "{p<..} \<inter> {0..1} = {p<..1::real}" using p by auto
  have e2: "emeasure (uniform_measure lborel {0..1}) {p<..} = ennreal (1 - p)"
    using p i2 by (simp add: emeasure_uniform_measure Int_commute divide_ennreal_def)
  have "(\<integral>\<^sup>+\<omega>. (if U \<omega> \<le> p then G1 (\<delta> \<omega>) else G2 (\<delta> \<omega>)) \<partial>M) = (\<integral>\<^sup>+\<omega>. h (U \<omega>) (\<delta> \<omega>) \<partial>M)"
    by (simp add: h_def)
  also have "\<dots> = (\<integral>\<^sup>+u. (\<integral>\<^sup>+\<omega>. h u \<omega> \<partial>M) \<partial>uniform_measure lborel {0..1})"
    by (rule draw_nn_integral[OF hm])
  also have "\<dots> = (\<integral>\<^sup>+u. a * indicator {..p} u + b * indicator {p<..} u \<partial>uniform_measure lborel {0..1})"
    by (simp add: inner)
  also have "\<dots> = a * emeasure (uniform_measure lborel {0..1}) {..p} + b * emeasure (uniform_measure lborel {0..1}) {p<..}"
  proof -
    have sm: "sets (uniform_measure lborel {0..1::real}) = sets (borel::real measure)" by simp
    have m1: "(\<lambda>u. a * indicator {..p} u) \<in> borel_measurable (uniform_measure lborel {0..1::real})"
      by (simp add: measurable_cong_sets[OF sm refl]) measurable
    have m2: "(\<lambda>u. b * indicator {p<..} u) \<in> borel_measurable (uniform_measure lborel {0..1::real})"
      by (simp add: measurable_cong_sets[OF sm refl]) measurable
    show ?thesis by (subst nn_integral_add[OF m1 m2]) (simp add: nn_integral_cmult_indicator)
  qed
  also have "\<dots> = ennreal p * a + ennreal (1 - p) * b" by (simp add: e1 e2 mult.commute)
  finally show ?thesis by (simp add: a_def b_def)
qed

lemma draw_choice_prob:
  assumes A: "A \<in> sets M" and B: "B \<in> sets M" and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. if U \<omega> \<le> p then \<delta> \<omega> \<in> A else \<delta> \<omega> \<in> B} =
    ennreal p * emeasure M A + ennreal (1 - p) * emeasure M B"
proof -
  have E: "{\<omega>\<in>space M. if U \<omega> \<le> p then \<delta> \<omega> \<in> A else \<delta> \<omega> \<in> B} \<in> sets M"
    using A B U_measurable \<delta>_measurable by measurable
  have "emeasure M {\<omega>\<in>space M. if U \<omega> \<le> p then \<delta> \<omega> \<in> A else \<delta> \<omega> \<in> B} =
      (\<integral>\<^sup>+\<omega>. (if U \<omega> \<le> p then indicator A (\<delta> \<omega>) else indicator B (\<delta> \<omega>)) \<partial>M)"
    by (subst nn_integral_indicator[OF E, symmetric]) (auto intro!: nn_integral_cong simp: indicator_def)
  also have "\<dots> = ennreal p * (\<integral>\<^sup>+\<omega>. indicator A \<omega> \<partial>M) + ennreal (1 - p) * (\<integral>\<^sup>+\<omega>. indicator B \<omega> \<partial>M)"
    by (rule draw_choice_nn_integral) (use A B p in auto)
  finally show ?thesis using A B by simp
qed

subsection \<open> Probabilistic choice: probabilistic rules \<close>

text \<open> The end modality of a choice: the probability that the end value has a property is the
  mixture, with weights @{term p} and @{term "1 - p"}, of the probabilities for the branches. No
  condition on the formula: the branches run in the remaining outcome after the draw, which is
  independent of the draw and has law @{term M}. \<close>

theorem dfend_foplus_prob:
  assumes A: "{\<omega>\<in>space M. T (app_sdl (dfend \<alpha> f) (k, \<omega>) ())} \<in> sets M"
    and B: "{\<omega>\<in>space M. T (app_sdl (dfend \<beta> f) (k, \<omega>) ())} \<in> sets M"
    and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (dfoplus U \<delta> p \<alpha> \<beta>) f) (k, \<omega>) ())} =
    ennreal p * emeasure M {\<omega>\<in>space M. T (app_sdl (dfend \<alpha> f) (k, \<omega>) ())} +
    ennreal (1 - p) * emeasure M {\<omega>\<in>space M. T (app_sdl (dfend \<beta> f) (k, \<omega>) ())}"
proof -
  have "{\<omega>\<in>space M. T (app_sdl (dfend (dfoplus U \<delta> p \<alpha> \<beta>) f) (k, \<omega>) ())} =
      {\<omega>\<in>space M. if U \<omega> \<le> p then \<delta> \<omega> \<in> {\<omega>\<in>space M. T (app_sdl (dfend \<alpha> f) (k, \<omega>) ())}
         else \<delta> \<omega> \<in> {\<omega>\<in>space M. T (app_sdl (dfend \<beta> f) (k, \<omega>) ())}}"
    using measurable_space[OF \<delta>_measurable] by (auto simp: dfend_foplus)
  then show ?thesis using draw_choice_prob[OF A B p] by simp
qed

text \<open> The diamond of a choice, for a formula whose value at the start point does not depend on
  the outcome (as for every formula that reads only the state): the value before the draw is
  dominated by both branches, so the same mixture holds exactly. \<close>

lemma dfdia_foplus_const:
  assumes fk: "\<And>\<omega> \<omega>'. app_sdl f (k, \<omega>) () = app_sdl f (k, \<omega>') ()"
  shows "app_sdl (SdL_fdia (dfoplus V d p \<alpha> \<beta>) f) (k, \<omega>) () =
    (if V \<omega> \<le> p then app_sdl (SdL_fdia \<alpha> f) (k, d \<omega>) () else app_sdl (SdL_fdia \<beta> f) (k, d \<omega>) ())"
proof -
  have "app_sdl f (k, \<omega>) () \<le> app_sdl (SdL_fdia \<gamma> f) (k, d \<omega>) ()" for \<gamma>
    using sdl_le_app[OF dfdia_ge[of f \<gamma>], of "(k, d \<omega>)" "()"] fk[of \<omega> "d \<omega>"] by simp
  then show ?thesis by (simp add: dfdia_foplus sup_absorb2)
qed

theorem dfdia_foplus_prob:
  assumes fk: "\<And>\<omega> \<omega>'. app_sdl f (k, \<omega>) () = app_sdl f (k, \<omega>') ()"
    and A: "{\<omega>\<in>space M. T (app_sdl (SdL_fdia \<alpha> f) (k, \<omega>) ())} \<in> sets M"
    and B: "{\<omega>\<in>space M. T (app_sdl (SdL_fdia \<beta> f) (k, \<omega>) ())} \<in> sets M"
    and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfoplus U \<delta> p \<alpha> \<beta>) f) (k, \<omega>) ())} =
    ennreal p * emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia \<alpha> f) (k, \<omega>) ())} +
    ennreal (1 - p) * emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia \<beta> f) (k, \<omega>) ())}"
proof -
  have "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfoplus U \<delta> p \<alpha> \<beta>) f) (k, \<omega>) ())} =
      {\<omega>\<in>space M. if U \<omega> \<le> p then \<delta> \<omega> \<in> {\<omega>\<in>space M. T (app_sdl (SdL_fdia \<alpha> f) (k, \<omega>) ())}
         else \<delta> \<omega> \<in> {\<omega>\<in>space M. T (app_sdl (SdL_fdia \<beta> f) (k, \<omega>) ())}}"
    using measurable_space[OF \<delta>_measurable] by (auto simp: dfdia_foplus_const[OF fk])
  then show ?thesis using draw_choice_prob[OF A B p] by simp
qed

text \<open> A choice followed by a continuation (@{thm [source] dfoplus_seq}). \<close>

corollary dfdia_foplus_seq_prob:
  assumes fk: "\<And>\<omega> \<omega>'. app_sdl f (k, \<omega>) () = app_sdl f (k, \<omega>') ()"
    and A: "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (\<alpha> ; \<gamma>) f) (k, \<omega>) ())} \<in> sets M"
    and B: "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (\<beta> ; \<gamma>) f) (k, \<omega>) ())} \<in> sets M"
    and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfoplus U \<delta> p \<alpha> \<beta> ; \<gamma>) f) (k, \<omega>) ())} =
    ennreal p * emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (\<alpha> ; \<gamma>) f) (k, \<omega>) ())} +
    ennreal (1 - p) * emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (\<beta> ; \<gamma>) f) (k, \<omega>) ())}"
  unfolding dfoplus_seq by (rule dfdia_foplus_prob[OF fk A B p])

corollary dfend_foplus_seq_prob:
  assumes A: "{\<omega>\<in>space M. T (app_sdl (dfend (\<alpha> ; \<gamma>) f) (k, \<omega>) ())} \<in> sets M"
    and B: "{\<omega>\<in>space M. T (app_sdl (dfend (\<beta> ; \<gamma>) f) (k, \<omega>) ())} \<in> sets M"
    and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (dfoplus U \<delta> p \<alpha> \<beta> ; \<gamma>) f) (k, \<omega>) ())} =
    ennreal p * emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (\<alpha> ; \<gamma>) f) (k, \<omega>) ())} +
    ennreal (1 - p) * emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (\<beta> ; \<gamma>) f) (k, \<omega>) ())}"
  unfolding dfoplus_seq by (rule dfend_foplus_prob[OF A B p])

text \<open> Box forms, by duality (@{thm [source] dfbox_dual}, @{thm [source] dfend_box_dual}). \<close>

theorem dfbox_foplus_prob:
  assumes fk: "\<And>\<omega> \<omega>'. app_sdl f (k, \<omega>) () = app_sdl f (k, \<omega>') ()"
    and A: "{\<omega>\<in>space M. T (app_sdl (dfbox \<alpha> f) (k, \<omega>) ())} \<in> sets M"
    and B: "{\<omega>\<in>space M. T (app_sdl (dfbox \<beta> f) (k, \<omega>) ())} \<in> sets M"
    and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (dfbox (dfoplus U \<delta> p \<alpha> \<beta>) f) (k, \<omega>) ())} =
    ennreal p * emeasure M {\<omega>\<in>space M. T (app_sdl (dfbox \<alpha> f) (k, \<omega>) ())} +
    ennreal (1 - p) * emeasure M {\<omega>\<in>space M. T (app_sdl (dfbox \<beta> f) (k, \<omega>) ())}"
proof -
  have b: "app_sdl (dfbox \<gamma> f) z () = - app_sdl (SdL_fdia \<gamma> (- f)) z ()" for \<gamma> z
    by (simp add: dfbox_dual uminus_app)
  have fk': "app_sdl (- f) (k, \<omega>) () = app_sdl (- f) (k, \<omega>') ()" for \<omega> \<omega>'
    using fk[of \<omega> \<omega>'] by (simp add: uminus_app)
  show ?thesis
    using dfdia_foplus_prob[OF fk', where T="\<lambda>v. T (- v)" and \<alpha>=\<alpha> and \<beta>=\<beta>] A B p by (simp add: b)
qed

theorem dfend_box_foplus_prob:
  assumes A: "{\<omega>\<in>space M. T (app_sdl (dfend_box \<alpha> f) (k, \<omega>) ())} \<in> sets M"
    and B: "{\<omega>\<in>space M. T (app_sdl (dfend_box \<beta> f) (k, \<omega>) ())} \<in> sets M"
    and p: "0 \<le> p" "p \<le> 1"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (dfend_box (dfoplus U \<delta> p \<alpha> \<beta>) f) (k, \<omega>) ())} =
    ennreal p * emeasure M {\<omega>\<in>space M. T (app_sdl (dfend_box \<alpha> f) (k, \<omega>) ())} +
    ennreal (1 - p) * emeasure M {\<omega>\<in>space M. T (app_sdl (dfend_box \<beta> f) (k, \<omega>) ())}"
proof -
  have b: "app_sdl (dfend_box \<gamma> f) z () = - app_sdl (dfend \<gamma> (- f)) z ()" for \<gamma> z
    by (simp add: dfend_box_dual uminus_app)
  show ?thesis
    using dfend_foplus_prob[where T="\<lambda>v. T (- v)" and f="- f" and \<alpha>=\<alpha> and \<beta>=\<beta>] A B p by (simp add: b)
qed

text \<open> Random assignment in integral form (the restatement of @{text distr} for fresh programs
  that SOUNDNESS.md, entry 31 left open): a random assignment @{text "l := X(U)"} is the uniform
  average over u in [0, 1] of the deterministic assignments @{text "l := X u"}, both for the end
  modality and, for formulas whose value at the start point does not read the outcome, for the
  diamond. The assignment consumes the draw, and the continuation runs in the remaining outcome,
  independent of the draw. \<close>

theorem dfrand_assign_end_distr:
  assumes D: "{z \<in> space (borel \<Otimes>\<^sub>M M). T (app_sdl (dfend (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X (fst z)))) f) (k, snd z) ())}
      \<in> sets (borel \<Otimes>\<^sub>M M)"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (dfrand_assign U \<delta> l X) f) (k, \<omega>) ())} =
    (\<integral>\<^sup>+u. emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X u))) f) (k, \<omega>) ())}
      \<partial>uniform_measure lborel {0..1})"
proof -
  define E where "E = {z \<in> space (borel \<Otimes>\<^sub>M M). T (app_sdl (dfend (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X (fst z)))) f) (k, snd z) ())}"
  have ea: "app_sdl (dfend (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X u))) f) (k, \<omega>) () = app_sdl f (put\<^bsub>l\<^esub> k (X u), \<omega>) ()" for u \<omega>
    by (simp add: dfassign_def dfend_assign)
  have hm: "(\<lambda>(u, \<omega>). indicator E (u, \<omega>) :: ennreal) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
    using D unfolding E_def by (simp add: case_prod_unfold)
  have UdM: "(\<lambda>\<omega>. (U \<omega>, \<delta> \<omega>)) \<in> M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M M" using U_measurable \<delta>_measurable by measurable
  have lhs: "{\<omega>\<in>space M. T (app_sdl (dfend (dfrand_assign U \<delta> l X) f) (k, \<omega>) ())} = (\<lambda>\<omega>. (U \<omega>, \<delta> \<omega>)) -` E \<inter> space M"
    using measurable_space[OF \<delta>_measurable] by (auto simp: E_def ea dfend_frand_assign space_pair_measure)
  have lm: "(\<lambda>\<omega>. (U \<omega>, \<delta> \<omega>)) -` E \<inter> space M \<in> sets M"
    using measurable_sets[OF UdM] D unfolding E_def by blast
  have sec: "{\<omega>\<in>space M. T (app_sdl (dfend (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X u))) f) (k, \<omega>) ())} = Pair u -` E \<inter> space M" for u
    by (auto simp: E_def space_pair_measure)
  have "emeasure M {\<omega>\<in>space M. T (app_sdl (dfend (dfrand_assign U \<delta> l X) f) (k, \<omega>) ())} =
      (\<integral>\<^sup>+\<omega>. indicator E (U \<omega>, \<delta> \<omega>) \<partial>M)"
    unfolding lhs by (subst nn_integral_indicator[OF lm, symmetric]) (auto intro!: nn_integral_cong simp: indicator_def)
  also have "\<dots> = (\<integral>\<^sup>+u. (\<integral>\<^sup>+\<omega>. indicator E (u, \<omega>) \<partial>M) \<partial>uniform_measure lborel {0..1})"
    using draw_nn_integral[OF hm] by simp
  also have "\<dots> = (\<integral>\<^sup>+u. emeasure M (Pair u -` E \<inter> space M) \<partial>uniform_measure lborel {0..1})"
  proof (rule nn_integral_cong)
    fix u
    have s: "Pair u -` E \<inter> space M \<in> sets M"
      using sets_Pair1[OF D[folded E_def]] by (simp add: Int_absorb2 sets.sets_into_space)
    show "(\<integral>\<^sup>+\<omega>. indicator E (u, \<omega>) \<partial>M) = emeasure M (Pair u -` E \<inter> space M)"
      by (subst nn_integral_indicator[OF s, symmetric]) (auto intro!: nn_integral_cong simp: indicator_def)
  qed
  finally show ?thesis by (simp add: sec)
qed

theorem dfrand_assign_distr:
  assumes fk: "\<And>\<omega> \<omega>'. app_sdl f (k, \<omega>) () = app_sdl f (k, \<omega>') ()"
    and D: "{z \<in> space (borel \<Otimes>\<^sub>M M). T (app_sdl (SdL_fdia (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X (fst z)))) f) (k, snd z) ())}
      \<in> sets (borel \<Otimes>\<^sub>M M)"
  shows "emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfrand_assign U \<delta> l X) f) (k, \<omega>) ())} =
    (\<integral>\<^sup>+u. emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X u))) f) (k, \<omega>) ())}
      \<partial>uniform_measure lborel {0..1})"
proof -
  define E where "E = {z \<in> space (borel \<Otimes>\<^sub>M M). T (app_sdl (SdL_fdia (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X (fst z)))) f) (k, snd z) ())}"
  have ea: "app_sdl (SdL_fdia (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X u))) f) (k, \<omega>) () =
      sup (app_sdl f (k, \<omega>) ()) (app_sdl f (put\<^bsub>l\<^esub> k (X u), \<omega>) ())" for u \<omega>
    by (simp add: dfassign_def assign)
  have hm: "(\<lambda>(u, \<omega>). indicator E (u, \<omega>) :: ennreal) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
    using D unfolding E_def by (simp add: case_prod_unfold)
  have UdM: "(\<lambda>\<omega>. (U \<omega>, \<delta> \<omega>)) \<in> M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M M" using U_measurable \<delta>_measurable by measurable
  have lhs: "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfrand_assign U \<delta> l X) f) (k, \<omega>) ())} = (\<lambda>\<omega>. (U \<omega>, \<delta> \<omega>)) -` E \<inter> space M"
    using measurable_space[OF \<delta>_measurable] fk
    by (auto simp: E_def ea dfdia_frand_assign space_pair_measure) (metis fk)+
  have lm: "(\<lambda>\<omega>. (U \<omega>, \<delta> \<omega>)) -` E \<inter> space M \<in> sets M"
    using measurable_sets[OF UdM] D unfolding E_def by blast
  have sec: "{\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfassign (\<lambda>k. put\<^bsub>l\<^esub> k (X u))) f) (k, \<omega>) ())} = Pair u -` E \<inter> space M" for u
    by (auto simp: E_def space_pair_measure)
  have "emeasure M {\<omega>\<in>space M. T (app_sdl (SdL_fdia (dfrand_assign U \<delta> l X) f) (k, \<omega>) ())} =
      (\<integral>\<^sup>+\<omega>. indicator E (U \<omega>, \<delta> \<omega>) \<partial>M)"
    unfolding lhs by (subst nn_integral_indicator[OF lm, symmetric]) (auto intro!: nn_integral_cong simp: indicator_def)
  also have "\<dots> = (\<integral>\<^sup>+u. (\<integral>\<^sup>+\<omega>. indicator E (u, \<omega>) \<partial>M) \<partial>uniform_measure lborel {0..1})"
    using draw_nn_integral[OF hm] by simp
  also have "\<dots> = (\<integral>\<^sup>+u. emeasure M (Pair u -` E \<inter> space M) \<partial>uniform_measure lborel {0..1})"
  proof (rule nn_integral_cong)
    fix u
    have s: "Pair u -` E \<inter> space M \<in> sets M"
      using sets_Pair1[OF D[folded E_def]] by (simp add: Int_absorb2 sets.sets_into_space)
    show "(\<integral>\<^sup>+\<omega>. indicator E (u, \<omega>) \<partial>M) = emeasure M (Pair u -` E \<inter> space M)"
      by (subst nn_integral_indicator[OF s, symmetric]) (auto intro!: nn_integral_cong simp: indicator_def)
  qed
  finally show ?thesis by (simp add: sec)
qed

end


subsection \<open> The scale function of a one-dimensional SDE with linear drift \<close>

text \<open> For @{text "dX = (X - d) dt + \<sigma> dW"} the scale function is
  @{term "scale_fn a d \<sigma> x"}, the integral of @{term "scale_dens d \<sigma>"} from @{term a} to
  @{term x}. Its generator vanishes, so it is a certificate for the differential rule, and the
  resulting bound is the exact exit probability of the diffusion. It is 0 below @{term a},
  continuous, non-decreasing, strictly positive above @{term a}, and twice continuously
  differentiable above @{term a}. \<close>

definition scale_dens :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
"scale_dens d \<sigma> y = exp (- ((y - d)\<^sup>2 / \<sigma>\<^sup>2))"

definition scale_fn :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real" where
"scale_fn a d \<sigma> x = integral {a..x} (scale_dens d \<sigma>)"

lemma scale_dens_pos: "0 < scale_dens d \<sigma> y"
  by (simp add: scale_dens_def)

lemma continuous_on_scale_dens: "continuous_on A (scale_dens d \<sigma>)"
  unfolding scale_dens_def divide_inverse by (intro continuous_intros)

lemma scale_dens_deriv:
  "(scale_dens d \<sigma> has_real_derivative (- (2 * (y - d) / \<sigma>\<^sup>2) * scale_dens d \<sigma> y)) (at y)"
  unfolding scale_dens_def divide_inverse
  by (auto intro!: derivative_eq_intros simp: power2_eq_square algebra_simps)

lemma scale_fn_le: "x \<le> a \<Longrightarrow> scale_fn a d \<sigma> x = 0"
  by (cases "x = a") (simp_all add: scale_fn_def)

lemma scale_fn_deriv:
  assumes "a < x"
  shows "(scale_fn a d \<sigma> has_real_derivative scale_dens d \<sigma> x) (at x)"
proof -
  have "(scale_fn a d \<sigma> has_real_derivative scale_dens d \<sigma> x) (at x within {a..x + 1})"
    unfolding scale_fn_def
    by (rule integral_has_real_derivative[OF continuous_on_scale_dens]) (use assms in auto)
  moreover have "at x within {a..x + 1} = at x"
    by (rule at_within_interior) (use assms in simp)
  ultimately show ?thesis by simp
qed

lemma scale_fn_cont_ge: "continuous_on {a..} (scale_fn a d \<sigma>)"
  unfolding continuous_on_eq_continuous_within
proof
  fix x assume x: "x \<in> {a..}"
  have "continuous_on {a..x + 1} (scale_fn a d \<sigma>)"
    unfolding scale_fn_def
    by (rule indefinite_integral_continuous_1) (rule integrable_continuous_interval[OF continuous_on_scale_dens])
  then have "continuous (at x within {a..x + 1}) (scale_fn a d \<sigma>)"
    using x by (simp add: continuous_on_eq_continuous_within)
  moreover have "at x within {a..} = at x within {a..x + 1}"
    by (rule at_within_nhd[of _ "{..<x + 1}"]) auto
  ultimately show "continuous (at x within {a..}) (scale_fn a d \<sigma>)" by (simp add: continuous_within)
qed

lemma scale_fn_cont: "continuous_on UNIV (scale_fn a d \<sigma>)"
proof -
  have e: "scale_fn a d \<sigma> = (\<lambda>x. scale_fn a d \<sigma> (max a x))"
    by (auto simp: fun_eq_iff max_def scale_fn_le)
  have "continuous_on UNIV (\<lambda>x. scale_fn a d \<sigma> (max a x))"
    by (rule continuous_on_compose2[OF scale_fn_cont_ge]) (auto intro: continuous_intros)
  then show ?thesis by (subst e)
qed

lemma scale_fn_mono: "x \<le> y \<Longrightarrow> scale_fn a d \<sigma> x \<le> scale_fn a d \<sigma> y"
proof -
  have inc: "scale_fn a d \<sigma> u \<le> scale_fn a d \<sigma> v" if "a \<le> u" "u \<le> v" for u v
  proof (rule DERIV_nonneg_imp_increasing_open[OF that(2)])
    show "\<exists>y. (scale_fn a d \<sigma> has_real_derivative y) (at x) \<and> 0 \<le> y" if "u < x" "x < v" for x
      using scale_fn_deriv[of a x d \<sigma>] that \<open>a \<le> u\<close> scale_dens_pos[of d \<sigma> x] by (intro exI conjI) auto
    show "continuous_on {u..v} (scale_fn a d \<sigma>)"
      by (rule continuous_on_subset[OF scale_fn_cont]) simp
  qed
  assume xy: "x \<le> y"
  show ?thesis
  proof (cases "a \<le> x")
    case True then show ?thesis using inc xy by blast
  next
    case False
    then have "scale_fn a d \<sigma> x = 0" by (simp add: scale_fn_le)
    moreover have "0 \<le> scale_fn a d \<sigma> y"
      using inc[of a y] by (cases "a \<le> y") (simp_all add: scale_fn_le)
    ultimately show ?thesis by simp
  qed
qed

lemma scale_fn_nonneg: "0 \<le> scale_fn a d \<sigma> x"
  using scale_fn_mono[of a "max a x" a d \<sigma>] scale_fn_mono[of x "max a x" a d \<sigma>]
  by (cases "a \<le> x") (simp_all add: scale_fn_le max_def)

lemma scale_fn_pos:
  assumes "a < x"
  shows "0 < scale_fn a d \<sigma> x"
proof -
  have "scale_fn a d \<sigma> a < scale_fn a d \<sigma> x"
  proof (rule DERIV_pos_imp_increasing_open[OF assms])
    show "\<exists>y. (scale_fn a d \<sigma> has_real_derivative y) (at z) \<and> 0 < y" if "a < z" "z < x" for z
      using scale_fn_deriv[OF that(1)] scale_dens_pos by blast
    show "continuous_on {a..x} (scale_fn a d \<sigma>)" by (rule continuous_on_subset[OF scale_fn_cont]) simp
  qed
  then show ?thesis by (simp add: scale_fn_le)
qed

lemma scale_fn_c2:
  "ito_c2_on {a<..} (scale_fn a d \<sigma>) (scale_dens d \<sigma>) (\<lambda>y. - (2 * (y - d) / \<sigma>\<^sup>2) * scale_dens d \<sigma> y)"
  unfolding ito_c2_on_def
proof (intro conjI ballI)
  fix x assume "x \<in> {a<..}"
  then show "(scale_fn a d \<sigma> has_real_derivative scale_dens d \<sigma> x) (at x)"
    "(scale_dens d \<sigma> has_real_derivative - (2 * (x - d) / \<sigma>\<^sup>2) * scale_dens d \<sigma> x) (at x)"
    by (simp add: scale_fn_deriv) (rule scale_dens_deriv)
next
  show "continuous_on {a<..} (\<lambda>y. - (2 * (y - d) / \<sigma>\<^sup>2) * scale_dens d \<sigma> y)"
    unfolding divide_inverse by (intro continuous_intros continuous_on_scale_dens)
qed

text \<open> The generator of @{text "dX = (X - d) dt + \<sigma> dW"} vanishes on the scale function. \<close>

lemma scale_fn_generator:
  assumes "\<sigma> \<noteq> 0"
  shows "ito_generator (\<lambda>y. y - d) (\<lambda>_. \<sigma>) (scale_dens d \<sigma>) (\<lambda>y. - (2 * (y - d) / \<sigma>\<^sup>2) * scale_dens d \<sigma> y) y = 0"
  using assms by (simp add: ito_generator_def field_simps power2_eq_square)


subsection \<open> An SDE ends on the frontier of its domain \<close>

context sdl_brownian
begin

text \<open> The reference run ends (at a finite exit time with a left limit) on the frontier of the
  slice, for every outcome; the run actually used agrees with it almost surely
  (@{thm [source] SDE_ae_ref}). \<close>

lemma SDE_ref_end_frontier:
  assumes ok: "sde_ok x b \<sigma> H k" and fin: "SHP_time (SDE_ref x b \<sigma> H) k \<omega> \<noteq> \<infinity>"
    and v: "SHP_process (SDE_ref x b \<sigma> H) k (real_of_ereal (SHP_time (SDE_ref x b \<sigma> H) k \<omega>)) \<omega> = Some v"
  shows "get\<^bsub>x\<^esub> v \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
proof -
  let ?P = "sde_path x b \<sigma> H k" and ?E = "sde_exit x b \<sigma> H k"
  have props: "sde_sol_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (get\<^bsub>x\<^esub> k) ?P ?E" by (rule sde_ok_props[OF ok])
  have vwb: "vwb_lens x" using ok by (simp add: sde_ok_def)
  have Efin: "?E \<omega> < \<infinity>" using fin ok by (simp add: SHP_time_SDE_ref less_top)
  define t where "t = enn2real (?E \<omega>)"
  have tE: "real_of_ereal (SHP_time (SDE_ref x b \<sigma> H) k \<omega>) = t"
    using ok unfolding SHP_time_SDE_ref t_def enn2real_def by simp
  have reach: "sde_reach ?P ?E t \<omega>" and veq: "v = put\<^bsub>x\<^esub> k (?P t \<omega>)"
    using v ok unfolding tE by (simp_all add: SHP_process_SDE_ref split: if_splits)
  have et: "ennreal t = ?E \<omega>" using Efin by (simp add: t_def less_top[symmetric])
  have lim: "((\<lambda>s. ?P s \<omega>) \<longlongrightarrow> ?P t \<omega>) (at_left t)"
    using reach et by (auto simp: sde_reach_def)
  have "?P (enn2real (?E \<omega>)) \<omega> = ?P t \<omega> \<and> ?P t \<omega> \<in> frontier {v. H (put\<^bsub>x\<^esub> k v)}"
    using props Efin lim unfolding sde_sol_props_def t_def by blast
  then show ?thesis using veq vwb by simp
qed

lemma SDE_end_frontier:
  assumes ok: "sde_ok x b \<sigma> H k"
  shows "AE \<omega> in M. \<forall>v. SHP_time (SDE1_time x b \<sigma> H) k \<omega> \<noteq> \<infinity> \<longrightarrow>
     SHP_process (SDE1_time x b \<sigma> H) k (real_of_ereal (SHP_time (SDE1_time x b \<sigma> H) k \<omega>)) \<omega> = Some v \<longrightarrow>
     get\<^bsub>x\<^esub> v \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
  using SDE_md_end_frontier[OF sde_ok_md_real[THEN iffD2, OF ok]] by simp

end

subsection \<open> The fresh SDE: end state, and a fresh end from every state \<close>

context sdl_fresh
begin

lemma dSDE_fresh_fin:
  assumes x: "vwb_lens x"
  shows "tr_fin (SHP_trace (SDE_fresh1 x b \<sigma> H) (k, \<omega>) ()) = (if SHP_time (SDE1_time x b \<sigma> H) k \<omega> = \<infinity> then None else
     map_option (\<lambda>k'. (k', \<theta> (real_of_ereal (SHP_time (SDE1_time x b \<sigma> H) k \<omega>)) \<omega>))
       (SHP_process (SDE1_time x b \<sigma> H) k (real_of_ereal (SHP_time (SDE1_time x b \<sigma> H) k \<omega>)) \<omega>))"
  unfolding dSDE_fresh_eq dflow_fields_starts[OF SDE_fresh_starts[OF x]]
  by (simp add: SDE_fresh_time_def SHP_process_clocked)

text \<open> Almost surely, the fresh SDE ends (if at all) on the frontier of the slice of its domain. \<close>

lemma dSDE_fresh_end_frontier:
  assumes ok: "sde_ok x b \<sigma> H k"
  shows "AE \<omega> in M. dends (SDE_fresh1 x b \<sigma> H) k \<omega> \<longrightarrow>
    get\<^bsub>x\<^esub> (dend_state (SDE_fresh1 x b \<sigma> H) k \<omega>) \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
proof -
  have x: "vwb_lens x" using ok by (simp add: sde_ok_def)
  show ?thesis
    using SDE_end_frontier[OF ok]
    by eventually_elim (auto simp: dends_def dend_state_def dSDE_fresh_fin[OF x])
qed

text \<open> If the data are not admissible at @{term k}, the fresh SDE stops at once, in @{term k}, and
  consumes nothing. \<close>

lemma dSDE_fresh_not_ok:
  assumes x: "vwb_lens x" and n: "\<not> sde_ok x b \<sigma> H k"
  shows "SHP_trace (SDE_fresh1 x b \<sigma> H) (k, \<omega>) () =
    Trace (\<lambda>j s. if j = 0 then (if s = 0 then Some (k, \<omega>) else None) else None) (\<lambda>_. 0) 0 (Some (k, \<omega>))"
proof -
  have "\<not> sde_ok_md x b (\<lambda>k _. \<sigma> k) H k" using n sde_ok_md_real by metis
  then have ng: "\<not> sde_good_md x b (\<lambda>k _. \<sigma> k) H k \<omega>'" for \<omega>' by (simp add: sde_good_md_def)
  show ?thesis
    unfolding dSDE_fresh_eq dflow_fields_starts[OF SDE_fresh_starts[OF x]]
    using ng by (simp add: SDE_fresh_time_def SHP_process_clocked SHP_process_SDE_md SHP_time_SDE_md sde_T_md_def \<theta>_0 fun_eq_iff
        zero_ereal_def zero_ennreal.rep_eq)
qed

lemma dfresh_end_dSDE_not_ok:
  assumes x: "vwb_lens x" and n: "\<not> sde_ok x b \<sigma> H k" and k: "k \<in> space S"
  shows "dfresh_end (sigma (space M) {}) (SDE_fresh1 x b \<sigma> H) k"
proof -
  define P0 where "P0 = sigma (space M) ({} :: 'a set set)"
  define t where "t = SDE_fresh1 x b \<sigma> H"
  have Mp: "prob_space M" by unfold_locales
  have setsP0: "sets P0 = {{}, space M}" unfolding P0_def by (simp add: sigma_sets_empty_eq)
  have spP0: "space P0 = space M" unfolding P0_def by simp
  have sub: "subalgebra M P0" unfolding subalgebra_def using setsP0 spP0 by auto
  have one: "measure M (space M) = 1" using Mp by (rule prob_space.prob_space)
  note tr = dSDE_fresh_not_ok[OF x n, folded t_def]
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

text \<open> Hence a fresh end from every state of the space (@{thm [source] dfresh_end_dSDE} for admissible
  data). \<close>

lemma dfresh_end_dSDE_all:
  assumes x: "vwb_lens x" and k: "k \<in> space S" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. dfresh_end P (SDE_fresh1 x b \<sigma> H) k"
proof (cases "sde_ok x b \<sigma> H k")
  case True then show ?thesis by (rule dfresh_end_dSDE[OF _ put])
next
  case False then show ?thesis using dfresh_end_dSDE_not_ok[OF x False k] by blast
qed

text \<open> A conditional whose guard reads only the state has a fresh end when both branches do. \<close>

lemma dfresh_end_dcond_state:
  assumes fa: "dfresh_end P \<alpha> k" and fb: "dfresh_end Q \<beta> k"
  shows "\<exists>R. dfresh_end R (SHP_cond (\<lambda>z. B (fst z)) \<alpha> \<beta>) k"
proof (rule dfresh_end_cond[OF fa fb])
  have "{\<omega> \<in> space M. B (fst (k, \<omega>))} = (if B k then space M else {})" by auto
  moreover have "space M \<in> sets P" "space M \<in> sets Q"
    using dfe_sub[OF fa] dfe_sub[OF fb] sets.top[of P] sets.top[of Q] by (auto simp: subalgebra_def)
  ultimately show "{\<omega> \<in> space M. B (fst (k, \<omega>))} \<in> sets P" "{\<omega> \<in> space M. B (fst (k, \<omega>))} \<in> sets Q" by auto
qed

end


text \<open> A level of the diamond transfers along a monotone change of the formula. \<close>

lemma dfdia_level_mono:
  assumes fg: "\<And>v. c < app_sdl f v u \<Longrightarrow> c' \<le> app_sdl g v u" and lt: "c < app_sdl (SdL_fdia \<alpha> f) z u"
  shows "c' \<le> app_sdl (SdL_fdia \<alpha> g) z u"
proof -
  obtain v where v: "v \<in> tr_states (SHP_trace \<alpha> z u)" "c < app_sdl f v u"
    using lt by (auto simp: dfdia_app less_SUP_iff)
  have "c' \<le> app_sdl g v u" by (rule fg[OF v(2)])
  also have "\<dots> \<le> app_sdl (SdL_fdia \<alpha> g) z u" unfolding dfdia_app by (rule SUP_upper[OF v(1)])
  finally show ?thesis .
qed

subsection \<open> The thermostat loop \<close>

declare [[literal_variables]]

text \<open> The measurability of the two coordinates is assumed, as for the fresh example
  (SOUNDNESS.md, entry 32). \<close>

locale thermostat_loop = thermostat_fresh +
  assumes temp_put_meas: "(\<lambda>(k, v). put\<^bsub>temp\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    and temp_get_meas [measurable]: "get\<^bsub>temp\<^esub> \<in> borel_measurable S"
    and state_put_meas: "\<And>v. (\<lambda>k. put\<^bsub>state\<^esub> k v) \<in> S \<rightarrow>\<^sub>M S"
    and state_get_meas: "{k \<in> space S. get\<^bsub>state\<^esub> k = On} \<in> sets S"
begin

text \<open> The loop body, and the first @{term N} iterations of the system. \<close>

definition "dfbody \<equiv> dfupdate_state ; SHP_cond (\<lambda>z. (state = On)\<^sub>e (fst z)) dfOn_SDE dfOff_SDE"

lemma dfsystem_body: "dfsystem = dfassign [temp \<leadsto> 20] ; SHP_star dfbody"
  by (simp add: dfsystem_def dfbody_def)

definition "dfsystem_upto N \<equiv> dfassign [temp \<leadsto> 20] ; SHP_pow N dfbody"

abbreviation "ftemp \<equiv> lift_sdl (SdL_fun (temp)\<^sup>e)"

lemma ftemp_app: "app_sdl ftemp (k, \<omega>) u = ereal (get\<^bsub>temp\<^esub> k)"
  by (simp add: SdL_fun.rep_eq)

lemma subst_state: "[state \<leadsto> v] = (\<lambda>k. put\<^bsub>state\<^esub> k v)"
  by (simp add: fun_eq_iff subst_upd_def subst_id_def)

lemma subst_temp: "[temp \<leadsto> v] = (\<lambda>k. put\<^bsub>temp\<^esub> k v)"
  by (simp add: fun_eq_iff subst_upd_def subst_id_def)

lemma put_temp_meas: "k \<in> space S \<Longrightarrow> put\<^bsub>temp\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  using measurable_compose[OF measurable_Pair1'[of k S borel] temp_put_meas] by (simp add: comp_def)

lemma put_temp_const_meas: "(\<lambda>k. put\<^bsub>temp\<^esub> k v) \<in> S \<rightarrow>\<^sub>M S"
proof -
  have "(\<lambda>k. (k, v)) \<in> S \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel" by (rule measurable_Pair2') simp
  from measurable_compose[OF this temp_put_meas] show ?thesis by simp
qed

lemma put_temp_space: "k \<in> space S \<Longrightarrow> put\<^bsub>temp\<^esub> k v \<in> space S"
  using measurable_space[OF put_temp_meas, of k v] by simp

lemma put_state_space: "k \<in> space S \<Longrightarrow> put\<^bsub>state\<^esub> k v \<in> space S"
  using measurable_space[OF state_put_meas] by blast

subsubsection \<open> The two SDEs \<close>

lemma On_ok: "get\<^bsub>temp\<^esub> k < 25 \<Longrightarrow> sde_ok temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e k"
  unfolding sde_ok_def
  by (auto intro!: sde_coeffs_global[of 1] simp: sde_open_def open_Collect_less continuous_intros)

lemma Off_ok: "20 < get\<^bsub>temp\<^esub> k \<Longrightarrow> sde_ok temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e k"
  unfolding sde_ok_def
  by (auto intro!: sde_coeffs_global[of 1] simp: sde_open_def open_Collect_less continuous_intros)

lemma infdist_meas: "(\<lambda>(k, v). infdist (v :: real) A) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
proof -
  have "(\<lambda>v :: real. infdist v A) \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_onI) (intro continuous_on_infdist continuous_on_id)
  from measurable_compose[OF measurable_snd this] show ?thesis by (simp add: case_prod_unfold)
qed

lemma On_meas: "sde_meas S temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e"
  unfolding sde_meas_def
proof (intro conjI)
  show "(\<lambda>(k, v). put\<^bsub>temp\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule temp_put_meas)
  show "(temp + increase_rate)\<^sub>e \<in> borel_measurable S" by (simp add: expr_defs; measurable)
  show "(0.1)\<^sub>e \<in> borel_measurable S" by (simp add: expr_defs)
  show "{k \<in> space S. (temp < 25)\<^sub>e k} \<in> sets S" by (simp add: expr_defs; measurable)
  show "get\<^bsub>temp\<^esub> \<in> borel_measurable S" by (rule temp_get_meas)
  show "(\<lambda>(k, v). infdist v (- {u. (temp < 25)\<^sub>e (put\<^bsub>temp\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using infdist_meas[of "- {u. u < 25}"] by simp
qed

lemma Off_meas: "sde_meas S temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e"
  unfolding sde_meas_def
proof (intro conjI)
  show "(\<lambda>(k, v). put\<^bsub>temp\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule temp_put_meas)
  show "(temp - decrease_rate)\<^sub>e \<in> borel_measurable S" by (simp add: expr_defs; measurable)
  show "(0.1)\<^sub>e \<in> borel_measurable S" by (simp add: expr_defs)
  show "{k \<in> space S. (temp > 20)\<^sub>e k} \<in> sets S" by (simp add: expr_defs; measurable)
  show "get\<^bsub>temp\<^esub> \<in> borel_measurable S" by (rule temp_get_meas)
  show "(\<lambda>(k, v). infdist v (- {u. (temp > 20)\<^sub>e (put\<^bsub>temp\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using infdist_meas[of "- {u. 20 < u}"] by simp
qed

lemma temp_c2: "sde_c2 temp H (temp)\<^sup>e"
  unfolding sde_c2_def
proof (intro allI impI conjI)
  fix k
  have "ito_c2_on {v. H (put\<^bsub>temp\<^esub> k v)} (\<lambda>v. (temp)\<^sup>e (put\<^bsub>temp\<^esub> k v)) (\<lambda>_. 1) (\<lambda>_. 0)"
    by (simp add: ito_c2_on_def)
  then show "\<exists>f' f''. ito_c2_on {v. H (put\<^bsub>temp\<^esub> k v)} (\<lambda>v. (temp)\<^sup>e (put\<^bsub>temp\<^esub> k v)) f' f''" by blast
  show "continuous_on (closure {v. H (put\<^bsub>temp\<^esub> k v)}) (\<lambda>v. (temp)\<^sup>e (put\<^bsub>temp\<^esub> k v))"
    by (simp add: continuous_on_id)
qed


subsubsection \<open> One iteration, pathwise \<close>

definition "dfupd k = (if get\<^bsub>temp\<^esub> k \<le> 20 then put\<^bsub>state\<^esub> k On else put\<^bsub>state\<^esub> k Off)"

lemma dfupdate_fin: "tr_fin (SHP_trace dfupdate_state (k, \<omega>) ()) = Some (dfupd k, \<omega>)"
  by (simp add: dfupdate_state_def dfupd_def SHP_cond.rep_eq dfassign_def SHP_assign_def fin_ddiscrete subst_state)

lemma dfupdate_dia:
  "app_sdl (SdL_fdia dfupdate_state f) (k, \<omega>) () = sup (app_sdl f (k, \<omega>) ()) (app_sdl f (dfupd k, \<omega>) ())"
  by (simp add: dfupdate_state_def dfupd_def dcond dfassign_def assign subst_state)

lemma dfupd_temp [simp]: "get\<^bsub>temp\<^esub> (dfupd k) = get\<^bsub>temp\<^esub> k"
  by (simp add: dfupd_def)

lemma dfupd_state: "(get\<^bsub>state\<^esub> (dfupd k) = On) \<longleftrightarrow> get\<^bsub>temp\<^esub> k \<le> 20"
  by (simp add: dfupd_def)

lemma dfbody_fin: "tr_fin (SHP_trace dfbody (k, \<omega>) ()) = (if get\<^bsub>temp\<^esub> k \<le> 20
    then tr_fin (SHP_trace dfOn_SDE (dfupd k, \<omega>) ()) else tr_fin (SHP_trace dfOff_SDE (dfupd k, \<omega>) ()))"
  by (simp add: dfbody_def fin_dseq dfupdate_fin SHP_cond.rep_eq dfupd_state)

lemma dfbody_dia: "app_sdl (SdL_fdia dfbody f) (k, \<omega>) () = sup (app_sdl f (k, \<omega>) ()) (if get\<^bsub>temp\<^esub> k \<le> 20
    then app_sdl (SdL_fdia dfOn_SDE f) (dfupd k, \<omega>) () else app_sdl (SdL_fdia dfOff_SDE f) (dfupd k, \<omega>) ())"
proof -
  have le: "app_sdl f (dfupd k, \<omega>) () \<le> app_sdl (SdL_fdia \<gamma> f) (dfupd k, \<omega>) ()" for \<gamma>
    by (rule sdl_le_app[OF dfdia_ge])
  show ?thesis
    using le[of dfOn_SDE] le[of dfOff_SDE]
    by (simp add: dfbody_def seq_eq sup_sdl_app dfupdate_dia dfend_app dfupdate_fin dcond dfupd_state
        max.assoc max.absorb2)
qed

subsubsection \<open> Fresh ends and measurability of the body \<close>

definition "dfmode \<equiv> SHP_cond (\<lambda>z. (state = On)\<^sub>e (fst z)) dfOn_SDE dfOff_SDE"

lemma dfbody_mode: "dfbody = dfupdate_state ; dfmode"
  by (simp add: dfbody_def dfmode_def)

lemma dfresh_end_update: "k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P dfupdate_state k"
  unfolding dfupdate_state_def
  by (rule dfresh_end_dcond_state[where B="\<lambda>k. (temp \<le> 20)\<^sub>e k", OF dfresh_end_assign dfresh_end_assign])
     (simp_all add: subst_state put_state_space)

lemma dfresh_end_mode: "k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P dfmode k"
proof -
  assume k: "k \<in> space S"
  obtain P where P: "dfresh_end P dfOn_SDE k"
    using dfresh_end_dSDE_all[OF _ k put_temp_meas[OF k]] unfolding dfOn_SDE_def by fastforce
  obtain Q where Q: "dfresh_end Q dfOff_SDE k"
    using dfresh_end_dSDE_all[OF _ k put_temp_meas[OF k]] unfolding dfOff_SDE_def by fastforce
  show ?thesis unfolding dfmode_def
    by (rule dfresh_end_dcond_state[where B="\<lambda>k. (state = On)\<^sub>e k", OF P Q])
qed

lemma dfresh_meas_On: "dfresh_meas dfOn_SDE"
  unfolding dfOn_SDE_def SDE_fresh_def
  by (rule dfresh_meas_dclocked[OF SDE_md_starts SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF On_meas]]])

lemma dfresh_meas_Off: "dfresh_meas dfOff_SDE"
  unfolding dfOff_SDE_def SDE_fresh_def
  by (rule dfresh_meas_dclocked[OF SDE_md_starts SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF Off_meas]]])

lemma dfresh_meas_mode: "dfresh_meas dfmode"
  unfolding dfmode_def
proof (rule dfresh_meas_cond[OF _ dfresh_meas_On dfresh_meas_Off])
  have "{z \<in> space (S \<Otimes>\<^sub>M M). (state = On)\<^sub>e (fst z)} = fst -` {k \<in> space S. get\<^bsub>state\<^esub> k = On} \<inter> space (S \<Otimes>\<^sub>M M)"
    by (auto simp: space_pair_measure)
  then show "{z \<in> space (S \<Otimes>\<^sub>M M). (state = On)\<^sub>e (fst z)} \<in> sets (S \<Otimes>\<^sub>M M)"
    using measurable_sets[OF measurable_fst state_get_meas] by simp
qed

lemma dfresh_meas_update: "dfresh_meas dfupdate_state"
  unfolding dfupdate_state_def
proof (rule dfresh_meas_cond)
  show "{z \<in> space (S \<Otimes>\<^sub>M M). (temp \<le> 20)\<^sub>e (fst z)} \<in> sets (S \<Otimes>\<^sub>M M)"
    by (simp add: expr_defs; measurable)
  show "dfresh_meas (dfassign [state \<leadsto> On])" "dfresh_meas (dfassign [state \<leadsto> Off])"
    by (simp_all add: subst_state dfresh_meas_assign state_put_meas)
qed

lemma dfresh_meas_body: "dfresh_meas dfbody"
  unfolding dfbody_mode by (rule dfresh_meas_seq[OF dfresh_meas_update dfresh_meas_mode])

lemma dfresh_end_body: "k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P dfbody k"
proof -
  assume k: "k \<in> space S"
  obtain P where P: "dfresh_end P dfupdate_state k" using dfresh_end_update[OF k] by blast
  define Q where "Q k' = (SOME P. dfresh_end P dfmode k')" for k'
  have Q: "dfresh_end (Q k') dfmode k'" if "k' \<in> space S" for k'
    using dfresh_end_mode[OF that] unfolding Q_def by (rule someI_ex)
  show ?thesis unfolding dfbody_mode
    using dfresh_end_seq[OF P Q dfresh_meas_pos[OF dfresh_meas_mode]] by blast
qed

lemma ftemp_meas: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) ftemp"
proof -
  have eq: "app_sdl ftemp z u = ereal (get\<^bsub>temp\<^esub> (fst z))" for z u
    by (cases z) (simp add: SdL_fun.rep_eq)
  show ?thesis
    unfolding sdl_space.sdl_measurable_def[OF sdl_space_unit] by (simp add: case_prod_unfold eq) measurable
qed

lemma dshp_rcont_body: "shp_rcont dfbody ftemp"
  unfolding dfbody_def dfupdate_state_def dfassign_def dfOn_SDE_def dfOff_SDE_def
  by (intro dshp_rcont_seq dshp_rcont_cond dshp_rcont_assign dshp_rcont_dSDE_fresh temp_c2) simp_all

lemma body_event_sets:
  "{z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia dfbody ftemp) z ()} \<in> sets (S \<Otimes>\<^sub>M M)"
proof -
  have m: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (SdL_fdia dfbody ftemp)"
    by (rule sdl_space.dfdia_sdl_measurable[OF sdl_space_unit dfresh_meas_body[unfolded dfresh_meas_def]
          ftemp_meas dshp_rcont_body])
  have "(\<lambda>z. app_sdl (SdL_fdia dfbody ftemp) z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using sdl_space.sdl_measurable_comp[OF sdl_space_unit m, of "\<lambda>z. z" "S \<Otimes>\<^sub>M M" "\<lambda>_. ()"] by simp
  then show ?thesis by measurable
qed


subsubsection \<open> The per-phase bound for the cooling phase \<close>

abbreviation "sOff \<equiv> scale_fn 20 decrease_rate 0.1"

lemma lift_fun_meas:
  assumes "\<phi> \<in> borel_measurable S"
  shows "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (lift_sdl (SdL_fun \<phi>))"
proof -
  have eq: "app_sdl (lift_sdl (SdL_fun \<phi>)) z u = ereal (\<phi> (fst z))" for z u
    by (cases z) (simp add: SdL_fun.rep_eq)
  show ?thesis
    unfolding sdl_space.sdl_measurable_def[OF sdl_space_unit] using assms by (simp add: case_prod_unfold eq) measurable
qed

lemma Off_scale_c2: "sde_c2 temp (temp > 20)\<^sub>e (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))"
  unfolding sde_c2_def
  apply (simp add: greaterThan_def[symmetric])
  using scale_fn_c2[of 20 decrease_rate "0.1"] continuous_on_subset[OF scale_fn_cont] by blast

lemma Off_scale_gen:
  "(temp > 20)\<^sub>e \<longrightarrow>\<^sub>S L temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl ((temp > 20)\<^sub>e \<longrightarrow>\<^sub>S L temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) k \<omega>
      \<le> app_sdl 0 k \<omega>"
  proof (cases "20 < get\<^bsub>temp\<^esub> k")
    case True
    have "app_sdl (L temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))))
        (put\<^bsub>temp\<^esub> k (get\<^bsub>temp\<^esub> k)) \<omega> =
      ereal (ito_generator (\<lambda>u. (temp - decrease_rate)\<^sub>e (put\<^bsub>temp\<^esub> k u)) (\<lambda>u. (0.1)\<^sub>e (put\<^bsub>temp\<^esub> k u))
        (scale_dens decrease_rate 0.1) (\<lambda>y. - (2 * (y - decrease_rate) / 0.1\<^sup>2) * scale_dens decrease_rate 0.1 y)
        (get\<^bsub>temp\<^esub> k))"
      by (rule L_SdL_fun_slice[where H="(temp > 20)\<^sub>e"])
        (use True scale_fn_c2[of 20 decrease_rate "0.1"] in
          \<open>simp_all add: sde_open_def open_Collect_less continuous_intros greaterThan_def\<close>)
    also have "\<dots> = 0" using scale_fn_generator[of "0.1" decrease_rate] by simp
    finally show ?thesis
      using True by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
qed

text \<open> From a state with temperature at most 25, the cooling phase takes the temperature above
  @{term "c > 25"} with probability at most @{text "sOff 25 / sOff c"}: the differential rule
  (@{thm [source] dfresh_diff}) with the scale function as certificate. \<close>

lemma Off_step:
  assumes k: "k \<in> space S" and t: "get\<^bsub>temp\<^esub> k \<le> 25" and c: "25 < c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia dfOff_SDE ftemp) (k, \<omega>) ()}
    \<le> ennreal (sOff 25 / sOff c)"
proof -
  let ?\<phi> = "\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)"
  let ?g = "lift_sdl (SdL_fun ?\<phi>)"
  have sc: "0 < sOff c" using c by (intro scale_fn_pos) simp
  have \<phi>m: "?\<phi> \<in> borel_measurable S"
    using measurable_compose[OF temp_get_meas borel_measurable_continuous_onI[OF scale_fn_cont]]
    by (simp add: comp_def)
  have nn: "\<And>s. 0 \<le> ?\<phi> s" by (rule scale_fn_nonneg)
  have fe: "dfresh_end (sigma (space M) {}) (dfassign id) k" by (rule dfresh_end_assign) (simp_all add: k)
  have pre: "app_sdl (SdL_fdia (dfassign id) ?g) (k, \<omega>) () \<le> ereal (sOff c * (sOff 25 / sOff c))" for \<omega>
    using sc scale_fn_mono[OF t] by (simp add: dfassign_def assign SdL_fun.rep_eq)
  have P: "\<P>(\<omega> in M. ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOff_SDE) ?g) (k, \<omega>) ())
      \<le> sOff 25 / sOff c"
    unfolding dfOff_SDE_def
    by (rule dfresh_diff[OF _ Off_scale_c2 Off_meas \<phi>m nn Off_scale_gen sc fe pre]) simp
  have E': "{\<omega>\<in>space M. ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOff_SDE) ?g) (k, \<omega>) ()} \<in> sets M"
    by (rule dfresh_dfdia_sets[OF dfresh_meas_seq[OF dfresh_meas_assign dfresh_meas_Off] lift_fun_meas[OF \<phi>m] _ k])
      (simp_all add: dfassign_def dfOff_SDE_def dshp_rcont_seq dshp_rcont_assign dshp_rcont_dSDE_fresh[OF _ Off_scale_c2])
  have incl: "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia dfOff_SDE ftemp) (k, \<omega>) ()}
      \<subseteq> {\<omega>\<in>space M. ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOff_SDE) ?g) (k, \<omega>) ()}"
  proof safe
    fix \<omega> assume \<omega>: "\<omega> \<in> space M" and lt: "ereal c < app_sdl (SdL_fdia dfOff_SDE ftemp) (k, \<omega>) ()"
    have "ereal (sOff c) \<le> app_sdl (SdL_fdia dfOff_SDE ?g) (k, \<omega>) ()"
    proof (rule dfdia_level_mono[OF _ lt])
      fix v assume "ereal c < app_sdl ftemp v ()"
      then show "ereal (sOff c) \<le> app_sdl ?g v ()"
        by (cases v) (simp add: SdL_fun.rep_eq scale_fn_mono)
    qed
    also have "\<dots> \<le> app_sdl (SdL_fdia (dfassign id ; dfOff_SDE) ?g) (k, \<omega>) ()"
      by (simp add: seq_eq sup_sdl_app dfassign_def dfend_assign)
    finally show "ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOff_SDE) ?g) (k, \<omega>) ()" .
  qed
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  show ?thesis
    by (rule order_trans[OF emeasure_mono[OF incl E']])
      (simp only: finite_measure.emeasure_eq_measure[OF fm] ennreal_leI[OF P])
qed

subsubsection \<open> The alternation invariant and the per-iteration bounds \<close>

definition "Iloop n = (if even n then {k \<in> space S. get\<^bsub>temp\<^esub> k \<le> 20}
  else {k \<in> space S. 20 < get\<^bsub>temp\<^esub> k \<and> get\<^bsub>temp\<^esub> k \<le> 25})"

lemma Iloop_sets: "Iloop n \<in> sets S"
  unfolding Iloop_def by (simp; measurable)

lemma Iloop_space: "k \<in> Iloop n \<Longrightarrow> k \<in> space S"
  by (simp add: Iloop_def split: if_splits)

lemma dfupd_space: "k \<in> space S \<Longrightarrow> dfupd k \<in> space S"
  by (simp add: dfupd_def put_state_space)

lemma dfbody_ends: "dends dfbody k \<omega> = (if get\<^bsub>temp\<^esub> k \<le> 20 then dends dfOn_SDE (dfupd k) \<omega> else dends dfOff_SDE (dfupd k) \<omega>)"
  and dfbody_end_state: "dend_state dfbody k \<omega> = (if get\<^bsub>temp\<^esub> k \<le> 20
    then dend_state dfOn_SDE (dfupd k) \<omega> else dend_state dfOff_SDE (dfupd k) \<omega>)"
  by (simp_all add: dends_def dend_state_def dfbody_fin)

text \<open> Heating ends at 25 and cooling at 20 (almost surely), so the phases alternate. \<close>

lemma Iloop_step:
  assumes k: "k \<in> Iloop n"
  shows "AE \<omega> in M. dends dfbody k \<omega> \<longrightarrow> dend_state dfbody k \<omega> \<in> Iloop (Suc n)"
proof -
  have kS: "k \<in> space S" using k by (rule Iloop_space)
  have uS: "dfupd k \<in> space S" using kS by (rule dfupd_space)
  show ?thesis
  proof (cases "even n")
    case True
    then have t: "get\<^bsub>temp\<^esub> k \<le> 20" using k by (simp add: Iloop_def)
    have ok: "sde_ok temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e (dfupd k)"
      using t by (intro On_ok) simp
    obtain P where P: "dfresh_end P dfOn_SDE (dfupd k)"
      using dfresh_end_dSDE_all[OF _ uS put_temp_meas[OF uS]] unfolding dfOn_SDE_def by fastforce
    show ?thesis
      using dSDE_fresh_end_frontier[OF ok] AE_space
    proof eventually_elim
      case (elim \<omega>)
      show ?case
      proof
        assume e: "dends dfbody k \<omega>"
        then have e': "dends dfOn_SDE (dfupd k) \<omega>" using t by (simp add: dfbody_ends)
        have "get\<^bsub>temp\<^esub> (dend_state dfOn_SDE (dfupd k) \<omega>) = 25"
          using elim e' by (simp add: dfOn_SDE_def frontier_real_lessThan lessThan_def[symmetric])
        moreover have "dend_state dfOn_SDE (dfupd k) \<omega> \<in> space S"
          using dfresh_end_state_space[OF P _ e'] elim by simp
        ultimately show "dend_state dfbody k \<omega> \<in> Iloop (Suc n)"
          using t True by (simp add: dfbody_end_state Iloop_def)
      qed
    qed
  next
    case False
    then have t: "20 < get\<^bsub>temp\<^esub> k" using k by (simp add: Iloop_def)
    have ok: "sde_ok temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e (dfupd k)"
      using t by (intro Off_ok) simp
    obtain P where P: "dfresh_end P dfOff_SDE (dfupd k)"
      using dfresh_end_dSDE_all[OF _ uS put_temp_meas[OF uS]] unfolding dfOff_SDE_def by fastforce
    show ?thesis
      using dSDE_fresh_end_frontier[OF ok] AE_space
    proof eventually_elim
      case (elim \<omega>)
      show ?case
      proof
        assume e: "dends dfbody k \<omega>"
        then have e': "dends dfOff_SDE (dfupd k) \<omega>" using t by (simp add: dfbody_ends)
        have "get\<^bsub>temp\<^esub> (dend_state dfOff_SDE (dfupd k) \<omega>) = 20"
          using elim e' by (simp add: dfOff_SDE_def frontier_real_greaterThan greaterThan_def[symmetric])
        moreover have "dend_state dfOff_SDE (dfupd k) \<omega> \<in> space S"
          using dfresh_end_state_space[OF P _ e'] elim by simp
        ultimately show "dend_state dfbody k \<omega> \<in> Iloop (Suc n)"
          using t False by (simp add: dfbody_end_state Iloop_def)
      qed
    qed
  qed
qed

definition "qloop c n = (if even n then 0 else ennreal (sOff 25 / sOff c))"

lemma Iloop_bound:
  assumes k: "k \<in> Iloop n" and c: "25 < c"
  shows "emeasure M (Pair k -` {z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia dfbody ftemp) z ()} \<inter> space M)
    \<le> qloop c n"
proof -
  have kS: "k \<in> space S" using k by (rule Iloop_space)
  have sec: "Pair k -` {z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia dfbody ftemp) z ()} \<inter> space M
      = {\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia dfbody ftemp) (k, \<omega>) ()}"
    using kS by (auto simp: space_pair_measure)
  show ?thesis
  proof (cases "even n")
    case True
    then have t: "get\<^bsub>temp\<^esub> k \<le> 20" using k by (simp add: Iloop_def)
    have "app_sdl (SdL_fdia dfbody ftemp) (k, \<omega>) () \<le> ereal c" for \<omega>
    proof -
      have "app_sdl (SdL_fdia dfOn_SDE ftemp) (dfupd k, \<omega>) () \<le> 25"
        by (rule dfOn_SDE_temp_bound) (use t in simp)
      also have "(25 :: ereal) \<le> ereal c" using c by simp
      finally have on: "app_sdl (SdL_fdia dfOn_SDE ftemp) (dfupd k, \<omega>) () \<le> ereal c" .
      have "ereal (get\<^bsub>temp\<^esub> k) \<le> ereal c" using t c by simp
      then show ?thesis using on t by (simp only: dfbody_dia ftemp_app if_True sup.bounded_iff)
    qed
    then have "{\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia dfbody ftemp) (k, \<omega>) ()} = {}"
      by (auto simp: not_less[symmetric])
    then show ?thesis using True unfolding sec by (simp only: qloop_def emeasure_empty if_True order_refl)
  next
    case False
    then have t: "20 < get\<^bsub>temp\<^esub> k" "get\<^bsub>temp\<^esub> k \<le> 25" using k by (simp_all add: Iloop_def)
    have "{\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia dfbody ftemp) (k, \<omega>) ()}
        = {\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia dfOff_SDE ftemp) (dfupd k, \<omega>) ()}"
      using t c by (auto simp: dfbody_dia ftemp_app SdL_fun.rep_eq less_max_iff_disj)
    also have "emeasure M \<dots> \<le> ennreal (sOff 25 / sOff c)"
      by (rule Off_step[OF dfupd_space[OF kS]]) (use t c in simp_all)
    finally show ?thesis using False unfolding sec by (simp add: qloop_def)
  qed
qed


lemma qloop_sum: "(\<Sum>i<N. qloop c i) = of_nat (N div 2) * ennreal (sOff 25 / sOff c)"
  unfolding qloop_def by (induction N) (auto simp: distrib_right)

subsubsection \<open> The loop bound \<close>

lemma dfsystem_upto_dia:
  "app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) () =
    max (max (ereal (get\<^bsub>temp\<^esub> Z)) 20) (app_sdl (SdL_fdia (SHP_pow N dfbody) ftemp) (put\<^bsub>temp\<^esub> Z 20, \<omega>) ())"
  by (simp add: dfsystem_upto_def seq_eq sup_sdl_app dfassign_def assign dfend_assign subst_temp
      SdL_fun.rep_eq)

text \<open> The thermostat loop, run for @{term N} iterations from any state whose temperature is at
  most @{term c}, takes the temperature above @{term "c > 25"} with probability at most
  @{text "(N div 2) * sOff 25 / sOff c"}: only the cooling phases (every second iteration) can
  overshoot, each with probability at most the scale-function ratio. The bound is explicit in the
  SDE data (decrease rate and noise 0.1) and the level. \<close>

theorem dfsystem_upto_bound:
  assumes Z: "Z \<in> space S" and Zc: "get\<^bsub>temp\<^esub> Z \<le> c" and c: "25 < c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) ()}
    \<le> of_nat (N div 2) * ennreal (sOff 25 / sOff c)"
proof -
  let ?Z = "put\<^bsub>temp\<^esub> Z 20"
  have eq: "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) ()}
      = {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow N dfbody) ftemp) (?Z, \<omega>) ()}"
    using Zc c by (auto simp: dfsystem_upto_dia less_max_iff_disj)
  have "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow N dfbody) ftemp) (?Z, \<omega>) ()} \<le> (\<Sum>i<N. qloop c i)"
  proof (rule dfresh_pow_bound[where I=Iloop and D="{z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia dfbody ftemp) z ()}"])
    show "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P dfbody k" by (rule dfresh_end_body)
    show "dfresh_meas_pos dfbody" by (rule dfresh_meas_pos[OF dfresh_meas_body])
    show "?Z \<in> space S" using Z by (rule put_temp_space)
    show "\<And>n. Iloop n \<in> sets S" by (rule Iloop_sets)
    show "?Z \<in> Iloop 0" using Z by (simp add: Iloop_def put_temp_space)
    show "\<And>n k. k \<in> Iloop n \<Longrightarrow> AE \<omega> in M. dends dfbody k \<omega> \<longrightarrow> dend_state dfbody k \<omega> \<in> Iloop (Suc n)"
      by (rule Iloop_step)
    show "{z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia dfbody ftemp) z ()} \<in> sets (S \<Otimes>\<^sub>M M)"
      by (rule body_event_sets)
    show "\<And>n k. k \<in> Iloop n \<Longrightarrow> emeasure M (Pair k -` {z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia dfbody ftemp) z ()} \<inter> space M) \<le> qloop c n"
      by (rule Iloop_bound[OF _ c])
    show "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> \<not> ereal c < app_sdl ftemp (?Z, \<omega>) ()"
      using c by (simp add: SdL_fun.rep_eq)
  qed simp
  then show ?thesis unfolding eq qloop_sum .
qed

text \<open> Box form: with probability at least @{text "1 - (N div 2) * sOff 25 / sOff c"}, every
  state visited in the first @{term N} iterations has temperature at most @{term c}. \<close>

lemma dfsystem_upto_dia_le:
  "app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) () \<le> ereal c \<longleftrightarrow>
    (\<forall>v \<in> tr_states (SHP_trace (dfsystem_upto N) (Z, \<omega>) ()). get\<^bsub>temp\<^esub> (fst v) \<le> c)"
  by (auto simp: dfdia_app SUP_le_iff SdL_fun.rep_eq case_prod_unfold)

theorem dfsystem_upto_safe:
  assumes Z: "Z \<in> space S" and Zc: "get\<^bsub>temp\<^esub> Z \<le> c" and c: "25 < c"
  shows "1 - real (N div 2) * (sOff 25 / sOff c) \<le>
    \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (dfsystem_upto N) (Z, \<omega>) ()). get\<^bsub>temp\<^esub> (fst v) \<le> c)"
proof -
  have ps: "prob_space M" by (rule sdl_prob_space)
  let ?E = "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) ()}"
  let ?G = "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (dfsystem_upto N) (Z, \<omega>) ()). get\<^bsub>temp\<^esub> (fst v) \<le> c}"
  have sq: "0 \<le> sOff 25 / sOff c" by (simp add: scale_fn_nonneg)
  have Es: "?E \<in> sets M"
  proof -
    have m: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (SdL_fdia (dfsystem_upto N) ftemp)"
      unfolding dfsystem_upto_def
      by (rule sdl_space.dfdia_sdl_measurable[OF sdl_space_unit _ ftemp_meas,
            OF dfresh_meas_seq[OF dfresh_meas_assign dfresh_meas_pow[OF dfresh_meas_body], unfolded dfresh_meas_def]])
        (simp_all add: subst_temp put_temp_const_meas dfassign_def dshp_rcont_seq dshp_rcont_assign dshp_rcont_pow dshp_rcont_body)
    have "(\<lambda>\<omega>. app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) ()) \<in> borel_measurable M"
      using sdl_space.sdl_measurable_comp[OF sdl_space_unit m, of "\<lambda>\<omega>. (Z, \<omega>)" M "\<lambda>_. ()"] Z by simp
    then show ?thesis by measurable
  qed
  have G: "?G = space M - ?E" by (auto simp: dfsystem_upto_dia_le[symmetric] not_less)
  have "measure M ?E \<le> real (N div 2) * (sOff 25 / sOff c)"
  proof -
    have "ennreal (measure M ?E) \<le> ennreal (real (N div 2) * (sOff 25 / sOff c))"
    proof -
      have "of_nat (N div 2) * ennreal (sOff 25 / sOff c) = ennreal (real (N div 2) * (sOff 25 / sOff c))"
        using ennreal_mult[of "real (N div 2)", OF _ sq] by (simp add: ennreal_of_nat_eq_real_of_nat)
      then show ?thesis using dfsystem_upto_bound[OF Z Zc c, of N]
        by (simp only: finite_measure.emeasure_eq_measure[OF prob_space.finite_measure[OF ps]])
    qed
    moreover have "0 \<le> real (N div 2) * (sOff 25 / sOff c)" by (rule mult_nonneg_nonneg[OF _ sq]) simp
    ultimately show ?thesis by (subst (asm) ennreal_le_iff) simp_all
  qed
  moreover have "measure M ?G = 1 - measure M ?E"
    unfolding G by (rule prob_space.prob_compl[OF ps Es])
  ultimately show ?thesis by linarith
qed

text \<open> The whole loop is the supremum of its truncations (@{thm [source] dfdia_star_SUP}); the bound
  grows with the number of cooling phases, so it says nothing about unboundedly many iterations
  (SOUNDNESS.md, entry 33). \<close>

lemma dfsystem_SUP:
  "app_sdl (SdL_fdia dfsystem ftemp) (Z, \<omega>) () = (\<Squnion>N. app_sdl (SdL_fdia (dfsystem_upto N) ftemp) (Z, \<omega>) ())"
proof -
  have "app_sdl (SdL_fdia (SHP_star dfbody) ftemp) (put\<^bsub>temp\<^esub> Z 20, \<omega>) ()
      = (\<Squnion>N. app_sdl (SdL_fdia (SHP_pow N dfbody) ftemp) (put\<^bsub>temp\<^esub> Z 20, \<omega>) ())"
    by (rule dfdia_star_SUP)
  moreover have "app_sdl (SdL_fdia dfsystem ftemp) (Z, \<omega>) () = max (max (ereal (get\<^bsub>temp\<^esub> Z)) 20)
      (app_sdl (SdL_fdia (SHP_star dfbody) ftemp) (put\<^bsub>temp\<^esub> Z 20, \<omega>) ())"
    by (simp add: dfsystem_body seq_eq sup_sdl_app dfassign_def assign dfend_assign subst_temp SdL_fun.rep_eq)
  moreover have "max a (\<Squnion>N. g N) = (\<Squnion>N. max a (g N))" for a :: ereal and g
    using SUP_sup_distrib[where f="\<lambda>_. a" and A=UNIV and g=g] by (simp add: sup_max)
  ultimately show ?thesis by (simp add: dfsystem_upto_dia)
qed

end

end

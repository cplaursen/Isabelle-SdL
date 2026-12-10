theory SdL_Fresh_SDE
  imports SHP_Fresh "SdL_SDE.SdL_box"
begin

section \<open> The differential rule after a fresh prefix \<close>

text \<open> PLAN.md, step 6F.5, on the superdense core. The prefix @{term \<alpha>} is a fresh program
  with a fresh end (@{text dfresh_end}): its end state may be random and is not assumed to be
  determined, and the SDE that follows is the fresh SDE @{text SDE_fresh}, driven by the noise
  after the end of @{term \<alpha>}. The strong Markov property at the end of @{term \<alpha>} is the
  fresh-end restart (@{text dfresh_end_restart}, from @{text restart_event}): on the event
  that @{term \<alpha>} ends, the SDE behaves as if started afresh from the end state, so Ville's
  inequality applies for each end state and is then averaged over the law of the end state.

  Results.
  \<^item> @{text dfresh_end_restart_event}: the restart for events of the end state and the remaining
    outcome.
  \<^item> @{text dSDE_ville_all}: Ville's inequality for the SDE from every state (if the data are not
    admissible the SDE stops at once).
  \<^item> @{text dfresh_diff_split}, the general form: the event that the composite reaches c lies in
    the event that the prefix reaches c together with an event B with
    c P(B) at most the expectation of the certificate at the end state of the prefix (on the
    event that it ends). This is the bound integrated over the law of the end state; the
    certificate is the supermartingale function of the SDE.
  \<^item> @{text dfresh_diff_prob}: the same in probabilities, P(composite) at most
    P(prefix) + q when the expected certificate at the end is at most c q.
  \<^item> @{text dfresh_diff}: the form of @{text ddiff} after a fresh prefix with a random end
    state.
  \<^item> Boxes, as in @{text SdL_box}: @{text dfresh_box_diff}, @{text dfresh_box_diff_safe}
    and the general @{text dfresh_box_diff_safe_prob}. Their @{text "_inner"} forms
    (@{text dfresh_box_diff_inner}, @{text dfresh_box_diff_safe_inner},
    @{text dfresh_box_diff_safe_prob_inner}) need no measurability premise: they give a
    measurable event of the stated probability. The probability forms are corollaries.
  \<^item> @{text dfresh_diff_events}: the measurability premises on diamond events hold for jointly
    measurable prefixes that are right-continuous for the certificate.

  Premises against @{text ddiff}. The deterministic end state is replaced by a fresh end.
  The coefficient and openness premises are dropped (without them the SDE stops at once, and the
  bound is trivial). Added: the certificate is measurable in the state, and the SDE data are
  measurable in the state (@{const sde_meas}), so that the diamond of the SDE is jointly
  measurable in the start state and the outcome, which the restart needs (SOUNDNESS.md, entry
  29). The prefix bound is only needed at outcomes in the space. \<close>

context sdl_fresh_base
begin

subsection \<open> Restarting at a fresh end, for events \<close>

lemma dfresh_end_pair_sets:
  assumes fe: "dfresh_end P \<alpha> k" and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
  shows "{\<omega> \<in> space M. dends \<alpha> k \<omega> \<and> (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> D} \<in> sets M"
proof -
  define E where "E = {\<omega> \<in> space M. dends \<alpha> k \<omega>}"
  have sub: "subalgebra M P" by (rule dfe_sub[OF fe])
  have spP: "space P = space M" and setsP: "\<And>A. A \<in> sets P \<Longrightarrow> A \<in> sets M"
    using sub by (auto simp: subalgebra_def)
  have EM: "E \<in> sets M" unfolding E_def by (rule setsP[OF dfe_ends[OF fe]])
  have Esp: "E \<inter> space M \<in> sets M" using EM by (simp add: Int_absorb2 sets.sets_into_space)
  define N where "N = restrict_space M E"
  have spN: "space N = E" using EM sets.sets_into_space by (auto simp: N_def space_restrict_space)
  have opt: "(\<lambda>\<omega>. if dends \<alpha> k \<omega> then Some (dend_state \<alpha> k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    using dfe_fin[OF fe] by (simp add: dfresh_end_opt)
  have XN: "dend_state \<alpha> k \<in> N \<rightarrow>\<^sub>M S"
  proof (rule measurableI)
    show "dend_state \<alpha> k \<omega> \<in> space S" if "\<omega> \<in> space N" for \<omega>
      using measurable_space[OF opt, of \<omega>] that by (auto simp: spN spP space_option_measure E_def)
    fix C assume C: "C \<in> sets S"
    have "Some ` C \<in> sets (option_measure S)"
      using sets.sets_into_space[OF C] C by (auto simp: sets_option_measure inj_vimage_image_eq)
    from measurable_sets[OF opt this]
    have "{\<omega> \<in> E. dend_state \<alpha> k \<omega> \<in> C} \<in> sets P"
      by (auto simp: spP vimage_def E_def elim!: rev_iffD1[OF _ arg_cong[where f="\<lambda>x. x \<in> sets P"]])
    then have "{\<omega> \<in> E. dend_state \<alpha> k \<omega> \<in> C} \<in> sets M" by (rule setsP)
    moreover have "dend_state \<alpha> k -` C \<inter> space N = {\<omega> \<in> E. dend_state \<alpha> k \<omega> \<in> C}" by (auto simp: spN)
    ultimately show "dend_state \<alpha> k -` C \<inter> space N \<in> sets N"
      unfolding N_def sets_restrict_space_iff[OF Esp] using EM by auto
  qed
  have YN: "dend_outcome \<alpha> k \<in> N \<rightarrow>\<^sub>M M"
  proof (rule measurableI)
    show "dend_outcome \<alpha> k \<omega> \<in> space M" if "\<omega> \<in> space N" for \<omega>
      using dfe_sp[OF fe] that by (auto simp: spN E_def)
    fix B assume B: "B \<in> sets M"
    have "dend_outcome \<alpha> k -` B \<inter> space N = {\<omega> \<in> space M. dends \<alpha> k \<omega> \<and> dend_outcome \<alpha> k \<omega> \<in> B}"
      by (auto simp: spN E_def)
    then show "dend_outcome \<alpha> k -` B \<inter> space N \<in> sets N"
      unfolding N_def sets_restrict_space_iff[OF Esp] using dfe_meas[OF fe B] by (auto simp: E_def)
  qed
  have ZN: "(\<lambda>\<omega>. (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>)) \<in> N \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
    using XN YN by measurable
  have "(\<lambda>\<omega>. (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>)) -` D \<inter> space N \<in> sets N"
    by (rule measurable_sets[OF ZN D])
  moreover have "(\<lambda>\<omega>. (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>)) -` D \<inter> space N =
      {\<omega> \<in> space M. dends \<alpha> k \<omega> \<and> (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> D}"
    by (auto simp: spN E_def)
  ultimately show ?thesis
    unfolding N_def sets_restrict_space_iff[OF Esp] using EM by auto
qed

text \<open> The restart principle for events: on the event that @{term \<alpha>} ends, the probability that
  its end state and the remaining outcome lie in @{term D} is the average over the end state of
  the probability for a fresh outcome. \<close>

lemma dfresh_end_restart_event:
  assumes fe: "dfresh_end P \<alpha> k" and D: "D \<in> sets (S \<Otimes>\<^sub>M M)"
  shows "emeasure M {\<omega> \<in> space M. dends \<alpha> k \<omega> \<and> (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> D} =
    (\<integral>\<^sup>+\<omega>. indicator {\<omega> \<in> space M. dends \<alpha> k \<omega>} \<omega> * emeasure M (Pair (dend_state \<alpha> k \<omega>) -` D \<inter> space M) \<partial>M)"
proof -
  have sub: "subalgebra M P" by (rule dfe_sub[OF fe])
  have spP: "space M \<in> sets P" using sub by (metis sets.top subalgebra_def)
  have G: "indicator D \<in> borel_measurable (S \<Otimes>\<^sub>M M)" using D by simp
  note R = dfresh_end_restart[OF fe spP G]
  have l: "(\<integral>\<^sup>+\<omega>. indicator (space M \<inter> {\<omega>. dends \<alpha> k \<omega>}) \<omega> * indicator D (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<partial>M)
      = emeasure M {\<omega> \<in> space M. dends \<alpha> k \<omega> \<and> (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> D}"
    by (subst nn_integral_indicator[OF dfresh_end_pair_sets[OF fe D], symmetric])
       (auto intro!: nn_integral_cong simp: indicator_def)
  have r: "(\<integral>\<^sup>+\<omega>'. indicator D (dend_state \<alpha> k \<omega>, \<omega>') \<partial>M) = emeasure M (Pair (dend_state \<alpha> k \<omega>) -` D \<inter> space M)" for \<omega>
  proof -
    have s: "Pair (dend_state \<alpha> k \<omega>) -` D \<inter> space M \<in> sets M"
      using sets_Pair1[OF D] by (simp add: Int_absorb2 sets.sets_into_space)
    show ?thesis
      by (subst nn_integral_indicator[OF s, symmetric]) (auto intro!: nn_integral_cong simp: indicator_def)
  qed
  have "(\<integral>\<^sup>+\<omega>. indicator (space M \<inter> {\<omega>. dends \<alpha> k \<omega>}) \<omega> * (\<integral>\<^sup>+\<omega>'. indicator D (dend_state \<alpha> k \<omega>, \<omega>') \<partial>M) \<partial>M)
      = (\<integral>\<^sup>+\<omega>. indicator {\<omega> \<in> space M. dends \<alpha> k \<omega>} \<omega> * emeasure M (Pair (dend_state \<alpha> k \<omega>) -` D \<inter> space M) \<partial>M)"
  proof -
    have e: "space M \<inter> {\<omega>. dends \<alpha> k \<omega>} = {\<omega> \<in> space M. dends \<alpha> k \<omega>}" by blast
    show ?thesis unfolding r e ..
  qed
  then show ?thesis using R l by simp
qed


lemma dfresh_end_state_space:
  assumes fe: "dfresh_end P \<alpha> k" and "\<omega> \<in> space M" "dends \<alpha> k \<omega>"
  shows "dend_state \<alpha> k \<omega> \<in> space S"
proof -
  have spP: "space P = space M" using dfe_sub[OF fe] by (simp add: subalgebra_def)
  have opt: "(\<lambda>\<omega>. if dends \<alpha> k \<omega> then Some (dend_state \<alpha> k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    using dfe_fin[OF fe] by (simp add: dfresh_end_opt)
  show ?thesis using measurable_space[OF opt, of \<omega>] assms(2,3) by (auto simp: spP space_option_measure)
qed

text \<open> A function of the end state, on the event that the run ends, is a random variable. \<close>

lemma dfresh_end_fun_measurable:
  fixes h :: "'s \<Rightarrow> ennreal"
  assumes fe: "dfresh_end P \<alpha> k" and h: "h \<in> borel_measurable S"
  shows "(\<lambda>\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> k \<omega>} \<omega> * h (dend_state \<alpha> k \<omega>)) \<in> borel_measurable M"
proof -
  have opt: "(\<lambda>\<omega>. if dends \<alpha> k \<omega> then Some (dend_state \<alpha> k \<omega>) else None) \<in> M \<rightarrow>\<^sub>M option_measure S"
    using measurable_from_subalg[OF dfe_sub[OF fe] dfe_fin[OF fe]] by (simp add: dfresh_end_opt)
  have g: "(\<lambda>(v, x). h v) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using h by (simp add: case_prod_unfold)
  have "(\<lambda>\<omega>. case (if dends \<alpha> k \<omega> then Some (dend_state \<alpha> k \<omega>) else None) of None \<Rightarrow> 0 | Some v \<Rightarrow> h v)
      \<in> borel_measurable M"
    by (rule measurable_case_option_measure[OF opt _ g]) simp
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated]) (simp add: indicator_def)
qed

end

context sdl_fresh
begin
subsection \<open> Ville's inequality for the SDE from every state \<close>

text \<open> If the data are not admissible at @{term k}, the SDE stops at once and the diamond is
  the value at @{term k}; so the bound holds from every state, with the generator condition
  on the whole domain. \<close>

lemma dSDE_ville_all:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s \<omega>. H s \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) s \<omega> \<le> 0"
  shows "ennreal c * emeasure M {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (SDE1 x b \<sigma> H) (SdL_fun \<phi>)) k \<omega>}
    \<le> ennreal (\<phi> k)"
proof -
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  let ?E = "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (SDE1 x b \<sigma> H) (SdL_fun \<phi>)) k \<omega>}"
  show ?thesis
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    have "c * measure M ?E \<le> \<phi> k"
      by (rule dSDE_ville[OF True c2 c nn x gen])
    then have "ennreal (c * measure M ?E) \<le> ennreal (\<phi> k)" by (rule ennreal_leI)
    then show ?thesis
      using c by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_mult)
  next
    case False
    have fnn: "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)"
      using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
    have v: "app_sdl (SdL_fdia (SDE1 x b \<sigma> H) (SdL_fun \<phi>)) k \<omega> = ereal (\<phi> k)" for \<omega>
      using SDE1_not_ok_fdia[OF False] by (simp add: dfdia_dSDE[OF x fnn] SdL_fun.rep_eq)
    show ?thesis
    proof (cases "c \<le> \<phi> k")
      case True
      have "emeasure M ?E \<le> 1"
        using prob_space.emeasure_le_1[OF sdl_prob_space] by blast
      then have "ennreal c * emeasure M ?E \<le> ennreal c * 1" by (rule mult_left_mono) simp
      also have "\<dots> \<le> ennreal (\<phi> k)" using True by (simp add: ennreal_leI)
      finally show ?thesis .
    next
      case False
      then have e: "?E = {}" by (simp add: v)
      show ?thesis by (simp only: e) simp
    qed
  qed
qed

end

context sdl_fresh_base
begin

subsection \<open> The differential rule after a fresh prefix \<close>

text \<open> PLAN.md, step 6F.5, on the superdense core. The prefix @{term \<alpha>} is a fresh program
  with a fresh end (@{text dfresh_end}): its end state may be random and is not assumed to be
  determined, and the SDE that follows is the fresh SDE @{text SDE_fresh}, driven by the noise
  after the end of @{term \<alpha>}. The strong Markov property at the end of @{term \<alpha>} is the
  fresh-end restart (@{text dfresh_end_restart}, from @{text restart_event}): on the event
  that @{term \<alpha>} ends, the SDE behaves as if started afresh from the end state, so Ville's
  inequality applies for each end state and is then averaged over the law of the end state.

  Results.
  \<^item> @{text dfresh_end_restart_event}: the restart for events of the end state and the remaining
    outcome.
  \<^item> @{text dSDE_ville_all}: Ville's inequality for the SDE from every state (if the data are not
    admissible the SDE stops at once).
  \<^item> @{text dfresh_diff_split}, the general form: the event that the composite reaches c lies in
    the event that the prefix reaches c together with an event B with
    c P(B) at most the expectation of the certificate at the end state of the prefix (on the
    event that it ends). This is the bound integrated over the law of the end state; the
    certificate is the supermartingale function of the SDE.
  \<^item> @{text dfresh_diff_prob}: the same in probabilities, P(composite) at most
    P(prefix) + q when the expected certificate at the end is at most c q.
  \<^item> @{text dfresh_diff}: the form of @{text ddiff} after a fresh prefix with a random end
    state.
  \<^item> Boxes, as in @{text SdL_box}: @{text dfresh_box_diff}, @{text dfresh_box_diff_safe}
    and the general @{text dfresh_box_diff_safe_prob}. Their @{text "_inner"} forms
    (@{text dfresh_box_diff_inner}, @{text dfresh_box_diff_safe_inner},
    @{text dfresh_box_diff_safe_prob_inner}) need no measurability premise: they give a
    measurable event of the stated probability. The probability forms are corollaries.
  \<^item> @{text dfresh_diff_events}: the measurability premises on diamond events hold for jointly
    measurable prefixes that are right-continuous for the certificate.

  Premises against @{text ddiff}. The deterministic end state is replaced by a fresh end.
  The coefficient and openness premises are dropped (without them the SDE stops at once, and the
  bound is trivial). Added: the certificate is measurable in the state, and the SDE data are
  measurable in the state (@{const sde_meas}), so that the diamond of the SDE is jointly
  measurable in the start state and the outcome, which the restart needs (SOUNDNESS.md, entry
  29). The prefix bound is only needed at outcomes in the space. \<close>

subsection \<open> Measurability of diamond events \<close>

text \<open> The event that the diamond of a jointly measurable, right-continuous fresh program reaches a
  level is an event; this discharges the measurability premises below. \<close>

lemma dfresh_dfdia_sets:
  assumes \<beta>: "dfresh_meas \<beta>" and f: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) f"
    and r: "shp_rcont \<beta> f" and Z: "Z \<in> space S"
  shows "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia \<beta> f) (Z, \<omega>) ()} \<in> sets M"
proof -
  have m: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (SdL_fdia \<beta> f)"
    by (rule sdl_space.dfdia_sdl_measurable[OF sdl_space_unit \<beta>[unfolded dfresh_meas_def] f r])
  have "(\<lambda>\<omega>. app_sdl (SdL_fdia \<beta> f) (Z, \<omega>) ()) \<in> borel_measurable M"
    using sdl_space.sdl_measurable_comp[OF sdl_space_unit m, of "\<lambda>\<omega>. (Z, \<omega>)" M "\<lambda>_. ()"] Z by simp
  then show ?thesis by measurable
qed

end

context sdl_fresh
begin
lemma SDE_rcont_c2:
  assumes c2: "sde_c2 x H \<phi>"
  shows "shp_time_rcont (SDE1_time x b \<sigma> H) (SdL_fun \<phi>)"
  by (rule SDE_md_rcont_c2[OF sde_c2_md_real[THEN iffD2, OF c2]])

end

context sdl_fresh_base
begin

lemma dshp_rcont_dclocked:
  assumes rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
  shows "shp_rcont (dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))"
  unfolding dclocked_eq
proof (rule dshp_rcont_dflow)
  have v: "fdia_val (clocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>)) (k, \<omega>) s u = fdia_val \<beta> (SdL_fun \<phi>) k s \<omega>"
    for k \<omega> s u
    by (cases "SHP_process \<beta> k s \<omega>")
       (simp_all add: fdia_val_def SHP_process_clocked SdL_fun.rep_eq)
  show "shp_time_rcont (clocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))"
    using rc unfolding shp_time_rcont_def by (auto simp: v split_paired_all)
  show "SHP_process (clocked \<theta> \<beta>) k s \<omega> \<noteq> None"
    if "0 \<le> s" "ereal s < SHP_time (clocked \<theta> \<beta>) k \<omega>" for k s \<omega>
    using dbs[of s "fst k" "snd k"] that by (cases k) (simp add: SHP_process_clocked)
qed

end

context sdl_fresh
begin
lemma dshp_rcont_dSDE_fresh:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>"
  shows "shp_rcont (SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))"
  unfolding SDE_fresh_def
  by (rule dshp_rcont_dclocked[OF SDE_rcont_c2[OF c2] SDE_defined_before_stop])

end

context sdl_fresh_base
begin

text \<open> The two diamond events of the rules below: for a jointly measurable prefix that is
  right-continuous for the certificate, both are events. \<close>

lemma dfresh_diff_events_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and \<alpha>: "dfresh_meas \<alpha>"
    and r: "shp_rcont \<alpha> (lift_sdl (SdL_fun \<phi>))" and Z: "Z \<in> space S"
  shows "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
proof -
  have f: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (lift_sdl (SdL_fun \<phi>) :: ('a, 's) fsdl)"
  proof -
    have eq: "app_sdl (lift_sdl (SdL_fun \<phi>)) z u = ereal (\<phi> (fst z))" for z :: "'s \<times> 'a" and u :: unit
      by (cases z) (simp add: SdL_fun.rep_eq)
    show ?thesis
      unfolding sdl_space.sdl_measurable_def[OF sdl_space_unit] using \<phi>m
      by (simp add: case_prod_unfold eq) measurable
  qed
  show "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    by (rule dfresh_dfdia_sets[OF \<alpha> f r Z])
  have s: "dfresh_meas (dclocked \<theta> \<beta>)"
    by (rule dfresh_meas_dclocked[OF st bm])
  show "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    by (rule dfresh_dfdia_sets[OF dfresh_meas_seq[OF \<alpha> s] f dshp_rcont_seq[OF r dshp_rcont_dclocked[OF rc dbs]] Z])
qed

end

context sdl_fresh
begin
lemma dfresh_diff_events:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and \<alpha>: "dfresh_meas \<alpha>"
    and r: "shp_rcont \<alpha> (lift_sdl (SdL_fun \<phi>))" and Z: "Z \<in> space S"
  shows "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  unfolding SDE_fresh_def
  by (rule dfresh_diff_events_gen(1)[OF SDE_md_starts SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF sm]] SDE_rcont_c2[OF c2]
        SDE_defined_before_stop \<phi>m \<alpha> r Z],
      (assumption | rule dfresh_diff_events_gen(2)[OF SDE_md_starts SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF sm]]
        SDE_rcont_c2[OF c2] SDE_defined_before_stop \<phi>m \<alpha> r Z])+)

end

context sdl_fresh_base
begin

text \<open> Generic versions of the rules of this section, for a program @{term \<beta>} started in its
  initial state, jointly measurable and right-continuous for @{term "SdL_fun \<phi>"}, defined up
  to its stop time, whose Ville property holds from every state. The scalar rules below are the
  instances at @{term "SDE_time x b \<sigma> H"}. \<close>

lemma ville_at_emeasure:
  assumes "ville_at \<beta> \<phi> Z" and c: "0 < c"
  shows "ennreal c * emeasure M {\<omega>\<in>space M. ereal c \<le> (\<langle>\<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<le> ennreal (\<phi> Z)"
proof -
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  obtain B where B: "B \<in> sets M" "{\<omega>\<in>space M. ereal c \<le> (\<langle>\<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B"
    "c * measure M B \<le> \<phi> Z" using assms unfolding ville_at_def by blast
  have "ennreal c * emeasure M {\<omega>\<in>space M. ereal c \<le> (\<langle>\<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<le> ennreal c * emeasure M B"
    by (intro mult_left_mono emeasure_mono B) simp
  also have "\<dots> = ennreal (c * measure M B)"
    using c by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_mult)
  also have "\<dots> \<le> ennreal (\<phi> Z)" using B(3) by (rule ennreal_leI)
  finally show ?thesis .
qed

theorem dfresh_diff_split_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
  shows "\<exists>B\<in>sets M.
      {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> ennreal c * emeasure M B \<le>
        (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
proof -
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fnn: "0 \<le> ?f"
    using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  define G where "G z = (\<langle>\<beta>\<rangle>\<^sub>T ?f) (fst z) (snd z)" for z
  have Gm: "G \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  proof -
    have fm: "sdl_measurable ?f"
      unfolding sdl_measurable_def using \<phi>m by (simp add: SdL_fun.rep_eq case_prod_unfold)
    have "sdl_measurable (SdL_fdia (dflow \<beta>) ?f)"
      by (rule dfdia_sdl_measurable[OF dshp_measurable_dflow[OF st bm] fm dshp_rcont_dflow[OF rc dbs]])
    then show ?thesis unfolding sdl_measurable_def G_def
      by (simp add: dfdia_dflow[OF st fnn] case_prod_unfold)
  qed
  define D where "D = {z \<in> space (S \<Otimes>\<^sub>M M). ereal c \<le> G z}"
  have D: "D \<in> sets (S \<Otimes>\<^sub>M M)" unfolding D_def using Gm by measurable
  define B where "B = {\<omega> \<in> space M. dends \<alpha> Z \<omega> \<and> (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> D}"
  have BM: "B \<in> sets M" unfolding B_def by (rule dfresh_end_pair_sets[OF fe D])
  have dG: "app_sdl (SdL_fdia (dclocked \<theta> \<beta>) (lift_sdl ?f)) z () = G z" for z
    using dfdia_dclocked[OF st outcome_indep_SdL_fun fnn] by (cases z) (simp add: G_def)
  have incl: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl ?f)) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl ?f)) (Z, \<omega>) ()} \<union> B"
  proof
    fix \<omega> assume \<omega>: "\<omega> \<in> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl ?f)) (Z, \<omega>) ()}"
    then have \<omega>M: "\<omega> \<in> space M"
      and le: "ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl ?f)) (Z, \<omega>) ()" by auto
    show "\<omega> \<in> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl ?f)) (Z, \<omega>) ()} \<union> B"
    proof (cases "ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl ?f)) (Z, \<omega>) ()")
      case True
      then show ?thesis using \<omega>M by blast
    next
      case False
      then have a1: "app_sdl (SdL_fdia \<alpha> (lift_sdl ?f)) (Z, \<omega>) () < ereal c" by simp
      from dseq_event[OF a1 le] obtain Z'' where Z'': "tr_fin (SHP_trace \<alpha> (Z, \<omega>) ()) = Some Z''"
        "ereal c \<le> app_sdl (SdL_fdia (dclocked \<theta> \<beta>) (lift_sdl ?f)) Z'' ()" by blast
      have en: "dends \<alpha> Z \<omega>" and Zeq: "Z'' = (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>)"
        using Z''(1) by (simp_all add: dfin_eq split: if_splits)
      have sp: "(dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
        using dfresh_end_state_space[OF fe \<omega>M en] dfe_sp[OF fe \<omega>M en] by (simp add: space_pair_measure)
      have "\<omega> \<in> B" unfolding B_def D_def using \<omega>M en sp Z''(2) by (simp add: Zeq dG)
      then show ?thesis by blast
    qed
  qed
  have sec: "Pair k' -` D \<inter> space M = {\<omega>\<in>space M. ereal c \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) k' \<omega>}"
    if "k' \<in> space S" for k'
    using that by (auto simp: D_def G_def space_pair_measure)
  have V: "ennreal c * emeasure M (Pair k' -` D \<inter> space M) \<le> ennreal (\<phi> k')" if "k' \<in> space S" for k'
    unfolding sec[OF that] by (rule ville_at_emeasure[OF va[rule_format] c])
  have eqB: "emeasure M B = (\<integral>\<^sup>+\<omega>. indicator {\<omega> \<in> space M. dends \<alpha> Z \<omega>} \<omega> *
      emeasure M (Pair (dend_state \<alpha> Z \<omega>) -` D \<inter> space M) \<partial>M)"
    unfolding B_def by (rule dfresh_end_restart_event[OF fe D])
  have "ennreal c * emeasure M B = (\<integral>\<^sup>+\<omega>. ennreal c * (indicator {\<omega> \<in> space M. dends \<alpha> Z \<omega>} \<omega> *
      emeasure M (Pair (dend_state \<alpha> Z \<omega>) -` D \<inter> space M)) \<partial>M)"
  proof -
    have sfM: "sigma_finite_measure M"
      using prob_space.finite_measure[OF sdl_prob_space] by (rule finite_measure.axioms(1))
    have pe: "Pair k' -` D \<inter> space M = Pair k' -` D" for k'
      using sets.sets_into_space[OF D] by (auto simp: space_pair_measure)
    have "(\<lambda>k'. emeasure M (Pair k' -` D \<inter> space M)) \<in> borel_measurable S"
      unfolding pe by (rule sigma_finite_measure.measurable_emeasure_Pair[OF sfM D])
    from dfresh_end_fun_measurable[OF fe this] show ?thesis
      by (simp add: nn_integral_cmult eqB)
  qed
  also have "\<dots> \<le> (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
  proof (rule nn_integral_mono)
    fix \<omega> assume \<omega>M: "\<omega> \<in> space M"
    show "ennreal c * (indicator {\<omega> \<in> space M. dends \<alpha> Z \<omega>} \<omega> * emeasure M (Pair (dend_state \<alpha> Z \<omega>) -` D \<inter> space M))
        \<le> indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>))"
      using V[OF dfresh_end_state_space[OF fe \<omega>M]] \<omega>M by (auto simp: indicator_def)
  qed
  finally show ?thesis using BM incl by blast
qed


lemma dfresh_diff_split_q_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z" and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<exists>B\<in>sets M.
      {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> measure M B \<le> q"
proof -
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B"
    "ennreal c * emeasure M B \<le> (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
    using dfresh_diff_split_gen[OF st bm rc dbs va \<phi>m nn c fe] by blast
  have "ennreal c * emeasure M B \<le> ennreal (c * q)" using B(3) exp by (rule order_trans)
  then have "ennreal (c * measure M B) \<le> ennreal (c * q)"
    using c by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_mult)
  then have "c * measure M B \<le> c * q" using c q by (simp add: ennreal_le_iff)
  then have "measure M B \<le> q" using c by simp
  then show ?thesis using B by blast
qed

theorem dfresh_diff_prob_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
    \<le> \<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q"
proof -
  let ?Ev = "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}"
  let ?Pre = "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  obtain B where B: "B \<in> sets M" "?Ev \<subseteq> ?Pre \<union> B" and mB: "measure M B \<le> q"
    using dfresh_diff_split_q_gen[OF st bm rc dbs va \<phi>m nn c fe q exp] by blast
  have "measure M ?Ev \<le> measure M (?Pre \<union> B)"
    by (rule finite_measure.finite_measure_mono[OF fm B(2)]) (use pre B(1) in blast)
  also have "\<dots> \<le> measure M ?Pre + measure M B"
    by (rule measure_Un_le[OF pre B(1)])
  finally show ?thesis using mB by simp
qed

end

context sdl_fresh
begin
text \<open> The general form. The fresh prefix @{term \<alpha>} ends (if at all) in a random state, and the
  SDE that follows is driven by the noise after the end of @{term \<alpha>}. The event that the composite
  reaches @{term c} lies in the event that the prefix reaches @{term c} together with an event
  @{term B} whose probability, times @{term c}, is at most the expected value of the certificate
  @{term \<phi>} at the end state of @{term \<alpha>}. \<close>

theorem dfresh_diff_split:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
  shows "\<exists>B\<in>sets M.
      {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> ennreal c * emeasure M B \<le>
        (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
proof -
  have nn': "ville_all (SDE1_time x b \<sigma> H) \<phi>"
    by (intro allI SDE1_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_split_gen[OF SDE_md_starts SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF sm]] SDE_rcont_c2[OF c2]
          SDE_defined_before_stop nn' \<phi>m nn c fe])
qed


text \<open> The split with the probability of the second part bounded by @{term q}, given the
  expected certificate at the end of the prefix. \<close>

lemma dfresh_diff_split_q:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z" and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<exists>B\<in>sets M.
      {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> measure M B \<le> q"
proof -
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B"
    "ennreal c * emeasure M B \<le> (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
    using dfresh_diff_split[OF x c2 sm \<phi>m nn gen c fe] by blast
  have "ennreal c * emeasure M B \<le> ennreal (c * q)" using B(3) exp by (rule order_trans)
  then have "ennreal (c * measure M B) \<le> ennreal (c * q)"
    using c by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_mult)
  then have "c * measure M B \<le> c * q" using c q by (simp add: ennreal_le_iff)
  then have "measure M B \<le> q" using c by simp
  then show ?thesis using B by blast
qed

text \<open> The bound in probabilities: if the expected certificate at the end of the prefix is at most
  @{term "c * q"}, the composite reaches @{term c} with probability at most the probability that
  the prefix does, plus @{term q}. \<close>

theorem dfresh_diff_prob:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
    \<le> \<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q"
proof -
  let ?Ev = "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}"
  let ?Pre = "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  obtain B where B: "B \<in> sets M" "?Ev \<subseteq> ?Pre \<union> B" and mB: "measure M B \<le> q"
    using dfresh_diff_split_q[OF x c2 sm \<phi>m nn gen c fe q exp] by blast
  have "measure M ?Ev \<le> measure M (?Pre \<union> B)"
    by (rule finite_measure.finite_measure_mono[OF fm B(2)]) (use pre B(1) in blast)
  also have "\<dots> \<le> measure M ?Pre + measure M B"
    by (rule measure_Un_le[OF pre B(1)])
  finally show ?thesis using mB by simp
qed

end

context sdl_fresh_base
begin

text \<open> A pointwise bound @{term "k * p"} on the diamond of the prefix bounds the certificate at its
  end state, and (for @{term "p < 1"}) the prefix never reaches @{term k}. \<close>

lemma dfresh_prefix_bound:
  assumes nn: "\<And>s. 0 \<le> \<phi> s" and k: "0 < k"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows dfresh_prefix_p0: "0 \<le> p"
    and dfresh_prefix_exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)
      \<le> ennreal (k * p)"
    and dfresh_prefix_empty: "p < 1 \<Longrightarrow>
      {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} = {}"
proof -
  let ?f = "lift_sdl (SdL_fun \<phi>) :: ('a, 's) fsdl"
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.not_empty[OF sdl_prob_space] by blast
  show "0 \<le> p"
  proof -
    have "app_sdl ?f (Z, w0) () \<le> app_sdl (SdL_fdia \<alpha> ?f) (Z, w0) ()" by (rule sdl_le_app[OF dfdia_ge])
    then have "ereal (\<phi> Z) \<le> ereal (k * p)" using pre[OF w0] by (simp add: SdL_fun.rep_eq) (metis ereal_less_eq(3) order_trans)
    then have "0 \<le> k * p" using nn[of Z] by simp
    then show ?thesis using k by (simp add: zero_le_mult_iff)
  qed
  show "p < 1 \<Longrightarrow> {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> ?f) (Z, \<omega>) ()} = {}"
  proof -
    assume "p < 1"
    then have kp: "k * p < k" using k by simp
    have "app_sdl (SdL_fdia \<alpha> ?f) (Z, \<omega>) () < ereal k" if "\<omega> \<in> space M" for \<omega>
      by (rule le_less_trans[OF pre[OF that]]) (simp add: kp)
    then show ?thesis by (auto simp: not_le[symmetric])
  qed
  have "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)
      \<le> (\<integral>\<^sup>+\<omega>. ennreal (k * p) \<partial>M)"
  proof (rule nn_integral_mono)
    fix \<omega> assume \<omega>: "\<omega> \<in> space M"
    show "indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<le> ennreal (k * p)"
    proof (cases "dends \<alpha> Z \<omega>")
      case True
      have "tr_fin (SHP_trace \<alpha> (Z, \<omega>) ()) = Some (dend_state \<alpha> Z \<omega>, dend_outcome \<alpha> Z \<omega>)"
        using True by (simp add: dfin_eq)
      from dfdia_fin_le[OF this, of ?f]
      have "ereal (\<phi> (dend_state \<alpha> Z \<omega>)) \<le> ereal (k * p)"
        using pre[OF \<omega>] by (simp add: SdL_fun.rep_eq) (metis ereal_less_eq(3) order_trans)
      then show ?thesis using True \<omega> by (simp add: ennreal_leI)
    qed simp
  qed
  also have "\<dots> = ennreal (k * p)"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by simp
  finally show "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)
      \<le> ennreal (k * p)" .
qed

end

context sdl_fresh
begin
text \<open> The form of @{thm [source] ddiff}: a bound @{term "k * p"} on the prefix, which now ends in a
  random state (no deterministic end state is assumed), followed by the SDE on fresh noise. \<close>

theorem dfresh_diff:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
proof (cases "1 \<le> p")
  case True
  then show ?thesis using prob_space.prob_le_1[OF sdl_prob_space] order_trans by blast
next
  case False
  note e = dfresh_prefix_empty[OF nn k pre]
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
      \<le> \<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + p"
    by (rule dfresh_diff_prob[OF x c2 sm \<phi>m nn gen k fe _ dfresh_prefix_p0[OF nn k pre] dfresh_prefix_exp[OF nn k pre]])
       (use False e in \<open>simp only: not_le sets.empty_sets\<close>)
  then show ?thesis using False e by simp
qed

end

context sdl_fresh_base
begin

theorem dfresh_diff_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
proof (cases "1 \<le> p")
  case True
  then show ?thesis using prob_space.prob_le_1[OF sdl_prob_space] order_trans by blast
next
  case False
  note e = dfresh_prefix_empty[OF nn k pre]
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
      \<le> \<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + p"
    by (rule dfresh_diff_prob_gen[OF st bm rc dbs va \<phi>m nn k fe _ dfresh_prefix_p0[OF nn k pre] dfresh_prefix_exp[OF nn k pre]])
       (use False e in \<open>simp_all only: not_le sets.empty_sets\<close>)
  then show ?thesis using False e by simp
qed

subsection \<open> Box forms \<close>

text \<open> Pathwise: if a visited state is unsafe and unsafe states have certificate at least
  @{term c}, the composite reaches @{term c}. \<close>

lemma dfresh_unsafe_reaches:
  assumes unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
    and v: "v \<in> tr_states (SHP_trace \<beta> (Z, \<omega>) ())" "\<not> safe (fst v)"
  shows "ereal c \<le> app_sdl (SdL_fdia \<beta> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()"
proof -
  have "ereal c \<le> app_sdl (lift_sdl (SdL_fun \<phi>)) v ()"
    using unsafe[OF v(2)] by (cases v) (simp add: SdL_fun.rep_eq)
  also have "\<dots> \<le> app_sdl (SdL_fdia \<beta> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()"
    unfolding dfdia_app by (rule SUP_upper[OF v(1)])
  finally show ?thesis .
qed

text \<open> The inner forms of the safety rules: they need no measurability premise on the safe event. They
  conclude that a measurable event of probability at least @{term "1 - (P(C) + q)"} exists on which every
  visited state is safe, where @{term C} is any measurable event containing the event that the prefix
  reaches @{term c}. The rules with the safe event as a probability follow by monotonicity. \<close>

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
proof -
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B"
    and mB: "measure M B \<le> q"
    using dfresh_diff_split_q_gen[OF st bm rc dbs va \<phi>m nn c fe q exp] by blast
  have CB: "C \<union> B \<in> sets M" using C B(1) by blast
  have "measure M (C \<union> B) \<le> measure M C + q" using measure_Un_le[OF C B(1)] mB by linarith
  then have "1 - (measure M C + q) \<le> measure M (space M - (C \<union> B))"
    using prob_space.prob_compl[OF sdl_prob_space CB] by simp
  moreover have "\<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v)"
    if \<omega>: "\<omega> \<in> space M - (C \<union> B)" for \<omega>
  proof (rule ballI, rule ccontr)
    fix v assume v: "v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ())" "\<not> safe (fst v)"
    from dfresh_unsafe_reaches[where safe=safe and \<phi>=\<phi>, OF unsafe v] \<omega> B(2) preC show False by blast
  qed
  ultimately show ?thesis using C B(1) by (intro bexI[of _ "space M - (C \<union> B)"]) auto
qed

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
proof (cases "1 \<le> p")
  case True
  then show ?thesis by (intro bexI[of _ "{}"]) auto
next
  case False
  note e = dfresh_prefix_empty[OF nn k pre]
  have "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<subseteq> {}"
    using False e by (simp only: not_le)
  from dfresh_box_diff_safe_prob_gen_inner[OF st bm rc dbs va \<phi>m nn k fe sets.empty_sets this
      dfresh_prefix_p0[OF nn k pre] dfresh_prefix_exp[OF nn k pre] unsafe]
  show ?thesis by simp
qed

end

context sdl_fresh
begin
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
proof -
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B"
    and mB: "measure M B \<le> q"
    using dfresh_diff_split_q[OF x c2 sm \<phi>m nn gen c fe q exp] by blast
  have CB: "C \<union> B \<in> sets M" using C B(1) by blast
  have "measure M (C \<union> B) \<le> measure M C + q" using measure_Un_le[OF C B(1)] mB by linarith
  then have "1 - (measure M C + q) \<le> measure M (space M - (C \<union> B))"
    using prob_space.prob_compl[OF sdl_prob_space CB] by simp
  moreover have "\<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)"
    if \<omega>: "\<omega> \<in> space M - (C \<union> B)" for \<omega>
  proof (rule ballI, rule ccontr)
    fix v assume v: "v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ())" "\<not> safe (fst v)"
    from dfresh_unsafe_reaches[where safe=safe and \<phi>=\<phi>, OF unsafe v] \<omega> B(2) preC show False by blast
  qed
  ultimately show ?thesis using C B(1) by (intro bexI[of _ "space M - (C \<union> B)"]) auto
qed

theorem dfresh_box_diff_safe_inner:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof (cases "1 \<le> p")
  case True
  then show ?thesis by (intro bexI[of _ "{}"]) auto
next
  case False
  note e = dfresh_prefix_empty[OF nn k pre]
  have "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<subseteq> {}"
    using False e by (simp only: not_le)
  from dfresh_box_diff_safe_prob_inner[OF x c2 sm \<phi>m nn gen k fe sets.empty_sets this
      dfresh_prefix_p0[OF nn k pre] dfresh_prefix_exp[OF nn k pre] unsafe]
  show ?thesis by simp
qed

text \<open> Safety in the general form: with probability at least @{term "1 - (P(pre) + q)"} every state
  that the composite visits is safe, where @{term "P(pre)"} is the probability that the prefix
  reaches @{term c} and @{term "c * q"} bounds the expected certificate at the prefix's end. \<close>

theorem dfresh_box_diff_safe_prob:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q)
    \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  obtain A where A: "A \<in> sets M"
    "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q) \<le> measure M A"
    "\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)"
    using dfresh_box_diff_safe_prob_inner[OF x c2 sm \<phi>m nn gen c fe pre order_refl q exp unsafe] by blast
  show ?thesis using A(2) prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs] A(3) by fastforce
qed

text \<open> Safety in the form of @{thm [source] dbox_diff_safe}, after a fresh prefix with a random end
  state. The primary form is @{thm [source] dfresh_box_diff_safe_inner}, which needs no measurability
  premise; this form follows when the safe event is measurable. \<close>

theorem dfresh_box_diff_safe:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  obtain A where A: "A \<in> sets M"
    "1 - p \<le> measure M A"
    "\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh1 x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)"
    using dfresh_box_diff_safe_inner[OF x c2 sm \<phi>m nn gen k fe pre unsafe] by blast
  show ?thesis using A(2) prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs] A(3) by fastforce
qed

theorem dfresh_box_diff_inner:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. - ereal k < app_sdl (dfbox (\<alpha> ; SDE_fresh1 x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof (cases "1 \<le> p")
  case True
  then show ?thesis by (intro bexI[of _ "{}"]) auto
next
  case False
  note e = dfresh_prefix_empty[OF nn k pre]
  have e0: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} = {}"
    using False e by (simp only: not_le)
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B"
    and mB: "measure M B \<le> p"
    using dfresh_diff_split_q[OF x c2 sm \<phi>m nn gen k fe dfresh_prefix_p0[OF nn k pre] dfresh_prefix_exp[OF nn k pre]] by blast
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "1 - p \<le> measure M (space M - B)"
    using prob_space.prob_compl[OF sdl_prob_space B(1)] mB by simp
  moreover have "- ereal k < app_sdl (dfbox (\<alpha> ; SDE_fresh1 x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()"
    if \<omega>: "\<omega> \<in> space M - B" for \<omega>
  proof -
    have "\<not> ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()"
      using \<omega> B(2) e0 by blast
    then show ?thesis by (simp add: dfbox_def uminus_app h not_le)
  qed
  ultimately show ?thesis using B(1) by (intro bexI[of _ "space M - B"]) auto
qed

text \<open> The box of the composite, as @{thm [source] dbox_diff}: with probability at least
  @{term "1 - p"}, the box of the negated certificate stays above @{term "-k"}. \<close>

theorem dfresh_box_diff:
  assumes x: "vwb_lens x" and c2: "sde_c2 x H \<phi>" and sm: "sde_meas S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE_fresh1 x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof -
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
    by (rule dfresh_diff[OF x c2 sm \<phi>m nn gen k fe pre])
  moreover have "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE_fresh1 x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
      = space M - {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh1 x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}"
    by (auto simp: dfbox_def uminus_app h not_le)
  ultimately show ?thesis
    using prob_space.prob_compl[OF sdl_prob_space ev] by (simp add: not_le)
qed

end

context sdl_fresh_base
begin

theorem dfresh_box_diff_safe_prob_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q)
    \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v))"
proof -
  obtain A where A: "A \<in> sets M"
    "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q) \<le> measure M A"
    "\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v)"
    using dfresh_box_diff_safe_prob_gen_inner[OF st bm rc dbs va \<phi>m nn c fe pre order_refl q exp unsafe] by blast
  show ?thesis using A(2) prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs] A(3) by fastforce
qed

theorem dfresh_box_diff_safe_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v))"
proof -
  obtain A where A: "A \<in> sets M"
    "1 - p \<le> measure M A"
    "\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dclocked \<theta> \<beta>) (Z, \<omega>) ()). safe (fst v)"
    using dfresh_box_diff_safe_gen_inner[OF st bm rc dbs va \<phi>m nn k fe pre unsafe] by blast
  show ?thesis using A(2) prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs] A(3) by fastforce
qed

theorem dfresh_box_diff_gen_inner:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. - ereal k < app_sdl (dfbox (\<alpha> ; dclocked \<theta> \<beta>) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof (cases "1 \<le> p")
  case True
  then show ?thesis by (intro bexI[of _ "{}"]) auto
next
  case False
  note e = dfresh_prefix_empty[OF nn k pre]
  have e0: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} = {}"
    using False e by (simp only: not_le)
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B"
    and mB: "measure M B \<le> p"
    using dfresh_diff_split_q_gen[OF st bm rc dbs va \<phi>m nn k fe dfresh_prefix_p0[OF nn k pre] dfresh_prefix_exp[OF nn k pre]] by blast
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "1 - p \<le> measure M (space M - B)"
    using prob_space.prob_compl[OF sdl_prob_space B(1)] mB by simp
  moreover have "- ereal k < app_sdl (dfbox (\<alpha> ; dclocked \<theta> \<beta>) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()"
    if \<omega>: "\<omega> \<in> space M - B" for \<omega>
  proof -
    have "\<not> ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()"
      using \<omega> B(2) e0 by blast
    then show ?thesis by (simp add: dfbox_def uminus_app h not_le)
  qed
  ultimately show ?thesis using B(1) by (intro bexI[of _ "space M - B"]) auto
qed

theorem dfresh_box_diff_gen:
  assumes st: "SHP_starts_time \<beta>" and bm: "shp_time_measurable \<beta>" and rc: "shp_time_rcont \<beta> (SdL_fun \<phi>)"
    and dbs: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<beta> k \<omega> \<Longrightarrow> SHP_process \<beta> k s \<omega> \<noteq> None"
    and va: "ville_all \<beta> \<phi>"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; dclocked \<theta> \<beta>) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof -
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
    by (rule dfresh_diff_gen[OF st bm rc dbs va \<phi>m nn k fe pre])
  moreover have "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ; dclocked \<theta> \<beta>) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
      = space M - {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dclocked \<theta> \<beta>) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}"
    by (auto simp: dfbox_def uminus_app h not_le)
  ultimately show ?thesis
    using prob_space.prob_compl[OF sdl_prob_space ev] by (simp add: not_le)
qed

end

end

theory SdL_Dense_SDE
  imports SdL_Dense_measurable
begin

section \<open> SDEs for superdense programs \<close>

text \<open> PLAN.md, step 7.3. Not in ROOT. The SDE of the superdense semantics is the embedding
  @{text dSDE} of the time-only SDE (@{text SHP_Dense}), whose diamond is the old one for
  non-negative formulas (@{text dfdia_dSDE}). So Ville's inequality, the exit
  analysis and the regularity of the paths are reused unchanged; only the prefix changes.

  Premises that change with respect to @{text diff} and @{text diff_random}: none in
  their text. What changes is their content. The bound @{text "\<langle>\<alpha>\<rangle>\<phi> Z \<le> k p"} on the
  prefix now covers every state of the prefix trace, so also the initial state @{text Z}
  and the intermediate zero-time states (in the old semantics the bound only covered the
  states at the times of the process). The old premise @{text "SHP_det_end \<alpha> Z Z'"} (every
  end state is @{text Z'}) is stated on @{const tr_fin}: every end state of the run is
  @{text Z'}. Likewise @{text diff_random}: the end state is @{text "put x Z' (R \<omega>)"} on
  @{text A} and absent off @{text A}.

  Measurability: the old theory has no joint measurability of the SDE in the initial
  state (6F.3 part 1, pending), so @{text dshp_measurable} of @{text dSDE} is conditional on
  @{text "shp_measurable (SDE \<dots>)"}, exactly as for any embedded program. Right-continuity
  needs only the hypothesis of @{text SDE_rcont}. \<close>

subsection \<open> Pathwise lemmas for the prefix \<close>

text \<open> The value at an end state is below the diamond. \<close>

lemma dfdia_fin_le:
  assumes "tr_fin (dtr \<alpha> Z \<omega>) = Some Z''"
  shows "app_sdl f Z'' \<omega> \<le> app_sdl (dfdia \<alpha> f) Z \<omega>"
  unfolding dfdia_app by (rule SUP_upper[OF wf_trace_fin[OF wf_dtr assms]])

text \<open> If the diamond of a sequence reaches a level that the prefix does not reach, the
  prefix ends in a state from which the continuation reaches it (@{thm [source] dseq_eq}). \<close>

lemma dseq_event:
  assumes a: "app_sdl (dfdia \<alpha> f) Z \<omega> < ereal k"
    and le: "ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D \<beta>) f) Z \<omega>"
  shows "\<exists>Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<and> ereal k \<le> app_sdl (dfdia \<beta> f) Z'' \<omega>"
proof -
  have "ereal k \<le> sup (app_sdl (dfdia \<alpha> f) Z \<omega>) (app_sdl (dfend \<alpha> (dfdia \<beta> f)) Z \<omega>)"
    using le by (simp add: dseq_eq sup_sdl_app)
  then have "ereal k \<le> app_sdl (dfend \<alpha> (dfdia \<beta> f)) Z \<omega>" using a by (auto simp: le_sup_iff dest: leD)
  then show ?thesis by (cases "tr_fin (dtr \<alpha> Z \<omega>)") (auto simp: dfend_app bot_ereal_def)
qed

context sdl_brownian
begin

subsection \<open> Ville's inequality for the embedded SDE \<close>

lemma dSDE_ville_aux:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k" and vw: "vwb_lens x"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> app_sdl (dfdia (dSDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B
      \<and> c * measure M B \<le> \<phi> Z"
proof -
  have nn': "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)" using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis using SDE_ville_aux[OF ok c2 c nn gen] unfolding dfdia_dSDE[OF vw nn'] by simp
qed

lemma dSDE_ville:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k" and vw: "vwb_lens x"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "c * \<P>(\<omega> in M. ereal c \<le> app_sdl (dfdia (dSDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> \<phi> Z"
proof -
  have nn': "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)" using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis using SDE_ville[OF ok c2 c nn gen] unfolding dfdia_dSDE[OF vw nn'] by simp
qed

lemma dSDE_ville_random_aux:
  assumes x: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H"
    and c2: "sde_c2 x H \<phi>" and c: "0 < c" and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)"
    and A: "A \<in> sets (ito_augment M F 0)" and AH: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R \<omega>))"
    and bnd: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<le> B"
  shows "\<exists>E\<in>sets M. {\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> app_sdl (dfdia (dSDE x b \<sigma> H) (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<partial>M)"
proof -
  have nn': "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)" using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis using SDE_ville_random_aux[OF x co op c2 c nn gen R A AH bnd] unfolding dfdia_dSDE[OF x nn'] by simp
qed

subsection \<open> The differential rule \<close>

text \<open> The differential rule after a prefix with a deterministic end state. Same text as
  @{thm [source] diff}; the premise on the prefix bounds the diamond, which now includes
  the initial and the zero-time states. \<close>

theorem ddiff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  note vwb = assms(1)
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  have fnn: "0 \<le> ?f" using nn' by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have dia0: "0 \<le> app_sdl (dfdia \<alpha> ?f) Z w0"
  proof -
    have "0 \<le> dfdia \<alpha> ?f" by (rule dpos[OF fnn])
    then show ?thesis by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 assms(6)[of w0] by (rule order_trans)
    then show ?thesis using assms(5) by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 assms(5) by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>}"
    have inE: "tr_fin (dtr \<alpha> Z \<omega>) = Some Z' \<and> ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>" by simp
      have a1: "app_sdl (dfdia \<alpha> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF assms(6)]) (simp add: kp)
      from dseq_event[OF a1 le] obtain Z'' where Z'': "tr_fin (dtr \<alpha> Z \<omega>) = Some Z''"
        "ereal k \<le> app_sdl (dfdia (dSDE x b \<sigma> H) ?f) Z'' \<omega>" by blast
      have "Z'' = Z'" using assms(9) Z''(1) by blast
      moreover have "app_sdl (dfdia (dSDE x b \<sigma> H) ?f) Z' \<omega> = (\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' \<omega>"
        by (simp add: dfdia_dSDE[OF vwb fnn])
      ultimately show ?thesis using Z'' by simp
    qed
    show ?thesis
    proof (cases "?E = {}")
      case True
      have e: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>} = {}" using True by blast
      show ?thesis by (simp only: e) (simp add: p0)
    next
      case False
      then obtain w1 where w1: "w1 \<in> ?E" by blast
      have e1: "tr_fin (dtr \<alpha> Z w1) = Some Z'" using inE[OF w1] by blast
      have fZ': "\<phi> Z' \<le> k * p"
      proof -
        have "ereal (\<phi> Z') \<le> app_sdl (dfdia \<alpha> ?f) Z w1"
          using dfdia_fin_le[OF e1, of ?f] by (simp add: SdL_fun.rep_eq)
        also have "\<dots> \<le> ereal (k * p)" by (rule assms(6))
        finally show ?thesis by simp
      qed
      show ?thesis
      proof (cases "sde_ok x b \<sigma> H Z'")
        case ok: True
        obtain B where B: "B \<in> sets M"
          "{\<omega>\<in>space M. ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' \<omega>} \<subseteq> B" "k * measure M B \<le> \<phi> Z'"
          using SDE_ville_aux[OF ok assms(4) assms(5) nn' SdL_imp_L_le_0[OF assms(8)]] by blast
        have "?E \<subseteq> B" using inE B(2) by auto
        then have "measure M ?E \<le> measure M B" by (rule finite_measure.finite_measure_mono[OF fm _ B(1)])
        moreover have "k * measure M B \<le> k * p" using B(3) fZ' by linarith
        ultimately show ?thesis using assms(5) by (simp add: mult_le_cancel_left_pos)
      next
        case nok: False
        have "False"
        proof -
          from w1 have "ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' w1" using inE by blast
          also have "(\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' w1 \<le> ereal (\<phi> Z')"
            unfolding fdia_app[of "SDE x b \<sigma> H" ?f Z' w1] using nok
            by (intro Sup_least) (auto simp: SDE_rep SdL_fun.rep_eq split: if_splits)
          finally have "k \<le> \<phi> Z'" by simp
          then show False using fZ' kp by linarith
        qed
        then show ?thesis ..
      qed
    qed
  qed
qed

text \<open> The differential rule when the prefix ends, on an initial event @{term A}, at a
  random point @{term "put\<^bsub>x\<^esub> Z' (R \<omega>)"} of one slice, and does not end otherwise. Derived
  from @{thm [source] dseq_eq}, as @{thm [source] ddiff}. \<close>

theorem ddiff_random:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  note vwb = assms(1)
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  have fnn: "0 \<le> ?f" using nn' by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have dia0: "0 \<le> app_sdl (dfdia \<alpha> ?f) Z w0"
  proof -
    have "0 \<le> dfdia \<alpha> ?f" by (rule dpos[OF fnn])
    then show ?thesis by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 assms(6)[of w0] by (rule order_trans)
    then show ?thesis using assms(5) by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 assms(5) by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>}"
    have inE: "\<omega> \<in> A \<and> ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) ?f) Z \<omega>" by simp
      have a1: "app_sdl (dfdia \<alpha> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF assms(6)]) (simp add: kp)
      from dseq_event[OF a1 le] obtain Z'' where Z'': "tr_fin (dtr \<alpha> Z \<omega>) = Some Z''"
        "ereal k \<le> app_sdl (dfdia (dSDE x b \<sigma> H) ?f) Z'' \<omega>" by blast
      have "\<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)" using ends Z''(1) by blast
      moreover have "app_sdl (dfdia (dSDE x b \<sigma> H) ?f) Z'' \<omega> = (\<langle>SDE x b \<sigma> H\<rangle> ?f) Z'' \<omega>"
        by (simp add: dfdia_dSDE[OF vwb fnn])
      ultimately show ?thesis using Z'' by auto
    qed
    have fA: "\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> k * p" if "\<omega> \<in> A" for \<omega>
    proof -
      have "ereal (\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>))) \<le> app_sdl (dfdia \<alpha> ?f) Z \<omega>"
        using dfdia_fin_le[of \<alpha> Z \<omega> "put\<^bsub>x\<^esub> Z' (R \<omega>)" ?f] ends that by (simp add: SdL_fun.rep_eq)
      also have "\<dots> \<le> ereal (k * p)" by (rule assms(6))
      finally show ?thesis by simp
    qed
    define AH where "AH = {\<omega>\<in>A. H (put\<^bsub>x\<^esub> Z' (R \<omega>))}"
    have AHm: "AH \<in> sets (ito_augment M F 0)"
    proof -
      have "R -` {v. H (put\<^bsub>x\<^esub> Z' v)} \<inter> space (ito_augment M F 0) \<in> sets (ito_augment M F 0)"
        by (rule measurable_sets[OF R]) (use assms(3) in \<open>auto simp: sde_open_def intro: borel_open\<close>)
      then have "A \<inter> (R -` {v. H (put\<^bsub>x\<^esub> Z' v)} \<inter> space (ito_augment M F 0)) \<in> sets (ito_augment M F 0)"
        using A by blast
      moreover have "A \<inter> (R -` {v. H (put\<^bsub>x\<^esub> Z' v)} \<inter> space (ito_augment M F 0)) = AH"
        using sets.sets_into_space[OF A] unfolding AH_def by auto
      ultimately show ?thesis by simp
    qed
    have inAH: "\<omega> \<in> AH \<and> ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      note e = inE[OF that]
      have "H (put\<^bsub>x\<^esub> Z' (R \<omega>))"
      proof (rule ccontr)
        assume nH: "\<not> H (put\<^bsub>x\<^esub> Z' (R \<omega>))"
        have nok: "\<not> sde_ok x b \<sigma> H (put\<^bsub>x\<^esub> Z' (R \<omega>))" using nH unfolding sde_ok_def by blast
        have "ereal k \<le> \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>))"
          using e SDE_not_ok_fdia[OF nok] by (simp add: SdL_fun.rep_eq)
        then show False using fA[of \<omega>] e kp by (auto dest!: ereal_less_eq(3)[THEN iffD1] simp: linorder_not_le)
      qed
      then show ?thesis using e unfolding AH_def by blast
    qed
    have AHH: "\<And>\<omega>. \<omega> \<in> AH \<Longrightarrow> H (put\<^bsub>x\<^esub> Z' (R \<omega>))" unfolding AH_def by simp
    have AHb: "\<And>\<omega>. \<omega> \<in> AH \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> k * p" using fA unfolding AH_def by blast
    obtain E' where E': "E' \<in> sets M"
      "{\<omega>\<in>space M. \<omega> \<in> AH \<and> ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>} \<subseteq> E'"
      "k * measure M E' \<le> (\<integral>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<partial>M)"
      using SDE_ville_random_aux[OF vwb assms(2,3,4,5) nn' SdL_imp_L_le_0[OF assms(8)] R AHm AHH AHb] by blast
    have m1: "measure M (space M) = 1"
      using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
    have ibound: "(\<integral>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<partial>M) \<le> k * p"
    proof (cases "integrable M (\<lambda>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)))")
      case True
      have "(\<integral>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<partial>M) \<le> (\<integral>\<omega>. k * p \<partial>M)"
        by (rule integral_mono[OF True finite_measure.integrable_const[OF fm]]) (use p0 assms(5) in \<open>auto simp: indicator_def AH_def fA\<close>)
      also have "\<dots> = k * p" using m1 by simp
      finally show ?thesis .
    next
      case False
      then show ?thesis using p0 assms(5) by (simp add: not_integrable_integral_eq)
    qed
    have "?E \<subseteq> E'" using inAH E'(2) by auto
    then have "measure M ?E \<le> measure M E'" by (rule finite_measure.finite_measure_mono[OF fm _ E'(1)])
    moreover have "k * measure M E' \<le> k * p" using E'(3) ibound by linarith
    ultimately show ?thesis using assms(5) by (simp add: mult_le_cancel_left_pos)
  qed
qed

subsection \<open> Right-continuity and measurability of the embedded SDE \<close>

text \<open> The SDE trajectory is defined on the whole interval before the stop time, so the
  premise of @{thm [source] dshp_rcont_dflow} holds. \<close>

lemma SDE_defined_before_stop:
  assumes "0 \<le> s" "ereal s < SHP_time (SDE x b \<sigma> H) k \<omega>"
  shows "SHP_process (SDE x b \<sigma> H) k s \<omega> \<noteq> None"
proof (cases "sde_ok x b \<sigma> H k")
  case True
  then show ?thesis using assms by (auto simp: SHP_time_SDE SHP_process_SDE sde_reach_def ereal_less_enn2ereal)
next
  case False
  then show ?thesis using assms by (simp add: SHP_time_SDE)
qed

lemma dshp_rcont_dSDE:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "dshp_rcont (dSDE x b \<sigma> H) f"
  unfolding dSDE_def by (rule dshp_rcont_dflow[OF SDE_rcont[OF f] SDE_defined_before_stop])

text \<open> The embedding of a jointly measurable SDE is measurable. With data measurable in the
  state the SDE is jointly measurable in time, initial state and outcome
  (@{thm [source] SDE_measurable}). \<close>

lemma dshp_measurable_dSDE:
  assumes "vwb_lens x" "shp_measurable (SDE x b \<sigma> H)"
  shows "dshp_measurable (dSDE x b \<sigma> H)"
  unfolding dSDE_def by (rule dshp_measurable_dflow[OF SDE_starts[OF assms(1)] assms(2)])

lemma dshp_measurable_dSDE_meas:
  assumes "vwb_lens x" "sde_meas S x b \<sigma> H"
  shows "dshp_measurable (dSDE x b \<sigma> H)"
  by (rule dshp_measurable_dSDE[OF assms(1) SDE_measurable[OF assms(2)]])

end

end

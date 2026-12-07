theory SdL_SDE_Rules_MD
  imports SdL_SDE_Fresh_MD SdL_Dense_Fresh_SDE
begin

section \<open>Euclidean SDE wrappers, adapters and rules\<close>

text \<open>The rules of @{text SdL_SDE_sem}, @{text SdL_Dense_SDE}, @{text SdL_Dense_box} and
  @{text SdL_Dense_Fresh_SDE} for the Euclidean SDE @{text SDE_md}, each an instance of the
  matching generic generic theorem. The premises @{text "vwb_lens x"},
  @{text sde_coeffs} and @{text sde_open} of the scalar rules are not needed: the Euclidean
  Ville lemmas hold unconditionally.\<close>

context sdl_brownian
begin

definition dSDE_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) dshp" where
  "dSDE_md x b \<sigma> H = dflow (SDE_md x b \<sigma> H)"

lemma SDE_md_rcont_c2:
  assumes c2: "sde_c2_md x H \<phi>"
  shows "shp_rcont (SDE_md x b \<sigma> H) (SdL_fun \<phi>)"
proof (rule SDE_md_rcont)
  fix k \<omega> assume Hk: "H k"
  have "continuous_on (closure {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    using c2 Hk by (simp add: sde_c2_md_def)
  then have "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    by (rule continuous_on_subset) (rule closure_subset)
  then show "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl (SdL_fun \<phi>) (put\<^bsub>x\<^esub> k v) \<omega>)"
    by (simp add: SdL_fun.rep_eq continuous_on_ereal)
qed

lemma dfdia_dSDE_md: "0 \<le> f \<Longrightarrow> dfdia (dSDE_md x b \<sigma> H) f = \<langle>SDE_md x b \<sigma> H\<rangle> f"
  unfolding dSDE_md_def by (rule dfdia_dflow[OF SDE_md_starts])

lemma dSDE_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k"
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "app_sdl (dfdia (dSDE_md x b \<sigma> H) f) k \<omega> \<le> l"
  unfolding dfdia_app dSDE_md_def states_dflow[OF SDE_md_starts]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE_md x b \<sigma> H) k t \<omega> = Some v"
  obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v = put\<^bsub>x\<^esub> k u"
    using SDE_md_process_closure[OF x Hk t(2)] by blast
  then show "app_sdl f v \<omega> \<le> l" using f by simp
qed

lemma dshp_rcont_dSDE_md:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "dshp_rcont (dSDE_md x b \<sigma> H) f"
  unfolding dSDE_md_def by (rule dshp_rcont_dflow[OF SDE_md_rcont[OF f] SDE_md_defined_before_stop])

lemma dshp_measurable_dSDE_md_meas:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "dshp_measurable (dSDE_md x b \<sigma> H)"
  unfolding dSDE_md_def by (rule dshp_measurable_dflow[OF SDE_md_starts SDE_md_measurable[OF assms]])

end

context sdl_fresh
begin

definition SDE_fresh_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp" where
  "SDE_fresh_md x b \<sigma> H = clocked \<theta> (SDE_md x b \<sigma> H)"

definition dSDE_fresh_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fdshp" where
  "dSDE_fresh_md x b \<sigma> H = dclocked \<theta> (SDE_md x b \<sigma> H)"

lemma dSDE_fresh_md_eq: "dSDE_fresh_md x b \<sigma> H = dflow (SDE_fresh_md x b \<sigma> H)"
  by (simp add: dSDE_fresh_md_def SDE_fresh_md_def dclocked_eq)

lemma SDE_fresh_md_starts: "SHP_starts (SDE_fresh_md x b \<sigma> H)"
  using SDE_md_starts[of x b \<sigma> H] by (auto simp: SHP_starts_def SDE_fresh_md_def SHP_process_clocked \<theta>_0)

lemma dfdia_dSDE_fresh_md:
  assumes oi: "outcome_indep f" and f0: "0 \<le> f"
  shows "dfdia (dSDE_fresh_md x b \<sigma> H) (lift_sdl f) = lift_sdl (dfdia (dSDE_md x b \<sigma> H) f)"
  unfolding dSDE_fresh_md_def
  by (rule dfdia_dclocked[OF SDE_md_starts[of x b \<sigma> H] oi f0, THEN trans])
     (simp add: dfdia_dSDE_md[OF f0, of x b \<sigma> H])

lemma dSDE_fresh_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k"
    and f: "\<And>v \<omega>'. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v, \<omega>') () \<le> l"
  shows "app_sdl (dfdia (dSDE_fresh_md x b \<sigma> H) f) (k, \<omega>) () \<le> l"
  unfolding dfdia_app dSDE_fresh_md_eq states_dflow[OF SDE_fresh_md_starts]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE_fresh_md x b \<sigma> H) (k, \<omega>) t () = Some v"
  obtain v1 where v1: "SHP_process (SDE_md x b \<sigma> H) k t \<omega> = Some v1" "v = (v1, \<theta> t \<omega>)"
    using t(2) by (auto simp: SDE_fresh_md_def SHP_process_clocked)
  obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v1 = put\<^bsub>x\<^esub> k u"
    using SDE_md_process_closure[OF x Hk v1(1)] by blast
  then show "app_sdl f v () \<le> l" using v1(2) f[of u "\<theta> t \<omega>"] by simp
qed

lemma dshp_rcont_dSDE_fresh_md:
  assumes c2: "sde_c2_md x H \<phi>"
  shows "dshp_rcont (dSDE_fresh_md x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))"
  unfolding dSDE_fresh_md_def
  by (rule dshp_rcont_dclocked[OF SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop])

lemma dfresh_end_dSDE_md:
  assumes ok: "sde_ok_md x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. dfresh_end P (dSDE_fresh_md x b \<sigma> H) k"
proof -
  obtain P where P: "fresh_end P (SDE_fresh_md x b \<sigma> H) k"
    using fresh_end_SDE_md[OF ok put] by (auto simp: SDE_fresh_md_def)
  then show ?thesis unfolding dSDE_fresh_md_eq using dfresh_end_dflow[OF SDE_fresh_md_starts] by blast
qed

lemma dfresh_meas_dSDE_fresh_md:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "dfresh_meas (dSDE_fresh_md x b \<sigma> H)"
  unfolding dSDE_fresh_md_def by (rule dfresh_meas_dclocked[OF SDE_md_starts SDE_md_measurable[OF assms]])

end

context sdl_brownian
begin

theorem diff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ; SDE_md x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_gen[OF SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn assms(6)])
qed

theorem diff_random_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ; SDE_md x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_random_gen[OF SDE_md_ville_random[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn R A ends])
qed

theorem ddiff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding dSDE_md_def
    by (rule ddiff_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn assms(6)])
qed

theorem ddiff_random_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding dSDE_md_def
    by (rule ddiff_random_gen[OF SDE_md_starts SDE_md_ville_random[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn R A ends])
qed
theorem dbox_diff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding dSDE_md_def
    by (rule dbox_diff_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF assms(5)]] assms(2,3,4,6) ev[unfolded dSDE_md_def]])
qed
theorem dbox_diff_safe_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE_md x b \<sigma> H) Z \<omega>). safe v)"proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding dSDE_md_def
    by (rule dbox_diff_safe_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF assms(5)]] assms(2,3,4,6) ev[unfolded dSDE_md_def] unsafe evs[unfolded dSDE_md_def]])
qed

end

context sdl_fresh
begin

lemma dfresh_diff_events_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and \<alpha>: "dfresh_meas \<alpha>"
    and r: "dshp_rcont \<alpha> (lift_sdl (SdL_fun \<phi>))" and Z: "Z \<in> space S"
  shows "{\<omega>\<in>space M. c \<le> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and "{\<omega>\<in>space M. c \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  unfolding dSDE_fresh_md_def
  by (rule dfresh_diff_events_gen(1)[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2]
        SDE_md_defined_before_stop \<phi>m \<alpha> r Z],
      (assumption | rule dfresh_diff_events_gen(2)[OF SDE_md_starts SDE_md_measurable[OF sm]
        SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop \<phi>m \<alpha> r Z])+)

theorem dfresh_diff_split_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
  shows "\<exists>B\<in>sets M.
      {\<omega>\<in>space M. ereal c \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> ennreal c * emeasure M B \<le>
        (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
proof -
  have va: "ville_all (SDE_md x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding dSDE_fresh_md_def
    by (rule dfresh_diff_split_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe])
qed

theorem dfresh_diff_prob_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<P>(\<omega> in M. ereal c \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
    \<le> \<P>(\<omega> in M. ereal c \<le> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q"
proof -
  have va: "ville_all (SDE_md x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding dSDE_fresh_md_def
    by (rule dfresh_diff_prob_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe pre q exp])
qed

theorem dfresh_diff_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
proof -
  have va: "ville_all (SDE_md x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding dSDE_fresh_md_def
    by (rule dfresh_diff_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre])
qed

theorem dfresh_box_diff_safe_prob_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q)
    \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  have va: "ville_all (SDE_md x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding dSDE_fresh_md_def
    by (rule dfresh_box_diff_safe_prob_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe pre q exp unsafe evs[unfolded dSDE_fresh_md_def]])
qed

theorem dfresh_box_diff_safe_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  have va: "ville_all (SDE_md x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding dSDE_fresh_md_def
    by (rule dfresh_box_diff_safe_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre unsafe evs[unfolded dSDE_fresh_md_def]])
qed

theorem dfresh_box_diff_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (dfdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE_fresh_md x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof -
  have va: "ville_all (SDE_md x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding dSDE_fresh_md_def
    by (rule dfresh_box_diff_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre ev[unfolded dSDE_fresh_md_def]])
qed

end

end

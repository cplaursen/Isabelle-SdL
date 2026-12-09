theory SdL_SDE_Rules_MD
  imports SdL_SDE_Fresh_MD SdL_Fresh_SDE
begin

section \<open>Euclidean SDE wrappers, adapters and rules\<close>

text \<open>The rules of @{text SdL_SDE_sem}, @{text SdL_SDE_Trace}, @{text SdL_box} and
  @{text SdL_Fresh_SDE} for the Euclidean SDE @{text SDE}, each an instance of the
  matching generic generic theorem. The premises @{text "vwb_lens x"},
  @{text sde_coeffs} and @{text sde_open} of the scalar rules are not needed: the Euclidean
  Ville lemmas hold unconditionally.\<close>

context sdl_multi_brownian
begin

lemma dshp_rcont_dSDE_md:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_rcont (SDE x b \<sigma> H) f"
  unfolding SDE_def by (rule dshp_rcont_dflow[OF SDE_md_rcont[OF f] SDE_md_defined_before_stop])

lemma dshp_measurable_dSDE_md_meas:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "shp_measurable (SDE x b \<sigma> H)"
  unfolding SDE_def by (rule dshp_measurable_dflow[OF SDE_md_starts SDE_md_measurable[OF assms]])

theorem diff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_gen[OF SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn assms(6)])
qed

theorem diff_random_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_random_gen[OF SDE_md_ville_random[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn R A ends])
qed

theorem ddiff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule ddiff_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn assms(6)])
qed

theorem ddiff_random_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule ddiff_random_gen[OF SDE_md_starts SDE_md_ville_random[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn R A ends])
qed
theorem dbox_diff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule dbox_diff_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF assms(5)]] assms(2,3,4,6) ev[unfolded SDE_def]])
qed
theorem dbox_diff_safe_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE x b \<sigma> H) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE x b \<sigma> H) Z \<omega>). safe v)"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule dbox_diff_safe_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF assms(5)]] assms(2,3,4,6) ev[unfolded SDE_def] unsafe evs[unfolded SDE_def]])
qed

end

context sdl_multi_fresh
begin

lemma dfdia_dSDE_fresh_md:
  assumes oi: "outcome_indep f" and f0: "0 \<le> f"
  shows "SdL_fdia (SDE_fresh x b \<sigma> H) (lift_sdl f) = lift_sdl (SdL_fdia (SDE x b \<sigma> H) f)"
  unfolding SDE_fresh_def
  by (rule dfdia_dclocked[OF SDE_md_starts[of x b \<sigma> H] oi f0, THEN trans])
     (simp add: dfdia_dSDE_md[OF f0, of x b \<sigma> H])

lemma dSDE_fresh_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k"
    and f: "\<And>v \<omega>'. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v, \<omega>') () \<le> l"
  shows "app_sdl (SdL_fdia (SDE_fresh x b \<sigma> H) f) (k, \<omega>) () \<le> l"
  unfolding dfdia_app dSDE_fresh_eq states_dflow[OF SDE_fresh_md_starts]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE_fresh_time x b \<sigma> H) (k, \<omega>) t () = Some v"
  obtain v1 where v1: "SHP_process (SDE_time x b \<sigma> H) k t \<omega> = Some v1" "v = (v1, \<theta> t \<omega>)"
    using t(2) by (auto simp: SDE_fresh_time_def SHP_process_clocked)
  obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v1 = put\<^bsub>x\<^esub> k u"
    using SDE_md_process_closure[OF x Hk v1(1)] by blast
  then show "app_sdl f v () \<le> l" using v1(2) f[of u "\<theta> t \<omega>"] by simp
qed

lemma dshp_rcont_dSDE_fresh_md:
  assumes c2: "sde_c2_md x H \<phi>"
  shows "shp_rcont (SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))"
  unfolding SDE_fresh_def
  by (rule dshp_rcont_dclocked[OF SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop])

lemma dfresh_end_dSDE_md:
  assumes ok: "sde_ok_md x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. dfresh_end P (SDE_fresh x b \<sigma> H) k"
proof -
  obtain P where P: "fresh_end P (SDE_fresh_time x b \<sigma> H) k"
    using fresh_end_SDE_md[OF ok put] by (auto simp: SDE_fresh_time_def)
  then show ?thesis unfolding dSDE_fresh_eq using dfresh_end_dflow[OF SDE_fresh_md_starts] by blast
qed

lemma dfresh_meas_dSDE_fresh_md:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "dfresh_meas (SDE_fresh x b \<sigma> H)"
  unfolding SDE_fresh_def by (rule dfresh_meas_dclocked[OF SDE_md_starts SDE_md_measurable[OF assms]])

end

context sdl_multi_fresh
begin

lemma dfresh_diff_events_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and \<alpha>: "dfresh_meas \<alpha>"
    and r: "shp_rcont \<alpha> (lift_sdl (SdL_fun \<phi>))" and Z: "Z \<in> space S"
  shows "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  unfolding SDE_fresh_def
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
      {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> ennreal c * emeasure M B \<le>
        (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_split_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe])
qed

theorem dfresh_diff_prob_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
    \<le> \<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_prob_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe pre q exp])
qed

theorem dfresh_diff_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre])
qed

theorem dfresh_box_diff_safe_prob_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q)
    \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_box_diff_safe_prob_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe pre q exp unsafe evs[unfolded SDE_fresh_def]])
qed

theorem dfresh_box_diff_safe_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_box_diff_safe_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre unsafe evs[unfolded SDE_fresh_def]])
qed

theorem dfresh_box_diff_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE_fresh x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_box_diff_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre ev[unfolded SDE_fresh_def]])
qed

end

context sdl_brownian
begin

lemma dshp_rcont_dSDE_md:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_rcont (SDE x b \<sigma> H) f"
  unfolding SDE_def by (rule dshp_rcont_dflow[OF SDE_md_rcont[OF f] SDE_md_defined_before_stop])

lemma dshp_measurable_dSDE_md_meas:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "shp_measurable (SDE x b \<sigma> H)"
  unfolding SDE_def by (rule dshp_measurable_dflow[OF SDE_md_starts SDE_md_measurable[OF assms]])

end

context sdl_fresh
begin

lemma dfdia_dSDE_fresh_md:
  assumes oi: "outcome_indep f" and f0: "0 \<le> f"
  shows "SdL_fdia (SDE_fresh x b \<sigma> H) (lift_sdl f) = lift_sdl (SdL_fdia (SDE x b \<sigma> H) f)"
  unfolding SDE_fresh_def
  by (rule dfdia_dclocked[OF SDE_md_starts[of x b \<sigma> H] oi f0, THEN trans])
     (simp add: dfdia_dSDE_md[OF f0, of x b \<sigma> H])

lemma dSDE_fresh_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k"
    and f: "\<And>v \<omega>'. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v, \<omega>') () \<le> l"
  shows "app_sdl (SdL_fdia (SDE_fresh x b \<sigma> H) f) (k, \<omega>) () \<le> l"
  unfolding dfdia_app dSDE_fresh_eq states_dflow[OF SDE_fresh_md_starts]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE_fresh_time x b \<sigma> H) (k, \<omega>) t () = Some v"
  obtain v1 where v1: "SHP_process (SDE_time x b \<sigma> H) k t \<omega> = Some v1" "v = (v1, \<theta> t \<omega>)"
    using t(2) by (auto simp: SDE_fresh_time_def SHP_process_clocked)
  obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v1 = put\<^bsub>x\<^esub> k u"
    using SDE_md_process_closure[OF x Hk v1(1)] by blast
  then show "app_sdl f v () \<le> l" using v1(2) f[of u "\<theta> t \<omega>"] by simp
qed

lemma dshp_rcont_dSDE_fresh_md:
  assumes c2: "sde_c2_md x H \<phi>"
  shows "shp_rcont (SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))"
  unfolding SDE_fresh_def
  by (rule dshp_rcont_dclocked[OF SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop])

lemma dfresh_end_dSDE_md:
  assumes ok: "sde_ok_md x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. dfresh_end P (SDE_fresh x b \<sigma> H) k"
proof -
  obtain P where P: "fresh_end P (SDE_fresh_time x b \<sigma> H) k"
    using fresh_end_SDE_md[OF ok put] by (auto simp: SDE_fresh_time_def)
  then show ?thesis unfolding dSDE_fresh_eq using dfresh_end_dflow[OF SDE_fresh_md_starts] by blast
qed

lemma dfresh_meas_dSDE_fresh_md:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "dfresh_meas (SDE_fresh x b \<sigma> H)"
  unfolding SDE_fresh_def by (rule dfresh_meas_dclocked[OF SDE_md_starts SDE_md_measurable[OF assms]])

end

context sdl_brownian
begin

theorem diff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_gen[OF SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn assms(6)])
qed

theorem diff_random_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_random_gen[OF SDE_md_ville_random[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn R A ends])
qed

theorem ddiff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule ddiff_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn assms(6)])
qed

theorem ddiff_random_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule ddiff_random_gen[OF SDE_md_starts SDE_md_ville_random[OF c2 nn' SdL_imp_L_le_0[OF gen]] assms(2,3) nn R A ends])
qed
theorem dbox_diff_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule dbox_diff_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF assms(5)]] assms(2,3,4,6) ev[unfolded SDE_def]])
qed
theorem dbox_diff_safe_md:
  assumes c2: "sde_c2_md x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and nn: "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE x b \<sigma> H) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE x b \<sigma> H) Z \<omega>). safe v)"proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using nn by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule dbox_diff_safe_gen[OF SDE_md_starts SDE_md_ville_at[OF c2 nn' SdL_imp_L_le_0[OF assms(5)]] assms(2,3,4,6) ev[unfolded SDE_def] unsafe evs[unfolded SDE_def]])
qed

end

context sdl_fresh
begin

lemma dfresh_diff_events_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and \<alpha>: "dfresh_meas \<alpha>"
    and r: "shp_rcont \<alpha> (lift_sdl (SdL_fun \<phi>))" and Z: "Z \<in> space S"
  shows "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and "{\<omega>\<in>space M. c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  unfolding SDE_fresh_def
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
      {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()}
        \<subseteq> {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<union> B
      \<and> ennreal c * emeasure M B \<le>
        (\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M)"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_split_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe])
qed

theorem dfresh_diff_prob_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
  shows "\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())
    \<le> \<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_prob_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe pre q exp])
qed

theorem dfresh_diff_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) \<le> p"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_diff_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre])
qed

theorem dfresh_box_diff_safe_prob_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and c: "0 < c" and fe: "dfresh_end P \<alpha> Z"
    and pre: "{\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
    and q: "0 \<le> q"
    and exp: "(\<integral>\<^sup>+\<omega>. indicator {\<omega>\<in>space M. dends \<alpha> Z \<omega>} \<omega> * ennreal (\<phi> (dend_state \<alpha> Z \<omega>)) \<partial>M) \<le> ennreal (c * q)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> c \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - (\<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()) + q)
    \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_box_diff_safe_prob_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn c fe pre q exp unsafe evs[unfolded SDE_fresh_def]])
qed

theorem dfresh_box_diff_safe_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v)} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE_fresh x b \<sigma> H) (Z, \<omega>) ()). safe (fst v))"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_box_diff_safe_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre unsafe evs[unfolded SDE_fresh_def]])
qed

theorem dfresh_box_diff_md:
  assumes c2: "sde_c2_md x H \<phi>" and sm: "sde_meas_md S x b \<sigma> H"
    and \<phi>m: "\<phi> \<in> borel_measurable S" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "H \<longrightarrow>\<^sub>S L_md x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and k: "0 < k" and fe: "dfresh_end P \<alpha> Z"
    and pre: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) () \<le> ereal (k * p)"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE_fresh x b \<sigma> H) (lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ()} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE_fresh x b \<sigma> H) (- lift_sdl (SdL_fun \<phi>))) (Z, \<omega>) ())"
proof -
  have va: "ville_all (SDE_time x b \<sigma> H) \<phi>"
    by (intro allI SDE_md_ville_at[OF c2 nn SdL_imp_L_le_0[OF gen]])
  show ?thesis unfolding SDE_fresh_def
    by (rule dfresh_box_diff_gen[OF SDE_md_starts SDE_md_measurable[OF sm] SDE_md_rcont_c2[OF c2] SDE_md_defined_before_stop va \<phi>m nn k fe pre ev[unfolded SDE_fresh_def]])
qed

end

end

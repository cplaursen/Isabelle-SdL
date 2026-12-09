theory SdL_SDE_Rules_Multi
  imports "SdL_SDE.SdL_SDE_Ville_MD" "SdL_SDE.SdL_SDE_Trace" "SdL_SDE.SdL_box"
begin

section \<open>Several-driver Euclidean SDE wrappers and rules\<close>

text \<open>The rules of @{text SdL_SDE_Rules_MD} for the several-driver SDE @{text SDE}, each an
  instance of the matching generic theorem of locale @{locale sdl_filtered}.\<close>

context sdl_multi_brownian
begin

lemma SDE_md_rcont_c2:
  assumes c2: "sde_c2_md x H \<phi>"
  shows "shp_time_rcont (SDE_time x b \<sigma> H) (SdL_fun \<phi>)"
proof (rule SDE_md_rcont)
  fix k \<omega> assume Hk: "H k"
  have "continuous_on (closure {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    using c2 Hk by (simp add: sde_c2_md_def)
  then have "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    by (rule continuous_on_subset) (rule closure_subset)
  then show "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl (SdL_fun \<phi>) (put\<^bsub>x\<^esub> k v) \<omega>)"
    by (simp add: SdL_fun.rep_eq continuous_on_ereal)
qed

definition SDE :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
  "SDE x b \<sigma> H = dflow (SDE_time x b \<sigma> H)"

lemma dfdia_dSDE_md: "0 \<le> f \<Longrightarrow> SdL_fdia (SDE x b \<sigma> H) f = \<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f"
  unfolding SDE_def by (rule dfdia_dflow[OF SDE_md_starts])

lemma dSDE_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k"
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "app_sdl (SdL_fdia (SDE x b \<sigma> H) f) k \<omega> \<le> l"
  unfolding dfdia_app SDE_def states_dflow[OF SDE_md_starts]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE_time x b \<sigma> H) k t \<omega> = Some v"
  obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v = put\<^bsub>x\<^esub> k u"
    using SDE_md_process_closure[OF x Hk t(2)] by blast
  then show "app_sdl f v \<omega> \<le> l" using f by simp
qed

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

end

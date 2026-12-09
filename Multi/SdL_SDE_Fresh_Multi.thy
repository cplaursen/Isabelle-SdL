theory SdL_SDE_Fresh_Multi
  imports SdL_SDE_Rules_Multi "SdL_Fresh.SdL_Fresh_SDE" "SdL_Fresh.SdL_SDE_Rules_MD"
begin

section \<open>Fresh ends of several-driver Euclidean SDE runs\<close>

locale sdl_multi_fresh = sdl_multi_brownian M F W S + sdl_fresh_base M F S \<theta> \<delta> U
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
    and S :: "'s measure" and \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a"
    and U :: "'a \<Rightarrow> real" +
  assumes W_\<theta>: "\<And>i s t \<omega>. 0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow>
        process (W i) t (\<theta> s \<omega>) = process (W i) (s + t) \<omega> - process (W i) s \<omega>"
    and W_\<delta>: "\<And>i t \<omega>. process (W i) t (\<delta> \<omega>) = process (W i) t \<omega>"

context sdl_multi_brownian
begin

text \<open>The reference is chosen for each fixed start. Its lifetime is a stopping time;
  the lifetime of the regularised program agrees with it almost surely at that start.\<close>

definition sde_reference_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> 'v) \<times> ('a \<Rightarrow> ennreal)" where
  "sde_reference_md x b \<sigma> H k = (SOME p. rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)}
    (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i)
    (\<lambda>_. get\<^bsub>x\<^esub> k) (fst p) (snd p))"

lemma sde_reference_md_props:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  shows "rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
    (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k)
    (fst (sde_reference_md x b \<sigma> H k)) (snd (sde_reference_md x b \<sigma> H k))"
  unfolding sde_reference_md_def
  by (rule someI_ex) (use sde_reference_md_exists[OF ok] in \<open>auto intro!: exI[of _ "(_, _)"]\<close>)

definition SDE_ref_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
  "SDE_ref_md x b \<sigma> H = mk_SHP_time (\<lambda>k w.
    if sde_ok_md x b \<sigma> H k then
      (let Y = fst (sde_reference_md x b \<sigma> H k); \<tau> = snd (sde_reference_md x b \<sigma> H k)
       in ((\<lambda>t. if sde_reach_md Y \<tau> t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None), enn2ereal (\<tau> w)))
    else ((\<lambda>t. if t = 0 then Some k else None), 0))"

lemma SDE_ref_md_run:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  defines "Y \<equiv> fst (sde_reference_md x b \<sigma> H k)" and "\<tau> \<equiv> snd (sde_reference_md x b \<sigma> H k)"
  shows "SHP_time (SDE_ref_md x b \<sigma> H) k w = enn2ereal (\<tau> w)"
    and "SHP_process (SDE_ref_md x b \<sigma> H) k t w =
      (if sde_reach_md Y \<tau> t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None)"
proof -
  have rep: "dest_SHP_time (SDE_ref_md x b \<sigma> H) k w =
      ((\<lambda>t. if sde_reach_md Y \<tau> t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None), enn2ereal (\<tau> w))"
    unfolding SDE_ref_md_def Y_def \<tau>_def
    by (subst mk_SHP_time_inverse) (use ok in \<open>auto simp: wb_SHP_def Let_def\<close>)
  show "SHP_time (SDE_ref_md x b \<sigma> H) k w = enn2ereal (\<tau> w)"
    and "SHP_process (SDE_ref_md x b \<sigma> H) k t w =
      (if sde_reach_md Y \<tau> t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None)"
    by (simp_all add: SHP_time.rep_eq SHP_process.rep_eq rep)
qed

lemma SDE_md_end_frontier:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  shows "AE w in M. \<forall>v. SHP_time (SDE_time x b \<sigma> H) k w \<noteq> \<infinity> \<longrightarrow>
    SHP_process (SDE_time x b \<sigma> H) k (real_of_ereal (SHP_time (SDE_time x b \<sigma> H) k w)) w = Some v \<longrightarrow>
    get\<^bsub>x\<^esub> v \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
proof -
  obtain Y \<tau> where ref: "rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
    (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y \<tau>"
    using sde_reference_md_exists[OF ok] by blast
  have x: "vwb_lens x" using ok by (simp add: sde_ok_md_def)
  show ?thesis using SDE_md_ae_ref[OF ok ref]
  proof eventually_elim
    case (elim w)
    show ?case
    proof (intro allI impI)
      let ?t = "enn2real (\<tau> w)"
      fix v assume fin: "SHP_time (SDE_time x b \<sigma> H) k w \<noteq> \<infinity>"
        and v: "SHP_process (SDE_time x b \<sigma> H) k (real_of_ereal (SHP_time (SDE_time x b \<sigma> H) k w)) w = Some v"
      have ft: "\<tau> w < \<infinity>" using elim fin by (auto simp: less_top)
      have et: "ennreal ?t = \<tau> w" using ft by (simp add: less_top)
      have r: "sde_reach_md Y \<tau> ?t w" and veq: "v = put\<^bsub>x\<^esub> k (Y ?t w)"
        using elim v by (auto simp: real_of_ereal_enn2ereal split: if_splits)
      have lim: "((\<lambda>t. Y t w) \<longlongrightarrow> Y ?t w) (at_left ?t)"
        using r et by (simp add: sde_reach_md_def)
      have "Y ?t w \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}"
        using ref ft lim unfolding rmb.ito_lsde_props_multi_md_def by blast
      then show "get\<^bsub>x\<^esub> v \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}" using x by (simp add: veq)
    qed
  qed
qed

end

context sdl_multi_fresh
begin

definition SDE_fresh_time :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp_time" where
  "SDE_fresh_time x b \<sigma> H = clocked \<theta> (SDE_time x b \<sigma> H)"

definition SDE_fresh :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp" where
  "SDE_fresh x b \<sigma> H = dclocked \<theta> (SDE_time x b \<sigma> H)"

lemma SDE_fresh_md_starts: "SHP_starts_time (SDE_fresh_time x b \<sigma> H)"
  using SDE_md_starts[of x b \<sigma> H] by (auto simp: SHP_starts_time_def SDE_fresh_time_def SHP_process_clocked \<theta>_0)

lemma dSDE_fresh_eq: "SDE_fresh x b \<sigma> H = dflow (SDE_fresh_time x b \<sigma> H)"
  by (simp add: SDE_fresh_def SDE_fresh_time_def dclocked_eq)

end

context sdl_multi_fresh
begin

lemma fresh_end_SDE_md:
  assumes ok: "sde_ok_md x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. fresh_end P (clocked \<theta> (SDE_time x b \<sigma> H)) k"
proof -
  let ?Y = "fst (sde_reference_md x b \<sigma> H k)" and ?\<tau> = "snd (sde_reference_md x b \<sigma> H k)"
    and ?F = "ito_augment M F"
  interpret A: relative_multi_brownian M ?F W
    by (rule relative_multi_brownian_ito_augment) unfold_locales
  note ref = sde_reference_md_props[OF ok]
  have st: "ito_stopping_time M ?F ?\<tau>" and pr: "progressive_process M ?F 0 ?Y"
    and pos: "\<And>w. 0 < ?\<tau> w" and cont: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < ?\<tau> w} (\<lambda>t. ?Y t w)"
    using ref unfolding rmb.ito_lsde_props_multi_md_def by blast+
  have x: "vwb_lens x" using ok by (simp add: sde_ok_md_def)
  have kS: "k \<in> space S" using measurable_space[OF put, of "get\<^bsub>x\<^esub> k"] x by simp
  have fe: "fresh_end (ito_pre_sigma M ?F ?\<tau>) (clocked \<theta> (SDE_ref_md x b \<sigma> H)) k"
    by (rule fresh_end_clocked_run_drv[OF A.component[of undefined] A.source st pr pos cont put])
      (rule SDE_ref_md_run[OF ok, simplified])+
  have ae: "AE w in M. SHP_time (SDE_time x b \<sigma> H) k w = SHP_time (SDE_ref_md x b \<sigma> H) k w \<and>
      (\<forall>t. SHP_process (SDE_time x b \<sigma> H) k t w = SHP_process (SDE_ref_md x b \<sigma> H) k t w)"
    using SDE_md_ae_ref[OF ok ref] by eventually_elim (simp add: SDE_ref_md_run[OF ok, simplified])
  have "fresh_end (ito_pre_sigma M ?F ?\<tau>) (clocked \<theta> (SDE_time x b \<sigma> H)) k"
    by (rule fresh_end_clocked_null[OF fe null_sets_ito_pre_sigma_augment[OF st] ae
        SDE_md_time_measurable_at[OF x kS] SDE_md_process_measurable_at[OF x put]])
  then show ?thesis by blast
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

end

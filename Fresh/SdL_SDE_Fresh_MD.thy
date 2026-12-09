theory SdL_SDE_Fresh_MD
  imports SHP_Fresh_Time "SdL_SDE.SdL_SDE_Ville_MD"
begin

section \<open>Fresh ends of several-driver Euclidean SDE runs\<close>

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

section \<open>Fresh ends of Euclidean SDE runs\<close>

context sdl_brownian
begin

text \<open>The reference is chosen for each fixed start. Its lifetime is a stopping time;
  the lifetime of the regularised program agrees with it almost surely at that start.\<close>

definition sde_reference_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> 'v) \<times> ('a \<Rightarrow> ennreal)" where
  "sde_reference_md x b \<sigma> H k = (SOME p. ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)}
    (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ())
    (\<lambda>_. get\<^bsub>x\<^esub> k) (fst p) (snd p))"

lemma sde_reference_md_props:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  shows "ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
    (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k)
    (fst (sde_reference_md x b \<sigma> H k)) (snd (sde_reference_md x b \<sigma> H k))"
  unfolding sde_reference_md_def
  by (rule someI_ex) (use sde_reference_md_exists[OF ok] in \<open>auto intro!: exI[of _ "(_, _)"]\<close>)

definition SDE_ref_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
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
  obtain Y \<tau> where ref: "ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
    (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y \<tau>"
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
        using ref ft lim unfolding ito_lsde_props_md_def by blast
      then show "get\<^bsub>x\<^esub> v \<in> frontier {u. H (put\<^bsub>x\<^esub> k u)}" using x by (simp add: veq)
    qed
  qed
qed

end

context sdl_fresh
begin

lemma fresh_end_SDE_md:
  assumes ok: "sde_ok_md x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. fresh_end P (clocked \<theta> (SDE_time x b \<sigma> H)) k"
proof -
  let ?Y = "fst (sde_reference_md x b \<sigma> H k)" and ?\<tau> = "snd (sde_reference_md x b \<sigma> H k)"
    and ?F = "ito_augment M F"
  note ref = sde_reference_md_props[OF ok]
  have st: "ito_stopping_time M ?F ?\<tau>" and pr: "progressive_process M ?F 0 ?Y"
    and pos: "\<And>w. 0 < ?\<tau> w" and cont: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < ?\<tau> w} (\<lambda>t. ?Y t w)"
    using ref unfolding ito_lsde_props_md_def by blast+
  have x: "vwb_lens x" using ok by (simp add: sde_ok_md_def)
  have kS: "k \<in> space S" using measurable_space[OF put, of "get\<^bsub>x\<^esub> k"] x by simp
  have fe: "fresh_end (ito_pre_sigma M ?F ?\<tau>) (clocked \<theta> (SDE_ref_md x b \<sigma> H)) k"
    by (rule fresh_end_clocked_run[OF st pr pos cont put]) (rule SDE_ref_md_run[OF ok, simplified])+
  have ae: "AE w in M. SHP_time (SDE_time x b \<sigma> H) k w = SHP_time (SDE_ref_md x b \<sigma> H) k w \<and>
      (\<forall>t. SHP_process (SDE_time x b \<sigma> H) k t w = SHP_process (SDE_ref_md x b \<sigma> H) k t w)"
    using SDE_md_ae_ref[OF ok ref] by eventually_elim (simp add: SDE_ref_md_run[OF ok, simplified])
  have "fresh_end (ito_pre_sigma M ?F ?\<tau>) (clocked \<theta> (SDE_time x b \<sigma> H)) k"
    by (rule fresh_end_clocked_null[OF fe null_sets_ito_pre_sigma_augment[OF st] ae
        SDE_md_time_measurable_at[OF x kS] SDE_md_process_measurable_at[OF x put]])
  then show ?thesis by blast
qed

lemma fresh_end_SDE:
  assumes ok: "sde_ok x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "\<exists>P. fresh_end P (SDE_fresh1_time x b \<sigma> H) k"
  using fresh_end_SDE_md[OF sde_ok_md_real[THEN iffD2, OF ok] put] by (simp add: SDE_fresh_time_def)

end

end

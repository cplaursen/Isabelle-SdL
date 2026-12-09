theory SdL_SDE_Sem_MD
  imports SdL_SDE_Kernel_MD
begin

section \<open>The several-driver Euclidean SDE program\<close>

text \<open>This is the program @{text SDE} of the logic, after the switch to the Euclidean
  program (SOUNDNESS #39). Its lemma names keep the earlier suffix: the lemmas with the prefix SDE_md_, the suffix _md
  and @{text SHP_process_SDE_md} now talk about @{text SDE}. The scalar
  program of @{text SdL_SDE_sem} is @{text SDE_sc}. The abbreviation @{text SDE1} restricts
  @{text SDE} to a real coordinate with a scalar diffusion.

  The selected pair is regularised only in time. Invalid data and bad paths stop
  immediately in the initial state. A positive finite lifetime is reached only when
  the trajectory has a left limit there.\<close>

context sdl_multi_brownian
begin

abbreviation sde_reg_md where
  "sde_reg_md x b \<sigma> H k \<equiv> pflow_reg (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k)"

abbreviation sde_left_md where
  "sde_left_md x b \<sigma> H k \<equiv> pflow_left (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k))
    (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k)"

definition sde_good_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
  "sde_good_md x b \<sigma> H k w \<longleftrightarrow> sde_ok_md x b \<sigma> H k \<and>
    pflow_good (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_. fst (sde_slice_kernel_md x b \<sigma> H k))
      (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k) w"

definition sde_T_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> ennreal" where
  "sde_T_md x b \<sigma> H k w =
    (if sde_good_md x b \<sigma> H k w then snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w else 0)"

definition sde_Y_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "sde_Y_md x b \<sigma> H k t w =
    (if sde_good_md x b \<sigma> H k w then
      if ennreal t < sde_T_md x b \<sigma> H k w then sde_reg_md x b \<sigma> H k t w else sde_left_md x b \<sigma> H k w
     else get\<^bsub>x\<^esub> k)"

lemma sde_T_md_pos:
  "0 < sde_T_md x b \<sigma> H k w \<longleftrightarrow> sde_good_md x b \<sigma> H k w"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  then have "0 < snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w"
    unfolding sde_good_md_def pflow_good_def by blast
  with True show ?thesis by (simp add: sde_T_md_def)
qed (simp add: sde_T_md_def)

lemma sde_Y_md_zero: "sde_Y_md x b \<sigma> H k 0 w = get\<^bsub>x\<^esub> k"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  from True have "pflow_good (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w"
    by (simp add: sde_good_md_def)
  from pflow_good_zero[OF this] True show ?thesis by (simp add: sde_Y_md_def sde_T_md_pos)
qed (simp add: sde_Y_md_def)

lemma sde_Y_md_continuous:
  "continuous_on {t. 0 \<le> t \<and> ennreal t < sde_T_md x b \<sigma> H k w} (\<lambda>t. sde_Y_md x b \<sigma> H k t w)"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  have g: "pflow_good (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w"
    using True by (simp add: sde_good_md_def)
  have T: "sde_T_md x b \<sigma> H k w = snd ?K (get\<^bsub>x\<^esub> k) w" using True by (simp add: sde_T_md_def)
  show ?thesis unfolding T
    by (rule continuous_on_cong[THEN iffD1, OF refl _ pflow_good_continuous[OF g]])
      (simp add: True T sde_Y_md_def)
next
  case False
  then show ?thesis by (simp add: sde_Y_md_def[abs_def])
qed

lemma sde_Y_md_domain:
  assumes "0 \<le> t" "ennreal t < sde_T_md x b \<sigma> H k w"
  shows "H (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w))"
proof -
  have "0 \<le> ennreal t" by simp
  from order_le_less_trans[OF this assms(2)] have good: "sde_good_md x b \<sigma> H k w"
    by (rule sde_T_md_pos[THEN iffD1])
  have op: "open {v. H (put\<^bsub>x\<^esub> k v)}"
    using good unfolding sde_good_md_def sde_ok_md_def sde_open_def by blast
  let ?G = "\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}"
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  have g: "pflow_good ?G (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w"
    using good by (simp add: sde_good_md_def)
  have lt: "ennreal t < snd ?K (get\<^bsub>x\<^esub> k) w" using assms(2) good by (simp add: sde_T_md_def)
  from pflow_good_in_domain[where G = ?G and p = "()", OF op g assms(1) lt]
  show ?thesis using good assms(2) by (simp add: sde_Y_md_def)
qed

lemma sde_Y_md_closure:
  assumes good: "sde_good_md x b \<sigma> H k w"
    and r: "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w"
  shows "sde_Y_md x b \<sigma> H k t w \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
proof -
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H k s w"
  let ?T = "sde_T_md x b \<sigma> H k w"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
  have t0: "0 \<le> t" using r by (simp add: sde_reach_md_def)
  show ?thesis
  proof (cases "ennreal t < ?T")
    case True
    show ?thesis using sde_Y_md_domain[OF t0 True] closure_subset[of ?G] by blast
  next
    case False
    with r have et: "ennreal t = ?T" and lim: "(?Y \<longlongrightarrow> ?Y t) (at_left t)"
      unfolding sde_reach_md_def by blast+
    have tp: "0 < t" using t0 et sde_T_md_pos[THEN iffD2, OF good] by (cases "t = 0") auto
    have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
      using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
    then have ev: "eventually (\<lambda>s. ?Y s \<in> closure ?G) (at_left t)"
    proof (rule eventually_mono)
      fix s assume "0 < s \<and> s < t"
      then have "0 \<le> s" "ennreal s < ?T" by (auto simp: et[symmetric] ennreal_lessI)
      from sde_Y_md_domain[OF this] closure_subset[of ?G] show "?Y s \<in> closure ?G" by blast
    qed
    show ?thesis by (rule Lim_in_closed_set[OF closed_closure ev _ lim]) simp
  qed
qed

definition SDE_time :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
  "SDE_time x b \<sigma> H = mk_SHP_time (\<lambda>k w.
    ((\<lambda>t. if sde_good_md x b \<sigma> H k w then
      if sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w
      then Some (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)) else None
      else if t = 0 then Some k else None), enn2ereal (sde_T_md x b \<sigma> H k w)))"

lemma SDE_md_rep:
  "dest_SHP_time (SDE_time x b \<sigma> H) = (\<lambda>k w.
    ((\<lambda>t. if sde_good_md x b \<sigma> H k w then
      if sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w
      then Some (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)) else None
      else if t = 0 then Some k else None), enn2ereal (sde_T_md x b \<sigma> H k w)))"
  unfolding SDE_time_def by (rule mk_SHP_time_inverse) (auto simp: wb_SHP_def)

lemma SHP_process_SDE_md:
  "SHP_process (SDE_time x b \<sigma> H) k t w = (if sde_good_md x b \<sigma> H k w then
     if sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w
     then Some (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)) else None
     else if t = 0 then Some k else None)"
  by (simp add: SHP_process.rep_eq SDE_md_rep)

lemma SHP_time_SDE_md:
  "SHP_time (SDE_time x b \<sigma> H) k w = enn2ereal (sde_T_md x b \<sigma> H k w)"
  by (simp add: SHP_time.rep_eq SDE_md_rep)

lemma SDE_md_stop_zero:
  assumes "\<not> sde_good_md x b \<sigma> H k w"
  shows "SHP_time (SDE_time x b \<sigma> H) k w = 0"
    and "SHP_process (SDE_time x b \<sigma> H) k t w = (if t = 0 then Some k else None)"
  using assms by (simp_all add: SHP_time_SDE_md SHP_process_SDE_md sde_T_md_def zero_ennreal.rep_eq)

lemma SDE_md_starts: "SHP_starts_time (SDE_time x b \<sigma> H)"
  unfolding SHP_starts_time_def
proof (intro allI)
  fix k w
  show "SHP_process (SDE_time x b \<sigma> H) k 0 w = Some k"
  proof (cases "sde_good_md x b \<sigma> H k w")
    case True
    then have "vwb_lens x" by (simp add: sde_good_md_def sde_ok_md_def)
    moreover have "0 < sde_T_md x b \<sigma> H k w" by (rule sde_T_md_pos[THEN iffD2, OF True])
    ultimately show ?thesis using True by (simp add: SHP_process_SDE_md sde_reach_md_def sde_Y_md_zero)
  qed (simp add: SHP_process_SDE_md)
qed

lemma SDE_md_process_closure:
  assumes x: "vwb_lens x" and Hk: "H k" and Y: "SHP_process (SDE_time x b \<sigma> H) k t w = Some z"
  shows "\<exists>v\<in>closure {u. H (put\<^bsub>x\<^esub> k u)}. z = put\<^bsub>x\<^esub> k v"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  with Y have "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w"
    "z = put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)" by (auto simp: SHP_process_SDE_md split: if_splits)
  from sde_Y_md_closure[OF True this(1)] this(2) show ?thesis by blast
next
  case False
  with Y have "z = k" by (auto simp: SHP_process_SDE_md split: if_splits)
  moreover from x Hk have "get\<^bsub>x\<^esub> k \<in> closure {u. H (put\<^bsub>x\<^esub> k u)}"
    by (intro closure_subset[THEN subsetD]) simp
  ultimately show ?thesis using x by (intro bexI[where x = "get\<^bsub>x\<^esub> k"]) simp_all
qed

lemma SDE_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k" and l: "0 \<le> l"
    and f: "\<And>v. v \<in> closure {u. H (put\<^bsub>x\<^esub> k u)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) w \<le> l"
  shows "(\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f) k w \<le> l"
  unfolding fdia_eq_Sup_val
proof (rule Sup_least, safe)
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (SDE_time x b \<sigma> H) k w"
  show "fdia_val (SDE_time x b \<sigma> H) f k t w \<le> l"
    using l SDE_md_process_closure[where H = H, OF x Hk, of b \<sigma> t w] f
    by (cases "SHP_process (SDE_time x b \<sigma> H) k t w") (auto simp: fdia_val_def)
qed

lemma SDE_md_rcont:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_time_rcont (SDE_time x b \<sigma> H) f"
  unfolding shp_time_rcont_def
proof (intro allI impI)
  fix k \<omega> and t :: real
  assume t: "0 \<le> t" "ereal t < SHP_time (SDE_time x b \<sigma> H) k \<omega>"
  let ?\<zeta> = "sde_T_md x b \<sigma> H k \<omega>" and ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H k s \<omega>"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?g = "\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>"
  have tz: "ennreal t < ?\<zeta>"
    using t by (simp add: SHP_time_SDE_md ereal_less_enn2ereal)
  have "0 \<le> ennreal t" by simp
  from order_le_less_trans[OF this tz] have good: "sde_good_md x b \<sigma> H k \<omega>"
    by (rule sde_T_md_pos[THEN iffD1])
  define D where "D = {s. 0 \<le> s \<and> ennreal s < ?\<zeta>}"
  have Ycont: "continuous_on D ?Y" unfolding D_def by (rule sde_Y_md_continuous)
  have YG: "\<And>s. s \<in> D \<Longrightarrow> ?Y s \<in> ?G" unfolding D_def using sde_Y_md_domain by blast
  have gcont: "continuous_on ?G ?g"
    using f good by (simp add: sde_good_md_def sde_ok_md_def)
  have comp: "continuous_on D (\<lambda>s. ?g (?Y s))"
    by (rule continuous_on_compose2[OF gcont Ycont]) (use YG in blast)
  have tD: "t \<in> D" using t tz by (simp add: D_def)
  have ev: "eventually (\<lambda>s. s \<in> D) (at_right t)"
  proof -
    have e1: "\<forall>\<^sub>F s in at_right t. ennreal s < ?\<zeta>"
      by (rule order_tendstoD(2)[OF tendsto_ennrealI[OF tendsto_ident_at] tz])
    show ?thesis
      using eventually_conj[OF e1 eventually_at_right_less[of t]] t(1) unfolding D_def
      by (auto elim!: eventually_mono)
  qed
  have le: "at_right t \<le> at t within D"
  proof (rule filter_leI)
    fix P assume "eventually P (at t within D)"
    then show "eventually P (at_right t)"
      using ev unfolding eventually_at_filter by eventually_elim auto
  qed
  have "continuous (at t within D) (\<lambda>s. ?g (?Y s))"
    using comp tD by (simp add: continuous_on_eq_continuous_within)
  then have c: "continuous (at_right t) (\<lambda>s. ?g (?Y s))"
    using le unfolding continuous_within by (rule tendsto_mono[rotated])
  have E: "eventually (\<lambda>s. ?g (?Y s) = fdia_val (SDE_time x b \<sigma> H) f k s \<omega>) (at_right t)"
    using ev by (rule eventually_mono) (use good in \<open>auto simp: D_def fdia_val_def SHP_process_SDE_md sde_reach_md_def\<close>)
  have V: "fdia_val (SDE_time x b \<sigma> H) f k t \<omega> = ?g (?Y t)"
    using tD good by (auto simp: D_def fdia_val_def SHP_process_SDE_md sde_reach_md_def)
  show "continuous (at_right t) (\<lambda>s. fdia_val (SDE_time x b \<sigma> H) f k s \<omega>)"
    unfolding continuous_within V using c E unfolding continuous_within by (rule Lim_transform_eventually)
qed

section \<open>Agreement at a fixed start\<close>

lemma sde_ok_md_slice:
  assumes "sde_ok_md x b \<sigma> H k"
  shows "open {v. H (put\<^bsub>x\<^esub> k v)}"
    and "\<And>i. ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
    and "get\<^bsub>x\<^esub> k \<in> {v. H (put\<^bsub>x\<^esub> k v)}"
  using assms by (auto simp: sde_ok_md_def sde_open_def intro: sde_coeffs_md_ito_lsde)

lemma sde_reference_md_exists:
  assumes "sde_ok_md x b \<sigma> H k"
  shows "\<exists>Y Z. rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
    (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
proof -
  have sl: "open {v. H (put\<^bsub>x\<^esub> k v)}" "\<And>i. ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)" "get\<^bsub>x\<^esub> k \<in> {v. H (put\<^bsub>x\<^esub> k v)}"
    using sde_ok_md_slice[OF assms] by blast+
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  show ?thesis
    by (rule rmb.ito_lsde_props_multi_md_exist[OF sl(1,2) _ compact_sing[of "get\<^bsub>x\<^esub> k"]])
      (use sl(3) in \<open>auto simp: measurable_const\<close>)
qed

lemma sde_run_md_good_AE:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  obtains Y Z where "rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
    and "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y t w)"
proof -
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?K = "sde_slice_kernel_md x b \<sigma> H k"
  have x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" and v: "H (put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k))"
    using ok by (simp_all add: sde_ok_md_def)
  obtain Y Z where props: "rmb.ito_lsde_props_multi_md ?G (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
    and ae: "AE w in M. snd ?K (get\<^bsub>x\<^esub> k) w = Z w \<and>
      pflow_good (\<lambda>_::unit. ?G) (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_reg_md x b \<sigma> H k t w = Y t w)"
    using sde_slice_kernel_md_good_AE[OF x co op v] by blast
  show thesis
  proof (rule that[OF props])
    show "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y t w)"
      using ae by eventually_elim (simp add: ok sde_good_md_def sde_T_md_def sde_Y_md_def)
  qed
qed

lemma sde_run_md_ae_ref:
  assumes ok: "sde_ok_md x b \<sigma> H k"
    and ref: "rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
  shows "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z w \<and>
    (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y t w)"
proof -
  obtain Y' Z' where props: "rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y' Z'"
    and ae: "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z' w \<and>
      (\<forall>t\<ge>0. ennreal t < Z' w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y' t w)"
    by (rule sde_run_md_good_AE[OF ok])
  have sl2: "\<And>i. ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)" using sde_ok_md_slice[OF ok] by blast
  have L2: "integrable M (\<lambda>_. (norm (get\<^bsub>x\<^esub> k))^2)"
    using prob_space.finite_measure[OF sdl_prob_space] by (simp add: finite_measure.integrable_const)
  have "AE w in M. Z' w = Z w \<and> (\<forall>t\<ge>0. ennreal t < Z' w \<longrightarrow> Y' t w = Y t w)"
    by (rule rmb.ito_lsde_props_multi_md_unique[OF sde_ok_md_slice(1)[OF ok] sl2 L2 props ref])
  with ae show ?thesis by eventually_elim auto
qed

lemma sde_Y_md_left:
  assumes good: "sde_good_md x b \<sigma> H k w" and t0: "0 \<le> t" and et: "ennreal t = sde_T_md x b \<sigma> H k w"
    and lim: "((\<lambda>s. sde_Y_md x b \<sigma> H k s w) \<longlongrightarrow> l) (at_left t)"
  shows "sde_Y_md x b \<sigma> H k t w = l"
proof -
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  let ?L = "snd ?K (get\<^bsub>x\<^esub> k) w"
  have T: "sde_T_md x b \<sigma> H k w = ?L" using good by (simp add: sde_T_md_def)
  have pos: "0 < ?L" using sde_T_md_pos[THEN iffD2, OF good] by (simp add: T)
  have fin: "?L < \<infinity>" and tL: "enn2real ?L = t" using et[symmetric, unfolded T] t0 by simp_all
  have tp: "0 < t" unfolding tL[symmetric] using pos fin by (simp add: enn2real_positive_iff)
  have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
    using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
  then have ev: "eventually (\<lambda>s. sde_Y_md x b \<sigma> H k s w = sde_reg_md x b \<sigma> H k s w) (at_left t)"
    by (rule eventually_mono) (simp add: good et[symmetric] ennreal_lessI sde_Y_md_def)
  have "((\<lambda>s. sde_reg_md x b \<sigma> H k s w) \<longlongrightarrow> l) (at_left (enn2real ?L))"
    using tendsto_cong[OF ev] lim by (simp add: tL)
  from pflow_left_eq[where \<zeta> = "\<lambda>_::unit. snd ?K" and p = "()" and x = "get\<^bsub>x\<^esub> k" and w = w,
      OF pos fin this]
  show ?thesis using et good by (simp add: sde_Y_md_def)
qed

text \<open>The reference in this theorem is any genuine fixed-start solution. There is no
  selection across starts and no substitution of a random start in an almost-sure fact.\<close>

lemma SDE_md_ae_ref:
  assumes ok: "sde_ok_md x b \<sigma> H k"
    and ref: "rmb.ito_lsde_props_multi_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
  shows "AE w in M. SHP_time (SDE_time x b \<sigma> H) k w = enn2ereal (Z w) \<and>
    (\<forall>t. SHP_process (SDE_time x b \<sigma> H) k t w =
      (if sde_reach_md Y Z t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None))"
  using sde_run_md_ae_ref[OF ok ref]
proof eventually_elim
  case (elim w)
  let ?Y = "sde_Y_md x b \<sigma> H k" and ?T = "sde_T_md x b \<sigma> H k"
  have good: "sde_good_md x b \<sigma> H k w" and T: "?T w = Z w"
    and eq: "\<And>s. 0 \<le> s \<Longrightarrow> ennreal s < Z w \<Longrightarrow> ?Y s w = Y s w"
    using elim by blast+
  have pos: "0 < Z w" using ref unfolding rmb.ito_lsde_props_multi_md_def by blast
  have run: "SHP_process (SDE_time x b \<sigma> H) k t w =
      (if sde_reach_md Y Z t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None)" for t
  proof (cases "0 \<le> t \<and> ennreal t = Z w")
    case False
    then show ?thesis using eq by (auto simp: good T SHP_process_SDE_md sde_reach_md_def)
  next
    case True
    then have t0: "0 \<le> t" and et: "ennreal t = Z w" by blast+
    have fin: "Z w < \<infinity>" and tz: "enn2real (Z w) = t" using et[symmetric] t0 by simp_all
    have tp: "0 < t" using pos et t0 by (cases "t = 0") auto
    have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
      using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
    then have ev: "eventually (\<lambda>s. ?Y s w = Y s w) (at_left t)"
      by (rule eventually_mono) (simp add: eq et[symmetric] ennreal_lessI)
    have cong: "((\<lambda>s. ?Y s w) \<longlongrightarrow> a) (at_left t) \<longleftrightarrow> ((\<lambda>s. Y s w) \<longlongrightarrow> a) (at_left t)" for a
      by (rule tendsto_cong[OF ev])
    have Yl: "?Y t w = l" if "((\<lambda>s. ?Y s w) \<longlongrightarrow> l) (at_left t)" for l
      by (rule sde_Y_md_left[OF good t0 et[folded T] that])
    have ref_l: "Y t w = l" if "((\<lambda>s. Y s w) \<longlongrightarrow> l) (at_left t)" for l
      using ref fin that tz unfolding rmb.ito_lsde_props_multi_md_def by metis
    show ?thesis
    proof (cases "((\<lambda>s. Y s w) \<longlongrightarrow> Y t w) (at_left t)")
      case True
      then have y: "?Y t w = Y t w" using cong Yl by blast
      show ?thesis using True y cong[of "Y t w"] t0 et by (simp add: SHP_process_SDE_md good sde_reach_md_def T)
    next
      case False
      then have "\<not> ((\<lambda>s. ?Y s w) \<longlongrightarrow> ?Y t w) (at_left t)" using cong ref_l by metis
      then show ?thesis using False t0 et by (simp add: SHP_process_SDE_md good sde_reach_md_def T)
    qed
  qed
  show ?case using T run by (simp add: SHP_time_SDE_md)
qed

end


section \<open>The one-driver Euclidean SDE program\<close>

text \<open>This is the program @{text SDE} of the logic, after the switch to the Euclidean
  program (SOUNDNESS #39). Its lemma names keep the earlier suffix: the lemmas with the prefix SDE_md_, the suffix _md
  and @{text SHP_process_SDE_md} now talk about @{text SDE}. The scalar
  program of @{text SdL_SDE_sem} is @{text SDE_sc}. The abbreviation @{text SDE1} restricts
  @{text SDE} to a real coordinate with a scalar diffusion.

  The selected pair is regularised only in time. Invalid data and bad paths stop
  immediately in the initial state. A positive finite lifetime is reached only when
  the trajectory has a left limit there.\<close>

context sdl_brownian
begin

abbreviation sde_reg_md where
  "sde_reg_md x b \<sigma> H k \<equiv> pflow_reg (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k)"

abbreviation sde_left_md where
  "sde_left_md x b \<sigma> H k \<equiv> pflow_left (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k))
    (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k)"

definition sde_good_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
  "sde_good_md x b \<sigma> H k w \<longleftrightarrow> sde_ok_md x b \<sigma> H k \<and>
    pflow_good (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_. fst (sde_slice_kernel_md x b \<sigma> H k))
      (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k) w"

definition sde_T_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> ennreal" where
  "sde_T_md x b \<sigma> H k w =
    (if sde_good_md x b \<sigma> H k w then snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w else 0)"

definition sde_Y_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v" where
  "sde_Y_md x b \<sigma> H k t w =
    (if sde_good_md x b \<sigma> H k w then
      if ennreal t < sde_T_md x b \<sigma> H k w then sde_reg_md x b \<sigma> H k t w else sde_left_md x b \<sigma> H k w
     else get\<^bsub>x\<^esub> k)"

lemma sde_T_md_pos:
  "0 < sde_T_md x b \<sigma> H k w \<longleftrightarrow> sde_good_md x b \<sigma> H k w"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  then have "0 < snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w"
    unfolding sde_good_md_def pflow_good_def by blast
  with True show ?thesis by (simp add: sde_T_md_def)
qed (simp add: sde_T_md_def)

lemma sde_Y_md_zero: "sde_Y_md x b \<sigma> H k 0 w = get\<^bsub>x\<^esub> k"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  from True have "pflow_good (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w"
    by (simp add: sde_good_md_def)
  from pflow_good_zero[OF this] True show ?thesis by (simp add: sde_Y_md_def sde_T_md_pos)
qed (simp add: sde_Y_md_def)

lemma sde_Y_md_continuous:
  "continuous_on {t. 0 \<le> t \<and> ennreal t < sde_T_md x b \<sigma> H k w} (\<lambda>t. sde_Y_md x b \<sigma> H k t w)"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  have g: "pflow_good (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w"
    using True by (simp add: sde_good_md_def)
  have T: "sde_T_md x b \<sigma> H k w = snd ?K (get\<^bsub>x\<^esub> k) w" using True by (simp add: sde_T_md_def)
  show ?thesis unfolding T
    by (rule continuous_on_cong[THEN iffD1, OF refl _ pflow_good_continuous[OF g]])
      (simp add: True T sde_Y_md_def)
next
  case False
  then show ?thesis by (simp add: sde_Y_md_def[abs_def])
qed

lemma sde_Y_md_domain:
  assumes "0 \<le> t" "ennreal t < sde_T_md x b \<sigma> H k w"
  shows "H (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w))"
proof -
  have "0 \<le> ennreal t" by simp
  from order_le_less_trans[OF this assms(2)] have good: "sde_good_md x b \<sigma> H k w"
    by (rule sde_T_md_pos[THEN iffD1])
  have op: "open {v. H (put\<^bsub>x\<^esub> k v)}"
    using good unfolding sde_good_md_def sde_ok_md_def sde_open_def by blast
  let ?G = "\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}"
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  have g: "pflow_good ?G (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w"
    using good by (simp add: sde_good_md_def)
  have lt: "ennreal t < snd ?K (get\<^bsub>x\<^esub> k) w" using assms(2) good by (simp add: sde_T_md_def)
  from pflow_good_in_domain[where G = ?G and p = "()", OF op g assms(1) lt]
  show ?thesis using good assms(2) by (simp add: sde_Y_md_def)
qed

lemma sde_Y_md_closure:
  assumes good: "sde_good_md x b \<sigma> H k w"
    and r: "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w"
  shows "sde_Y_md x b \<sigma> H k t w \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
proof -
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H k s w"
  let ?T = "sde_T_md x b \<sigma> H k w"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
  have t0: "0 \<le> t" using r by (simp add: sde_reach_md_def)
  show ?thesis
  proof (cases "ennreal t < ?T")
    case True
    show ?thesis using sde_Y_md_domain[OF t0 True] closure_subset[of ?G] by blast
  next
    case False
    with r have et: "ennreal t = ?T" and lim: "(?Y \<longlongrightarrow> ?Y t) (at_left t)"
      unfolding sde_reach_md_def by blast+
    have tp: "0 < t" using t0 et sde_T_md_pos[THEN iffD2, OF good] by (cases "t = 0") auto
    have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
      using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
    then have ev: "eventually (\<lambda>s. ?Y s \<in> closure ?G) (at_left t)"
    proof (rule eventually_mono)
      fix s assume "0 < s \<and> s < t"
      then have "0 \<le> s" "ennreal s < ?T" by (auto simp: et[symmetric] ennreal_lessI)
      from sde_Y_md_domain[OF this] closure_subset[of ?G] show "?Y s \<in> closure ?G" by blast
    qed
    show ?thesis by (rule Lim_in_closed_set[OF closed_closure ev _ lim]) simp
  qed
qed

definition SDE_time :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
  "SDE_time x b \<sigma> H = mk_SHP_time (\<lambda>k w.
    ((\<lambda>t. if sde_good_md x b \<sigma> H k w then
      if sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w
      then Some (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)) else None
      else if t = 0 then Some k else None), enn2ereal (sde_T_md x b \<sigma> H k w)))"

abbreviation SDE1_time :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
  "SDE1_time x b \<sigma> H \<equiv> SDE_time x b (\<lambda>k _. \<sigma> k) H"

lemma SDE_md_rep:
  "dest_SHP_time (SDE_time x b \<sigma> H) = (\<lambda>k w.
    ((\<lambda>t. if sde_good_md x b \<sigma> H k w then
      if sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w
      then Some (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)) else None
      else if t = 0 then Some k else None), enn2ereal (sde_T_md x b \<sigma> H k w)))"
  unfolding SDE_time_def by (rule mk_SHP_time_inverse) (auto simp: wb_SHP_def)

lemma SHP_process_SDE_md:
  "SHP_process (SDE_time x b \<sigma> H) k t w = (if sde_good_md x b \<sigma> H k w then
     if sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w
     then Some (put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)) else None
     else if t = 0 then Some k else None)"
  by (simp add: SHP_process.rep_eq SDE_md_rep)

lemma SHP_time_SDE_md:
  "SHP_time (SDE_time x b \<sigma> H) k w = enn2ereal (sde_T_md x b \<sigma> H k w)"
  by (simp add: SHP_time.rep_eq SDE_md_rep)

lemma SDE_md_stop_zero:
  assumes "\<not> sde_good_md x b \<sigma> H k w"
  shows "SHP_time (SDE_time x b \<sigma> H) k w = 0"
    and "SHP_process (SDE_time x b \<sigma> H) k t w = (if t = 0 then Some k else None)"
  using assms by (simp_all add: SHP_time_SDE_md SHP_process_SDE_md sde_T_md_def zero_ennreal.rep_eq)

lemma SDE_md_starts: "SHP_starts_time (SDE_time x b \<sigma> H)"
  unfolding SHP_starts_time_def
proof (intro allI)
  fix k w
  show "SHP_process (SDE_time x b \<sigma> H) k 0 w = Some k"
  proof (cases "sde_good_md x b \<sigma> H k w")
    case True
    then have "vwb_lens x" by (simp add: sde_good_md_def sde_ok_md_def)
    moreover have "0 < sde_T_md x b \<sigma> H k w" by (rule sde_T_md_pos[THEN iffD2, OF True])
    ultimately show ?thesis using True by (simp add: SHP_process_SDE_md sde_reach_md_def sde_Y_md_zero)
  qed (simp add: SHP_process_SDE_md)
qed

lemma SDE_md_process_closure:
  assumes x: "vwb_lens x" and Hk: "H k" and Y: "SHP_process (SDE_time x b \<sigma> H) k t w = Some z"
  shows "\<exists>v\<in>closure {u. H (put\<^bsub>x\<^esub> k u)}. z = put\<^bsub>x\<^esub> k v"
proof (cases "sde_good_md x b \<sigma> H k w")
  case True
  with Y have "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w"
    "z = put\<^bsub>x\<^esub> k (sde_Y_md x b \<sigma> H k t w)" by (auto simp: SHP_process_SDE_md split: if_splits)
  from sde_Y_md_closure[OF True this(1)] this(2) show ?thesis by blast
next
  case False
  with Y have "z = k" by (auto simp: SHP_process_SDE_md split: if_splits)
  moreover from x Hk have "get\<^bsub>x\<^esub> k \<in> closure {u. H (put\<^bsub>x\<^esub> k u)}"
    by (intro closure_subset[THEN subsetD]) simp
  ultimately show ?thesis using x by (intro bexI[where x = "get\<^bsub>x\<^esub> k"]) simp_all
qed

lemma SDE_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k" and l: "0 \<le> l"
    and f: "\<And>v. v \<in> closure {u. H (put\<^bsub>x\<^esub> k u)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) w \<le> l"
  shows "(\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f) k w \<le> l"
  unfolding fdia_eq_Sup_val
proof (rule Sup_least, safe)
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (SDE_time x b \<sigma> H) k w"
  show "fdia_val (SDE_time x b \<sigma> H) f k t w \<le> l"
    using l SDE_md_process_closure[where H = H, OF x Hk, of b \<sigma> t w] f
    by (cases "SHP_process (SDE_time x b \<sigma> H) k t w") (auto simp: fdia_val_def)
qed

lemma SDE_md_rcont:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_time_rcont (SDE_time x b \<sigma> H) f"
  unfolding shp_time_rcont_def
proof (intro allI impI)
  fix k \<omega> and t :: real
  assume t: "0 \<le> t" "ereal t < SHP_time (SDE_time x b \<sigma> H) k \<omega>"
  let ?\<zeta> = "sde_T_md x b \<sigma> H k \<omega>" and ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H k s \<omega>"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?g = "\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>"
  have tz: "ennreal t < ?\<zeta>"
    using t by (simp add: SHP_time_SDE_md ereal_less_enn2ereal)
  have "0 \<le> ennreal t" by simp
  from order_le_less_trans[OF this tz] have good: "sde_good_md x b \<sigma> H k \<omega>"
    by (rule sde_T_md_pos[THEN iffD1])
  define D where "D = {s. 0 \<le> s \<and> ennreal s < ?\<zeta>}"
  have Ycont: "continuous_on D ?Y" unfolding D_def by (rule sde_Y_md_continuous)
  have YG: "\<And>s. s \<in> D \<Longrightarrow> ?Y s \<in> ?G" unfolding D_def using sde_Y_md_domain by blast
  have gcont: "continuous_on ?G ?g"
    using f good by (simp add: sde_good_md_def sde_ok_md_def)
  have comp: "continuous_on D (\<lambda>s. ?g (?Y s))"
    by (rule continuous_on_compose2[OF gcont Ycont]) (use YG in blast)
  have tD: "t \<in> D" using t tz by (simp add: D_def)
  have ev: "eventually (\<lambda>s. s \<in> D) (at_right t)"
  proof -
    have e1: "\<forall>\<^sub>F s in at_right t. ennreal s < ?\<zeta>"
      by (rule order_tendstoD(2)[OF tendsto_ennrealI[OF tendsto_ident_at] tz])
    show ?thesis
      using eventually_conj[OF e1 eventually_at_right_less[of t]] t(1) unfolding D_def
      by (auto elim!: eventually_mono)
  qed
  have le: "at_right t \<le> at t within D"
  proof (rule filter_leI)
    fix P assume "eventually P (at t within D)"
    then show "eventually P (at_right t)"
      using ev unfolding eventually_at_filter by eventually_elim auto
  qed
  have "continuous (at t within D) (\<lambda>s. ?g (?Y s))"
    using comp tD by (simp add: continuous_on_eq_continuous_within)
  then have c: "continuous (at_right t) (\<lambda>s. ?g (?Y s))"
    using le unfolding continuous_within by (rule tendsto_mono[rotated])
  have E: "eventually (\<lambda>s. ?g (?Y s) = fdia_val (SDE_time x b \<sigma> H) f k s \<omega>) (at_right t)"
    using ev by (rule eventually_mono) (use good in \<open>auto simp: D_def fdia_val_def SHP_process_SDE_md sde_reach_md_def\<close>)
  have V: "fdia_val (SDE_time x b \<sigma> H) f k t \<omega> = ?g (?Y t)"
    using tD good by (auto simp: D_def fdia_val_def SHP_process_SDE_md sde_reach_md_def)
  show "continuous (at_right t) (\<lambda>s. fdia_val (SDE_time x b \<sigma> H) f k s \<omega>)"
    unfolding continuous_within V using c E unfolding continuous_within by (rule Lim_transform_eventually)
qed

section \<open>Agreement at a fixed start\<close>

lemma sde_ok_md_slice:
  assumes "sde_ok_md x b \<sigma> H k"
  shows "open {v. H (put\<^bsub>x\<^esub> k v)}"
    and "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ())"
    and "get\<^bsub>x\<^esub> k \<in> {v. H (put\<^bsub>x\<^esub> k v)}"
  using assms by (auto simp: sde_ok_md_def sde_open_def intro: sde_coeffs_md_ito_lsde)

lemma sde_reference_md_exists:
  assumes "sde_ok_md x b \<sigma> H k"
  shows "\<exists>Y Z. ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
    (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
  by (rule ito_lsde_props_md_exist_deterministic[OF sde_ok_md_slice[OF assms]])

lemma sde_run_md_good_AE:
  assumes ok: "sde_ok_md x b \<sigma> H k"
  obtains Y Z where "ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
    and "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y t w)"
proof -
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?K = "sde_slice_kernel_md x b \<sigma> H k"
  have x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" and v: "H (put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k))"
    using ok by (simp_all add: sde_ok_md_def)
  obtain Y Z where props: "ito_lsde_props_md ?G (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
    and ae: "AE w in M. snd ?K (get\<^bsub>x\<^esub> k) w = Z w \<and>
      pflow_good (\<lambda>_::unit. ?G) (\<lambda>_. fst ?K) (\<lambda>_. snd ?K) () (get\<^bsub>x\<^esub> k) w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_reg_md x b \<sigma> H k t w = Y t w)"
    using sde_slice_kernel_md_good_AE[OF x co op v] by blast
  show thesis
  proof (rule that[OF props])
    show "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y t w)"
      using ae by eventually_elim (simp add: ok sde_good_md_def sde_T_md_def sde_Y_md_def)
  qed
qed

lemma sde_run_md_ae_ref:
  assumes ok: "sde_ok_md x b \<sigma> H k"
    and ref: "ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
  shows "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z w \<and>
    (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y t w)"
proof -
  obtain Y' Z' where props: "ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y' Z'"
    and ae: "AE w in M. sde_good_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w = Z' w \<and>
      (\<forall>t\<ge>0. ennreal t < Z' w \<longrightarrow> sde_Y_md x b \<sigma> H k t w = Y' t w)"
    by (rule sde_run_md_good_AE[OF ok])
  have L2: "integrable M (\<lambda>_. (norm (get\<^bsub>x\<^esub> k))^2)"
    using prob_space.finite_measure[OF sdl_prob_space] by (simp add: finite_measure.integrable_const)
  have "AE w in M. Z' w = Z w \<and> (\<forall>t\<ge>0. ennreal t < Z' w \<longrightarrow> Y' t w = Y t w)"
    by (rule ito_lsde_props_md_unique[OF sde_ok_md_slice(1,2)[OF ok] L2 props ref])
  with ae show ?thesis by eventually_elim auto
qed

lemma sde_Y_md_left:
  assumes good: "sde_good_md x b \<sigma> H k w" and t0: "0 \<le> t" and et: "ennreal t = sde_T_md x b \<sigma> H k w"
    and lim: "((\<lambda>s. sde_Y_md x b \<sigma> H k s w) \<longlongrightarrow> l) (at_left t)"
  shows "sde_Y_md x b \<sigma> H k t w = l"
proof -
  let ?K = "sde_slice_kernel_md x b \<sigma> H k"
  let ?L = "snd ?K (get\<^bsub>x\<^esub> k) w"
  have T: "sde_T_md x b \<sigma> H k w = ?L" using good by (simp add: sde_T_md_def)
  have pos: "0 < ?L" using sde_T_md_pos[THEN iffD2, OF good] by (simp add: T)
  have fin: "?L < \<infinity>" and tL: "enn2real ?L = t" using et[symmetric, unfolded T] t0 by simp_all
  have tp: "0 < t" unfolding tL[symmetric] using pos fin by (simp add: enn2real_positive_iff)
  have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
    using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
  then have ev: "eventually (\<lambda>s. sde_Y_md x b \<sigma> H k s w = sde_reg_md x b \<sigma> H k s w) (at_left t)"
    by (rule eventually_mono) (simp add: good et[symmetric] ennreal_lessI sde_Y_md_def)
  have "((\<lambda>s. sde_reg_md x b \<sigma> H k s w) \<longlongrightarrow> l) (at_left (enn2real ?L))"
    using tendsto_cong[OF ev] lim by (simp add: tL)
  from pflow_left_eq[where \<zeta> = "\<lambda>_::unit. snd ?K" and p = "()" and x = "get\<^bsub>x\<^esub> k" and w = w,
      OF pos fin this]
  show ?thesis using et good by (simp add: sde_Y_md_def)
qed

text \<open>The reference in this theorem is any genuine fixed-start solution. There is no
  selection across starts and no substitution of a random start in an almost-sure fact.\<close>

lemma SDE_md_ae_ref:
  assumes ok: "sde_ok_md x b \<sigma> H k"
    and ref: "ito_lsde_props_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. get\<^bsub>x\<^esub> k) Y Z"
  shows "AE w in M. SHP_time (SDE_time x b \<sigma> H) k w = enn2ereal (Z w) \<and>
    (\<forall>t. SHP_process (SDE_time x b \<sigma> H) k t w =
      (if sde_reach_md Y Z t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None))"
  using sde_run_md_ae_ref[OF ok ref]
proof eventually_elim
  case (elim w)
  let ?Y = "sde_Y_md x b \<sigma> H k" and ?T = "sde_T_md x b \<sigma> H k"
  have good: "sde_good_md x b \<sigma> H k w" and T: "?T w = Z w"
    and eq: "\<And>s. 0 \<le> s \<Longrightarrow> ennreal s < Z w \<Longrightarrow> ?Y s w = Y s w"
    using elim by blast+
  have pos: "0 < Z w" using ref unfolding ito_lsde_props_md_def by blast
  have run: "SHP_process (SDE_time x b \<sigma> H) k t w =
      (if sde_reach_md Y Z t w then Some (put\<^bsub>x\<^esub> k (Y t w)) else None)" for t
  proof (cases "0 \<le> t \<and> ennreal t = Z w")
    case False
    then show ?thesis using eq by (auto simp: good T SHP_process_SDE_md sde_reach_md_def)
  next
    case True
    then have t0: "0 \<le> t" and et: "ennreal t = Z w" by blast+
    have fin: "Z w < \<infinity>" and tz: "enn2real (Z w) = t" using et[symmetric] t0 by simp_all
    have tp: "0 < t" using pos et t0 by (cases "t = 0") auto
    have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
      using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
    then have ev: "eventually (\<lambda>s. ?Y s w = Y s w) (at_left t)"
      by (rule eventually_mono) (simp add: eq et[symmetric] ennreal_lessI)
    have cong: "((\<lambda>s. ?Y s w) \<longlongrightarrow> a) (at_left t) \<longleftrightarrow> ((\<lambda>s. Y s w) \<longlongrightarrow> a) (at_left t)" for a
      by (rule tendsto_cong[OF ev])
    have Yl: "?Y t w = l" if "((\<lambda>s. ?Y s w) \<longlongrightarrow> l) (at_left t)" for l
      by (rule sde_Y_md_left[OF good t0 et[folded T] that])
    have ref_l: "Y t w = l" if "((\<lambda>s. Y s w) \<longlongrightarrow> l) (at_left t)" for l
      using ref fin that tz unfolding ito_lsde_props_md_def by metis
    show ?thesis
    proof (cases "((\<lambda>s. Y s w) \<longlongrightarrow> Y t w) (at_left t)")
      case True
      then have y: "?Y t w = Y t w" using cong Yl by blast
      show ?thesis using True y cong[of "Y t w"] t0 et by (simp add: SHP_process_SDE_md good sde_reach_md_def T)
    next
      case False
      then have "\<not> ((\<lambda>s. ?Y s w) \<longlongrightarrow> ?Y t w) (at_left t)" using cong ref_l by metis
      then show ?thesis using False t0 et by (simp add: SHP_process_SDE_md good sde_reach_md_def T)
    qed
  qed
  show ?case using T run by (simp add: SHP_time_SDE_md)
qed

end

end

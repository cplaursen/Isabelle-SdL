theory SdL_SDE_sem
  imports SdL_SDE "Ito_Integral.Ito_Local_Lipschitz_SDE"
begin

section \<open> Semantics of scalar SDE programs \<close>

text \<open> From a fixed initial state @{term k}, @{term "SDE x b \<sigma> H"} solves the scalar SDE on
  the slice @{term "{v. H (put\<^bsub>x\<^esub> k v)}"} with the locally Lipschitz solver of
  @{theory Ito_Integral.Ito_Local_Lipschitz_SDE}, started at @{term "get\<^bsub>x\<^esub> k"}, and
  stops at the exit time from the slice (or at explosion). This discharges the locale
  @{locale sdl_sde}. \<close>

subsection \<open> Coefficients on a slice \<close>

text \<open> The hypothesis @{const sde_coeffs} is exactly @{const ito_lsde_coeffs} on every slice;
  only the sign of the Lipschitz constant needs adjusting. \<close>

lemma sde_coeffs_ito_lsde:
  assumes "sde_coeffs x b \<sigma> H"
  shows "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"
  unfolding ito_lsde_coeffs_def
proof (intro allI impI)
  fix C :: "real set"
  assume C: "compact C" "C \<subseteq> {v. H (put\<^bsub>x\<^esub> k v)}"
  then obtain L where L: "\<forall>u\<in>C. \<forall>v\<in>C.
      \<bar>b (put\<^bsub>x\<^esub> k u) - b (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar> \<and>
      \<bar>\<sigma> (put\<^bsub>x\<^esub> k u) - \<sigma> (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar>"
    using assms unfolding sde_coeffs_def by blast
  have le: "L * \<bar>u - v\<bar> \<le> max L 0 * \<bar>u - v\<bar>" for u v :: real
    by (rule mult_right_mono) auto
  show "\<exists>L. L-lipschitz_on C (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) \<and> L-lipschitz_on C (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"
    using L le by (intro exI[of _ "max L 0"]) (simp add: lipschitz_on_def dist_real_def, meson order_trans)
qed

text \<open> The initial state, the domain and the coefficients are admissible. \<close>

definition sde_ok :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" where
"sde_ok x b \<sigma> H k \<longleftrightarrow> vwb_lens x \<and> sde_coeffs x b \<sigma> H \<and> sde_open x H \<and> H k"

subsection \<open> The chosen solution \<close>

context sdl_brownian
begin

text \<open> The conclusions of @{thm ito_lsde_exists_deterministic}, for the augmented
  filtration @{term "ito_augment M F"}. All of them hold for every outcome. \<close>

definition sde_sol_props ::
  "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> bool"
  where
"sde_sol_props G b \<sigma> x0 Y \<zeta> \<longleftrightarrow>
   ito_lsde_solution M (ito_augment M F) X G (\<lambda>_. x0) b \<sigma> Y \<zeta> \<and>
   ito_stopping_time M (ito_augment M F) \<zeta> \<and>
   progressive_process M (ito_augment M F) 0 Y \<and>
   (\<forall>w. Y 0 w = x0) \<and>
   (\<forall>w. 0 < \<zeta> w) \<and>
   (\<forall>w. continuous_on {t. 0 \<le> t \<and> ennreal t < \<zeta> w} (\<lambda>t. Y t w)) \<and>
   (\<forall>w t. 0 \<le> t \<longrightarrow> ennreal t < \<zeta> w \<longrightarrow> Y t w \<in> G) \<and>
   (\<forall>w t. 0 \<le> t \<longrightarrow> Y t w \<in> closure G) \<and>
   (\<forall>w t. \<zeta> w \<le> ennreal t \<longrightarrow> Y t w = Y (enn2real (\<zeta> w)) w) \<and>
   (\<forall>w l. \<zeta> w < \<infinity> \<longrightarrow> ((\<lambda>t. Y t w) \<longlongrightarrow> l) (at_left (enn2real (\<zeta> w))) \<longrightarrow>
      Y (enn2real (\<zeta> w)) w = l \<and> l \<in> frontier G) \<and>
   (\<forall>w U. \<zeta> w < \<infinity> \<longrightarrow> U \<in> ito_lsde_inner G \<longrightarrow> ito_exit_time Y U w < \<zeta> w) \<and>
   (\<forall>w. \<zeta> w = (\<Squnion>U\<in>ito_lsde_inner G. ito_exit_time Y U w))"

lemma sde_sol_props_iff: "sde_sol_props G b \<sigma> x0 Y \<zeta> \<longleftrightarrow> ito_lsde_props G b \<sigma> (\<lambda>_. x0) Y \<zeta>"
  unfolding sde_sol_props_def ito_lsde_props_def by simp

text \<open> The solutions from all initial values of one slice are taken from a single flow
  of the sliced coefficients (@{thm ito_lsde_flow_exists}), so that they depend jointly
  measurably and continuously on the initial value. \<close>

definition sde_flow :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow>
    (real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<times> (real \<Rightarrow> 'a \<Rightarrow> ennreal)" where
"sde_flow G b \<sigma> = (SOME p. ito_lsde_flow G b \<sigma> (fst p) (snd p))"

lemma sde_flow:
  assumes "open G" "ito_lsde_coeffs G b \<sigma>"
  shows "ito_lsde_flow G b \<sigma> (fst (sde_flow G b \<sigma>)) (snd (sde_flow G b \<sigma>))"
proof -
  obtain \<Phi> \<zeta> where "ito_lsde_flow G b \<sigma> \<Phi> \<zeta>" by (rule ito_lsde_flow_exists[OF assms])
  then show ?thesis
    unfolding sde_flow_def by (rule someI[of "\<lambda>p. ito_lsde_flow G b \<sigma> (fst p) (snd p)" "(\<Phi>, \<zeta>)", simplified])
qed

text \<open> The flow of the slice through @{term k}; it is the same for every state on that slice. \<close>

definition sde_slice_flow :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    (real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<times> (real \<Rightarrow> 'a \<Rightarrow> ennreal)" where
"sde_slice_flow x b \<sigma> H k = sde_flow {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"

lemma sde_slice_flow_put: "vwb_lens x \<Longrightarrow> sde_slice_flow x b \<sigma> H (put\<^bsub>x\<^esub> k v) = sde_slice_flow x b \<sigma> H k"
  by (simp add: sde_slice_flow_def)

text \<open> The path of the moving coordinate and its exit time, from initial state @{term k}. \<close>

definition sde_path :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    real \<Rightarrow> 'a \<Rightarrow> real" where
"sde_path x b \<sigma> H k = fst (sde_slice_flow x b \<sigma> H k) (get\<^bsub>x\<^esub> k)"

definition sde_exit :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    'a \<Rightarrow> ennreal" where
"sde_exit x b \<sigma> H k = snd (sde_slice_flow x b \<sigma> H k) (get\<^bsub>x\<^esub> k)"

lemma sde_path_put: "vwb_lens x \<Longrightarrow> sde_path x b \<sigma> H (put\<^bsub>x\<^esub> k v) = fst (sde_slice_flow x b \<sigma> H k) v"
  and sde_exit_put: "vwb_lens x \<Longrightarrow> sde_exit x b \<sigma> H (put\<^bsub>x\<^esub> k v) = snd (sde_slice_flow x b \<sigma> H k) v"
  by (simp_all add: sde_path_def sde_exit_def sde_slice_flow_put)

lemma sde_slice_flow_ok:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H"
  shows "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
    (fst (sde_slice_flow x b \<sigma> H k)) (snd (sde_slice_flow x b \<sigma> H k))"
  unfolding sde_slice_flow_def
  using assms by (intro sde_flow) (simp_all add: sde_open_def sde_coeffs_ito_lsde)

lemma sde_ok_props:
  assumes "sde_ok x b \<sigma> H k"
  shows "sde_sol_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
           (get\<^bsub>x\<^esub> k) (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)"
proof -
  have "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
    (fst (sde_slice_flow x b \<sigma> H k)) (snd (sde_slice_flow x b \<sigma> H k))"
    using assms by (intro sde_slice_flow_ok) (simp_all add: sde_ok_def)
  moreover have "get\<^bsub>x\<^esub> k \<in> {v. H (put\<^bsub>x\<^esub> k v)}" using assms by (simp add: sde_ok_def)
  ultimately show ?thesis
    unfolding sde_sol_props_iff sde_path_def sde_exit_def ito_lsde_flow_def by blast
qed

subsection \<open> The SDE program \<close>

text \<open> The trajectory reaches the exit time @{term \<zeta>} only when the path has a left limit
  there (which is then its frozen value, on the frontier of the slice). At an explosion,
  or if the path oscillates, the exit state is undefined. Otherwise the frozen value would
  be an arbitrary point of the closure, and the differential rule would fail. \<close>

definition sde_reach :: "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
"sde_reach Y \<zeta> t \<omega> \<longleftrightarrow> 0 \<le> t \<and> (ennreal t < \<zeta> \<omega> \<or>
   (ennreal t = \<zeta> \<omega> \<and> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t)))"

text \<open> With admissible data, the trajectory is the solution before the exit time and, when
  reached, at the exit time; it is undefined afterwards, and the stop time is the exit time
  (@{term \<infinity>} if the solution neither leaves nor explodes). Otherwise the program stops
  immediately in @{term k}. \<close>

text_raw \<open>\DefineSnippet{SDE_def}{\<close>
definition SDE :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
"SDE x b \<sigma> H = mk_SHP (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_exit x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"
text_raw \<open>}%EndSnippet\<close>

lemma SDE_rep: "dest_SHP (SDE x b \<sigma> H) = (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_exit x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"
  unfolding SDE_def by (rule mk_SHP_inverse) (auto simp: wb_SHP_def)

lemma SHP_process_SDE:
  "SHP_process (SDE x b \<sigma> H) k t \<omega> =
   (if sde_ok x b \<sigma> H k
    then (if sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega>
          then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None)
    else (if t = 0 then Some k else None))"
  by (simp add: SHP_process.rep_eq SDE_rep)

lemma SHP_time_SDE:
  "SHP_time (SDE x b \<sigma> H) k \<omega> = (if sde_ok x b \<sigma> H k then enn2ereal (sde_exit x b \<sigma> H k \<omega>) else 0)"
  by (simp add: SHP_time.rep_eq SDE_rep)

text \<open> Comparing real times with the exit time. \<close>

lemma ereal_le_enn2ereal: "0 \<le> t \<Longrightarrow> ereal t \<le> enn2ereal z \<longleftrightarrow> ennreal t \<le> z"
  by (simp add: less_eq_ennreal.rep_eq)

lemma ereal_less_enn2ereal: "0 \<le> t \<Longrightarrow> ereal t < enn2ereal z \<longleftrightarrow> ennreal t < z"
  by (simp add: less_ennreal.rep_eq)

subsection \<open> The pathwise facts of @{locale sdl_sde} \<close>

lemma SDE_starts: "vwb_lens x \<Longrightarrow> SHP_starts (SDE x b \<sigma> H)"
proof -
  assume x: "vwb_lens x"
  have "SHP_process (SDE x b \<sigma> H) k 0 \<omega> = Some k" for k \<omega>
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    then have "sde_path x b \<sigma> H k 0 \<omega> = get\<^bsub>x\<^esub> k" "0 < sde_exit x b \<sigma> H k \<omega>"
      using sde_ok_props[OF True] unfolding sde_sol_props_def by blast+
    with True x show ?thesis by (simp add: SHP_process_SDE sde_reach_def)
  qed (simp add: SHP_process_SDE)
  then show ?thesis unfolding SHP_starts_def by blast
qed

lemma SDE_mon:
  assumes x: "vwb_lens x"
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
    and H: "H k" and l: "0 \<le> l"
  shows "(\<langle>SDE x b \<sigma> H\<rangle> f) k \<omega> \<le> l"
  unfolding fdia_eq_Sup_val
proof (rule Sup_least, safe)
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> SHP_time (SDE x b \<sigma> H) k \<omega>"
  show "fdia_val (SDE x b \<sigma> H) f k t \<omega> \<le> l"
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    have "sde_path x b \<sigma> H k t \<omega> \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
      using sde_ok_props[OF True] t(1) by (simp add: sde_sol_props_def)
    then show ?thesis
      using True f l by (simp add: fdia_val_def SHP_process_SDE)
  next
    case False
    have "get\<^bsub>x\<^esub> k \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
      using x H by (intro closure_subset[THEN subsetD]) simp
    then have "app_sdl f k \<omega> \<le> l"
      using f[of "get\<^bsub>x\<^esub> k"] x by simp
    then show ?thesis
      using False l by (simp add: fdia_val_def SHP_process_SDE)
  qed
qed

end

text \<open> With inadmissible data the SDE stops at once, so its diamond is the formula's value. \<close>

lemma (in sdl_brownian) SDE_not_ok_fdia: "\<not> sde_ok x b \<sigma> H k \<Longrightarrow> (\<langle>SDE x b \<sigma> H\<rangle> f) k \<omega> = app_sdl f k \<omega>"
proof -
  assume n: "\<not> sde_ok x b \<sigma> H k"
  have "{fdia_val (SDE x b \<sigma> H) f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time (SDE x b \<sigma> H) k \<omega>}
      = {app_sdl f k \<omega>}"
    using n by (auto simp: fdia_val_def SHP_process_SDE SHP_time_SDE zero_ereal_def)
  then show ?thesis unfolding fdia_eq_Sup_val by simp
qed

text \<open> The SDE locale is a theorem of the Brownian setting. \<close>

sublocale sdl_brownian \<subseteq> sde: sdl_sde W F S SDE
proof
  show "SHP_starts (SDE x b \<sigma> H)" if "vwb_lens x" for x :: "real \<Longrightarrow> 's" and b \<sigma> H
    using that by (rule SDE_starts)
  show "(\<langle>SDE x b \<sigma> H\<rangle> f) k \<omega> \<le> l"
    if "vwb_lens x" "sde_open x H"
       "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
       "H k" "0 \<le> l"
    for x :: "real \<Longrightarrow> 's" and H k f \<omega> l and b \<sigma> :: "'s \<Rightarrow> real"
    using that(1,3-) by (rule SDE_mon)
qed

subsection \<open> Measurability and right-continuity from a fixed initial state \<close>

context sdl_brownian
begin

lemma sde_exit_measurable:
  assumes "sde_ok x b \<sigma> H k"
  shows "sde_exit x b \<sigma> H k \<in> borel_measurable M"
proof -
  let ?G = "ito_augment M F"
  have st: "ito_stopping_time M ?G (sde_exit x b \<sigma> H k)"
    and pr: "progressive_process M ?G 0 (sde_path x b \<sigma> H k)"
    using sde_ok_props[OF assms] by (simp_all add: sde_sol_props_def)
  have sub: "subalgebra M (?G t)" if "0 \<le> t" for t
    using filtered_measure.subalgebras[OF progressive_process.axioms(1)[OF pr] that] .
  show ?thesis
  proof (rule borel_measurableI_le)
    fix y :: ennreal
    show "{w \<in> space M. sde_exit x b \<sigma> H k w \<le> y} \<in> sets M"
    proof (cases y)
      case (real r)
      have "{w \<in> space M. sde_exit x b \<sigma> H k w \<le> ennreal r} \<in> sets (?G r)"
        using st real(1) unfolding ito_stopping_time_def by blast
      with sub[OF real(1)] real(2) show ?thesis by (auto simp: subalgebra_def)
    next
      case top
      then show ?thesis by simp
    qed
  qed
qed

lemma sde_path_measurable:
  assumes "sde_ok x b \<sigma> H k"
  shows "(\<lambda>(t, \<omega>). sde_path x b \<sigma> H k (max 0 t) \<omega>) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M M)"
proof -
  let ?G = "ito_augment M F" and ?Y = "sde_path x b \<sigma> H k"
  have pr: "progressive_process M ?G 0 ?Y"
    using sde_ok_props[OF assms] by (simp add: sde_sol_props_def)
  have sub: "subalgebra M (?G t)" if "0 \<le> t" for t
    using filtered_measure.subalgebras[OF progressive_process.axioms(1)[OF pr] that] .
  show ?thesis
  proof (rule measurable_piecewise_restrict2[where A="\<lambda>n. {..real n} \<times> space M"])
    show "{..real n} \<times> space M \<in> sets (borel \<Otimes>\<^sub>M M)" for n
      by (intro pair_measureI) auto
    show "space (borel \<Otimes>\<^sub>M M) = (\<Union>n. {..real n} \<times> space M)"
      by (auto simp: space_pair_measure intro: real_arch_simple)
    fix n :: nat
    have Yn: "(\<lambda>(i, w). ?Y i w) \<in> borel_measurable (restrict_space borel {0..real n} \<Otimes>\<^sub>M ?G (real n))"
      using progressive_process.progressive[OF pr, of "real n"] by simp
    have snd: "snd \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M ?G (real n)"
    proof -
      have "snd \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M" by simp
      moreover have "(borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M \<subseteq> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M ?G (real n)"
        using sub[of "real n"] by (intro measurable_mono) (auto simp: subalgebra_def)
      ultimately show ?thesis by blast
    qed
    have inner: "(\<lambda>p. (min (real n) (max 0 (fst p)), snd p)) \<in>
        (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M restrict_space borel {0..real n} \<Otimes>\<^sub>M ?G (real n)"
    proof (rule measurable_Pair)
      show "(\<lambda>p. min (real n) (max 0 (fst p))) \<in>
          (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M restrict_space borel {0..real n}"
        by (rule measurable_restrict_space2) auto
    qed (rule snd)
    show "\<exists>h\<in>borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M borel. \<forall>p\<in>{..real n} \<times> space M.
        (\<lambda>(t, \<omega>). ?Y (max 0 t) \<omega>) p = h p"
      using measurable_comp[OF inner Yn]
      by (intro bexI[of _ "(\<lambda>(i, w). ?Y i w) \<circ> (\<lambda>p. (min (real n) (max 0 (fst p)), snd p))"])
         (auto simp: min_def max_def)
  qed
qed

text \<open> Left limits of a path that is continuous before @{term z} are tested along rational times. \<close>

lemma left_limit_rat:
  fixes Y Ym :: "real \<Rightarrow> real"
  assumes z: "0 < z" and c: "continuous_on {0..<z} Y" and YY: "\<And>t. 0 \<le> t \<Longrightarrow> Ym t = Y t"
  shows "(Y \<longlongrightarrow> Ym z) (at_left z) \<longleftrightarrow>
    (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
       \<bar>Ym q - Ym z\<bar> \<le> 1 / real (Suc n))"
proof -
  have Ymz: "Ym z = Y z" using YY z by simp
  show ?thesis unfolding Ymz
  proof (intro iffI allI)
    fix n assume L: "(Y \<longlongrightarrow> Y z) (at_left z)"
    have "\<forall>\<^sub>F y in at_left z. dist (Y y) (Y z) < 1 / real (Suc n)"
      by (rule tendstoD[OF L]) simp
    then have "\<exists>b<z. \<forall>y>b. y < z \<longrightarrow> dist (Y y) (Y z) < 1 / real (Suc n)"
      by (simp add: eventually_at_left_field)
    then obtain b where b: "b < z" "\<And>y. b < y \<Longrightarrow> y < z \<Longrightarrow> dist (Y y) (Y z) < 1 / real (Suc n)"
      by blast
    obtain m where m: "inverse (real (Suc m)) < z - b"
      using reals_Archimedean[of "z - b"] b(1) by auto
    show "\<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
    proof (rule exI[of _ m], intro ballI impI)
      fix q assume "q \<in> \<rat>" and q: "z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q"
      then have "b < q" using m by (simp add: inverse_eq_divide)
      then show "\<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
        using b(2)[of q] q YY[of q] by (simp add: dist_real_def)
    qed
  next
    assume H: "\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. z - 1 / real (Suc m) < q \<and> q < z \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
    show "(Y \<longlongrightarrow> Y z) (at_left z)"
      unfolding tendsto_iff
    proof (intro allI impI)
      fix e :: real assume e: "0 < e"
      obtain n where n: "inverse (real (Suc n)) < e" using reals_Archimedean[OF e] by blast
      obtain m where m: "\<And>q. q \<in> \<rat> \<Longrightarrow> z - 1 / real (Suc m) < q \<Longrightarrow> q < z \<Longrightarrow> 0 \<le> q \<Longrightarrow>
          \<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
        using H by blast
      define b where "b = max (z - 1 / real (Suc m)) 0"
      have bz: "b < z" using z by (simp add: b_def)
      have key: "\<bar>Y y - Y z\<bar> \<le> 1 / real (Suc n)" if y: "b < y" "y < z" for y
      proof (rule ccontr)
        assume "\<not> ?thesis"
        then have gt: "1 / real (Suc n) < \<bar>Y y - Y z\<bar>" by simp
        have yA: "y \<in> {0..<z}" using y by (auto simp: b_def)
        obtain d where d: "0 < d" "\<And>y'. y' \<in> {0..<z} \<Longrightarrow> dist y' y < d \<Longrightarrow>
            dist (Y y') (Y y) < \<bar>Y y - Y z\<bar> - 1 / real (Suc n)"
          using c yA gt unfolding continuous_on_iff by (metis diff_gt_0_iff_gt)
        obtain q where q: "q \<in> \<rat>" "max b (y - d) < q" "q < y"
          using Rats_dense_in_real[of "max b (y - d)" y] d(1) y(1) by auto
        have qb: "b < q" and qd: "y - d < q" using q by simp_all
        have q0: "0 \<le> q" using qb by (simp add: b_def)
        have "dist (Y q) (Y y) < \<bar>Y y - Y z\<bar> - 1 / real (Suc n)"
          using d(2)[of q] q0 q(3) y(2) qd by (auto simp: dist_real_def)
        moreover have "\<bar>Ym q - Y z\<bar> \<le> 1 / real (Suc n)"
          using m[OF q(1)] qb q(3) y(2) q0 by (auto simp: b_def)
        ultimately show False
          using YY[OF q0] abs_triangle_ineq[of "Y y - Y q" "Y q - Y z"]
          by (simp add: dist_real_def abs_minus_commute)
      qed
      show "\<forall>\<^sub>F y in at_left z. dist (Y y) (Y z) < e"
        unfolding eventually_at_left_field
      proof (rule exI[of _ b], intro conjI allI impI)
        show "b < z" by (rule bz)
        fix y assume "b < y" "y < z"
        then show "dist (Y y) (Y z) < e"
          using key[of y] n by (simp add: dist_real_def inverse_eq_divide)
      qed
    qed
  qed
qed

text \<open> Reaching the exit time is a measurable event: with continuous paths before the
  exit time, the left limit can be tested along rational times. \<close>

lemma sde_reach_measurable:
  assumes "sde_ok x b \<sigma> H k"
  shows "{p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M M).
      sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) (fst p) (snd p)} \<in> sets (borel \<Otimes>\<^sub>M M)"
  \<comment> \<open>Sketch. Split into {0 \<le> t \<and> ennreal t < \<zeta>} (measurable: sde_exit_measurable) and
    {ennreal t = \<zeta>} \<inter> (UNIV \<times> C) with C = {\<omega>. \<zeta> \<omega> < \<infinity> \<and> (Y \<rightarrow> Y \<zeta>) (at_left \<zeta>)}.
    Since 0 < \<zeta> and Y is continuous on [0, \<zeta>), C = {\<zeta> < \<infinity>} \<inter> \<Inter>n. \<Union>m. \<Inter>q\<in>\<rat>.
    {\<zeta> - 1/(m+1) < q < \<zeta> \<and> 0 \<le> q \<longrightarrow> |Y q - Y (enn2real \<zeta>)| \<le> 1/(n+1)}. Each Y q is measurable
    (sde_path_measurable at fixed time) and \<omega> \<mapsto> Y (enn2real (\<zeta> \<omega>)) \<omega> is measurable
    (compose sde_path_measurable with \<omega> \<mapsto> (enn2real (\<zeta> \<omega>), \<omega>)).\<close>
proof -
  let ?Y = "sde_path x b \<sigma> H k" and ?\<zeta> = "sde_exit x b \<sigma> H k"
  define Ym where "Ym = (\<lambda>t \<omega>. ?Y (max 0 t) \<omega>)"
  have props: "sde_sol_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
           (get\<^bsub>x\<^esub> k) ?Y ?\<zeta>" by (rule sde_ok_props[OF assms])
  have pos: "\<And>w. 0 < ?\<zeta> w" and cont: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < ?\<zeta> w} (\<lambda>t. ?Y t w)"
    using props unfolding sde_sol_props_def by blast+
  have ex: "?\<zeta> \<in> borel_measurable M" by (rule sde_exit_measurable[OF assms])
  note path = sde_path_measurable[OF assms]
  have path': "(\<lambda>p. Ym (fst p) (snd p)) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M M)"
    using path unfolding Ym_def by (simp add: case_prod_beta')
  have Ymq: "(\<lambda>\<omega>. Ym q \<omega>) \<in> borel_measurable M" for q
    using measurable_compose[OF _ path', of "\<lambda>\<omega>. (q, \<omega>)" M] by simp
  have Yz: "(\<lambda>\<omega>. Ym (enn2real (?\<zeta> \<omega>)) \<omega>) \<in> borel_measurable M"
  proof -
    have "(\<lambda>\<omega>. (enn2real (?\<zeta> \<omega>), \<omega>)) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M"
      using ex by measurable
    from measurable_compose[OF this path'] show ?thesis by simp
  qed
  note [measurable] = ex Ymq Yz
  define C where "C = {\<omega> \<in> space M. ?\<zeta> \<omega> < \<infinity> \<and>
    (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. enn2real (?\<zeta> \<omega>) - 1 / real (Suc m) < q \<and> q < enn2real (?\<zeta> \<omega>) \<and> 0 \<le> q \<longrightarrow>
       \<bar>Ym q \<omega> - Ym (enn2real (?\<zeta> \<omega>)) \<omega>\<bar> \<le> 1 / real (Suc n))}"
  have C: "C \<in> sets M"
  proof -
    have Pq: "{\<omega> \<in> space M. \<forall>q\<in>\<rat>. enn2real (?\<zeta> \<omega>) - 1 / real (Suc m) < q \<and> q < enn2real (?\<zeta> \<omega>) \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q \<omega> - Ym (enn2real (?\<zeta> \<omega>)) \<omega>\<bar> \<le> 1 / real (Suc n)} \<in> sets M" for n m
    proof -
      have "Measurable.pred M (\<lambda>\<omega>. \<forall>q\<in>\<rat>. enn2real (?\<zeta> \<omega>) - 1 / real (Suc m) < q \<and> q < enn2real (?\<zeta> \<omega>) \<and> 0 \<le> q \<longrightarrow>
          \<bar>Ym q \<omega> - Ym (enn2real (?\<zeta> \<omega>)) \<omega>\<bar> \<le> 1 / real (Suc n))"
        by (rule measurable_pred_countable(1)[OF countable_rat]) measurable
      then show ?thesis by (simp add: pred_def)
    qed
    have "{\<omega> \<in> space M. \<forall>n. \<exists>m. \<forall>q\<in>\<rat>. enn2real (?\<zeta> \<omega>) - 1 / real (Suc m) < q \<and> q < enn2real (?\<zeta> \<omega>) \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q \<omega> - Ym (enn2real (?\<zeta> \<omega>)) \<omega>\<bar> \<le> 1 / real (Suc n)} \<in> sets M"
      by (intro sets.sets_Collect_countable_All sets.sets_Collect_countable_Ex Pq)
    moreover have "{\<omega> \<in> space M. ?\<zeta> \<omega> < \<infinity>} \<in> sets M" by measurable
    ultimately have "{\<omega> \<in> space M. \<forall>n. \<exists>m. \<forall>q\<in>\<rat>. enn2real (?\<zeta> \<omega>) - 1 / real (Suc m) < q \<and> q < enn2real (?\<zeta> \<omega>) \<and> 0 \<le> q \<longrightarrow>
        \<bar>Ym q \<omega> - Ym (enn2real (?\<zeta> \<omega>)) \<omega>\<bar> \<le> 1 / real (Suc n)} \<inter> {\<omega> \<in> space M. ?\<zeta> \<omega> < \<infinity>} \<in> sets M"
      by (rule sets.Int)
    then show ?thesis unfolding C_def by (rule back_subst) auto
  qed
  have Ceq: "(\<omega> \<in> C) \<longleftrightarrow> \<omega> \<in> space M \<and> ?\<zeta> \<omega> < \<infinity> \<and> ((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> Ym (enn2real (?\<zeta> \<omega>)) \<omega>) (at_left (enn2real (?\<zeta> \<omega>)))"
    for \<omega>
  proof (cases "\<omega> \<in> space M \<and> ?\<zeta> \<omega> < \<infinity>")
    case True
    then obtain z where z: "?\<zeta> \<omega> = ennreal z" "0 \<le> z"
      by (cases "?\<zeta> \<omega>") auto
    have zp: "0 < z" using pos[of \<omega>] z by (simp add: ennreal_less_zero_iff)
    have "{t. 0 \<le> t \<and> ennreal t < ?\<zeta> \<omega>} = {0..<z}" using z by (auto simp: ennreal_less_iff)
    then have c: "continuous_on {0..<z} (\<lambda>t. ?Y t \<omega>)" using cont[of \<omega>] by simp
    have "(\<lambda>t. Ym t \<omega>) t = ?Y t \<omega>" if "0 \<le> t" for t using that by (simp add: Ym_def)
    from left_limit_rat[OF zp c this]
    show ?thesis using True z unfolding C_def by simp
  qed (auto simp: C_def)
  have eq: "{p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M M).
      sde_reach ?Y ?\<zeta> (fst p) (snd p)} =
     {p \<in> space (borel \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) < ?\<zeta> (snd p)} \<union>
     ({p \<in> space (borel \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) = ?\<zeta> (snd p)} \<inter> (UNIV \<times> C))"
  proof (intro set_eqI iffI)
    fix p assume "p \<in> {p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M M). sde_reach ?Y ?\<zeta> (fst p) (snd p)}"
    then obtain t \<omega> where p: "p = (t, \<omega>)" "\<omega> \<in> space M" and r: "sde_reach ?Y ?\<zeta> t \<omega>"
      by (cases p) (auto simp: space_pair_measure)
    show "p \<in> {p \<in> space (borel \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) < ?\<zeta> (snd p)} \<union>
     ({p \<in> space (borel \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) = ?\<zeta> (snd p)} \<inter> (UNIV \<times> C))"
    proof (cases "ennreal t < ?\<zeta> \<omega>")
      case True
      then show ?thesis using p r by (auto simp: sde_reach_def space_pair_measure)
    next
      case False
      with r have t: "0 \<le> t" "ennreal t = ?\<zeta> \<omega>" and lim: "((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> ?Y t \<omega>) (at_left t)"
        by (auto simp: sde_reach_def)
      have "enn2real (?\<zeta> \<omega>) = t" using t(2)[symmetric] t(1) by (simp add: enn2real_ennreal)
      have fin: "?\<zeta> \<omega> < \<infinity>" using t(2)[symmetric] by simp
      have Ymt: "Ym t \<omega> = ?Y t \<omega>" using t(1) by (simp add: Ym_def)
      have "\<omega> \<in> C"
        by (subst Ceq) (use p fin lim Ymt in \<open>simp add: \<open>enn2real (?\<zeta> \<omega>) = t\<close>\<close>)
      then show ?thesis using p t by (auto simp: space_pair_measure)
    qed
  next
    fix p assume "p \<in> {p \<in> space (borel \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) < ?\<zeta> (snd p)} \<union>
     ({p \<in> space (borel \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) = ?\<zeta> (snd p)} \<inter> (UNIV \<times> C))"
    then obtain t \<omega> where p: "p = (t, \<omega>)" and sp: "p \<in> space (borel \<Otimes>\<^sub>M M)" and
      d: "(0 \<le> t \<and> ennreal t < ?\<zeta> \<omega>) \<or> (0 \<le> t \<and> ennreal t = ?\<zeta> \<omega> \<and> \<omega> \<in> C)"
      by (cases p) auto
    then show "p \<in> {p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M M). sde_reach ?Y ?\<zeta> (fst p) (snd p)}"
    proof (elim disjE conjE)
      assume "0 \<le> t" "ennreal t < ?\<zeta> \<omega>"
      then show ?thesis using p sp by (simp add: sde_reach_def)
    next
      assume t: "0 \<le> t" "ennreal t = ?\<zeta> \<omega>" "\<omega> \<in> C"
      then have "enn2real (?\<zeta> \<omega>) = t" using t(1) by (metis enn2real_ennreal)
      have Ymt: "Ym t \<omega> = ?Y t \<omega>" using t(1) by (simp add: Ym_def)
      from t(3) have "((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> Ym (enn2real (?\<zeta> \<omega>)) \<omega>) (at_left (enn2real (?\<zeta> \<omega>)))"
        by (simp add: Ceq)
      then have "((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> ?Y t \<omega>) (at_left t)"
        using \<open>enn2real (?\<zeta> \<omega>) = t\<close> Ymt by simp
      then show ?thesis using p sp t by (simp add: sde_reach_def)
    qed
  qed
  have A: "{p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) < ?\<zeta> (snd p)} \<in> sets (borel \<Otimes>\<^sub>M M)"
    by measurable
  have B: "{p \<in> space ((borel :: real measure) \<Otimes>\<^sub>M M). 0 \<le> fst p \<and> ennreal (fst p) = ?\<zeta> (snd p)} \<in> sets (borel \<Otimes>\<^sub>M M)"
    by measurable
  have UC: "(UNIV \<times> C) \<in> sets ((borel :: real measure) \<Otimes>\<^sub>M M)"
    using C by (intro pair_measureI) auto
  show ?thesis unfolding eq using A B UC by blast
qed

text \<open> For a fixed initial state the trajectory is jointly measurable in time and outcome,
  and the stop time is measurable. The update @{term "put\<^bsub>x\<^esub> k"} must be measurable
  into the state space. \<close>

lemma SDE_process_measurable:
  assumes x: "vwb_lens x" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "(\<lambda>(t, \<omega>). SHP_process (SDE x b \<sigma> H) k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof (cases "sde_ok x b \<sigma> H k")
  case True
  let ?R = "{p. sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) (fst p) (snd p)}"
  have eq: "(\<lambda>(t, \<omega>). SHP_process (SDE x b \<sigma> H) k t \<omega>) =
     (\<lambda>p. if p \<in> ?R
          then Some (put\<^bsub>x\<^esub> k ((\<lambda>(t, \<omega>). sde_path x b \<sigma> H k (max 0 t) \<omega>) p)) else None)"
    using True
    by (auto simp: SHP_process_SDE fun_eq_iff sde_reach_def)
  have R: "?R \<inter> space ((borel :: real measure) \<Otimes>\<^sub>M M) \<in> sets (borel \<Otimes>\<^sub>M M)"
    using sde_reach_measurable[OF True] by (simp add: Int_commute conj_commute Collect_conj_eq)
  note path = sde_path_measurable[OF True]
  show ?thesis
    unfolding eq
    by (intro measurable_If_set R measurable_compose[OF measurable_compose[OF path put] measurable_Some_option_measure])
       simp
next
  case False
  have k: "k \<in> space S"
    using measurable_space[OF put, of "get\<^bsub>x\<^esub> k"] x by simp
  have eq: "(\<lambda>(t, \<omega>). SHP_process (SDE x b \<sigma> H) k t \<omega>) = (\<lambda>p. if fst p = 0 then Some k else None)"
    using False by (auto simp: SHP_process_SDE fun_eq_iff)
  show ?thesis
    unfolding eq using k by (intro measurable_If) (auto simp: space_option_measure)
qed

lemma SDE_time_measurable: "SHP_time (SDE x b \<sigma> H) k \<in> borel_measurable M"
proof (cases "sde_ok x b \<sigma> H k")
  case True
  then show ?thesis
    using sde_exit_measurable[OF True] by (simp add: SHP_time_SDE[abs_def])
qed (simp add: SHP_time_SDE[abs_def])

end

text \<open> Right-continuity of a formula along the trajectory, for formulas that are continuous
  along each slice of the domain. Before the exit time the state lies on the slice and
  the path is continuous. \<close>

lemma (in sdl_brownian) SDE_rcont:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_rcont (SDE x b \<sigma> H) f"
  unfolding shp_rcont_def
proof (intro allI impI)
  fix k \<omega> and t :: real
  assume t: "0 \<le> t" "ereal t < SHP_time (SDE x b \<sigma> H) k \<omega>"
  then have ok: "sde_ok x b \<sigma> H k"
    by (auto simp: SHP_time_SDE split: if_splits)
  let ?\<zeta> = "sde_exit x b \<sigma> H k \<omega>" and ?Y = "\<lambda>s. sde_path x b \<sigma> H k s \<omega>"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?g = "\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>"
  have tz: "ennreal t < ?\<zeta>"
    using t ok by (simp add: SHP_time_SDE ereal_less_enn2ereal)
  have props: "sde_sol_props ?G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (get\<^bsub>x\<^esub> k)
      (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)"
    by (rule sde_ok_props[OF ok])
  define D where "D = {s. 0 \<le> s \<and> ennreal s < ?\<zeta>}"
  have Ycont: "continuous_on D ?Y" and YG: "\<And>s. s \<in> D \<Longrightarrow> ?Y s \<in> ?G"
    using props unfolding sde_sol_props_def D_def by blast+
  have gcont: "continuous_on ?G ?g"
    using f ok by (simp add: sde_ok_def)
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
  have E: "eventually (\<lambda>s. ?g (?Y s) = fdia_val (SDE x b \<sigma> H) f k s \<omega>) (at_right t)"
    using ev by (rule eventually_mono) (use ok in \<open>auto simp: D_def fdia_val_def SHP_process_SDE sde_reach_def\<close>)
  have V: "fdia_val (SDE x b \<sigma> H) f k t \<omega> = ?g (?Y t)"
    using tD ok by (auto simp: D_def fdia_val_def SHP_process_SDE sde_reach_def)
  show "continuous (at_right t) (\<lambda>s. fdia_val (SDE x b \<sigma> H) f k s \<omega>)"
    unfolding continuous_within V using c E unfolding continuous_within by (rule Lim_transform_eventually)
qed

text \<open> Hence the diamond of an SDE from a fixed initial state is measurable, for formulas
  that are jointly measurable and continuous along the slices. Joint measurability of the
  program in the initial state (@{const sdl_space.shp_measurable}) needs the flow theorem
  (Phase 5b); this per-state version suffices for SDEs started from deterministic states. \<close>

lemma (in sdl_brownian) SDE_fdia_borel_measurable:
  assumes x: "vwb_lens x" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
    and f: "sdl_measurable f"
    and fc: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "(\<lambda>\<omega>. SdL_fdia (SDE x b \<sigma> H) f k \<omega>) \<in> borel_measurable M"
proof -
  have val: "(\<lambda>\<omega>. fdia_val (SDE x b \<sigma> H) f k (T \<omega>) \<omega>) \<in> borel_measurable M"
    if T: "T \<in> borel_measurable M" for T
  proof -
    have pair: "(\<lambda>\<omega>. (T \<omega>, \<omega>)) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M"
      using T by (intro measurable_Pair) auto
    have h: "(\<lambda>\<omega>. SHP_process (SDE x b \<sigma> H) k (T \<omega>) \<omega>) \<in> M \<rightarrow>\<^sub>M option_measure S"
      using measurable_compose[OF pair SDE_process_measurable[OF x put]] by simp
    have g: "(\<lambda>(v, \<omega>). app_sdl f v \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      using f unfolding sdl_measurable_def .
    show ?thesis
      unfolding fdia_val_def by (rule measurable_case_option_measure[OF h _ g]) simp
  qed
  show ?thesis
  proof (rule fdia_measurable)
    show "SHP_time (SDE x b \<sigma> H) k \<in> borel_measurable M"
      by (rule SDE_time_measurable)
    show "(\<lambda>\<omega>. fdia_val (SDE x b \<sigma> H) f k t \<omega>) \<in> borel_measurable M" for t
      using val[of "\<lambda>_. t"] by simp
    have "(\<lambda>\<omega>. real_of_ereal (SHP_time (SDE x b \<sigma> H) k \<omega>)) \<in> borel_measurable M"
      using SDE_time_measurable by measurable
    then show "(\<lambda>\<omega>. fdia_val (SDE x b \<sigma> H) f k (real_of_ereal (SHP_time (SDE x b \<sigma> H) k \<omega>)) \<omega>)
        \<in> borel_measurable M"
      by (rule val)
    show "continuous (at_right t) (\<lambda>s. fdia_val (SDE x b \<sigma> H) f k s \<omega>)"
      if "0 \<le> t" "ereal t < SHP_time (SDE x b \<sigma> H) k \<omega>" for \<omega> t
      using SDE_rcont[OF fc] that unfolding shp_rcont_def by blast
  qed
qed

subsection \<open> Programs with a deterministic end state \<close>

text \<open> @{term "SHP_ends_in \<alpha> Z \<omega> Z'"}: from @{term Z}, @{term \<alpha>} stops at a finite time in the
  state @{term Z'}. A program has a deterministic end state if it can only end in one state
  (it may also diverge or fail, depending on the outcome). \<close>

definition SHP_ends_in :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" where
"SHP_ends_in \<alpha> Z \<omega> Z' \<longleftrightarrow> (\<exists>t. SHP_time \<alpha> Z \<omega> = ereal t \<and> SHP_process \<alpha> Z t \<omega> = Some Z')"

definition SHP_det_end :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bool" where
"SHP_det_end \<alpha> Z Z' \<longleftrightarrow> (\<forall>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longrightarrow> Z'' = Z')"

lemma SHP_det_end_discrete: "(\<And>\<omega>. P Z \<omega> \<in> {None, Some Z'}) \<Longrightarrow> SHP_det_end (discrete_SHP P) Z Z'"
  unfolding SHP_det_end_def SHP_ends_in_def
proof (intro allI impI)
  fix \<omega> Z'' assume "\<exists>t. SHP_time (discrete_SHP P) Z \<omega> = ereal t \<and> SHP_process (discrete_SHP P) Z t \<omega> = Some Z''"
  then have "P Z \<omega> = Some Z''" by auto
  moreover assume "\<And>\<omega>. P Z \<omega> \<in> {None, Some Z'}"
  then have "P Z \<omega> \<in> {None, Some Z'}" .
  ultimately show "Z'' = Z'" by auto
qed

lemma SHP_det_end_test: "SHP_det_end (SHP_test P) Z Z"
  unfolding SHP_test_def by (rule SHP_det_end_discrete) simp

lemma SHP_det_end_assign: "SHP_det_end (SHP_assign \<sigma>) Z (\<sigma> Z)"
  unfolding SHP_assign_def by (rule SHP_det_end_discrete) simp

lemma SHP_det_end_seq:
  "SHP_det_end \<alpha> Z Z1 \<Longrightarrow> SHP_det_end \<beta> Z1 Z2 \<Longrightarrow> SHP_det_end (\<alpha> ; \<beta>) Z Z2"
  \<comment> \<open>Sketch. Unfold SHP_seq.rep_eq. If \<alpha>'s stop s is \<infinity>, so is the total. Otherwise the
    total is s + (\<beta>'s stop from \<alpha>'s state at s, or 0 if that is None); at the total time the
    process is None, or \<beta>'s process at its own stop time from the state Z1.\<close>
proof -
  assume a: "SHP_det_end \<alpha> Z Z1" and b: "SHP_det_end \<beta> Z1 Z2"
  show ?thesis
    unfolding SHP_det_end_def
  proof (intro allI impI)
    fix \<omega> Z'' assume "SHP_ends_in (\<alpha> ; \<beta>) Z \<omega> Z''"
    then obtain T where T: "SHP_time (\<alpha> ; \<beta>) Z \<omega> = ereal T" "SHP_process (\<alpha> ; \<beta>) Z T \<omega> = Some Z''"
      unfolding SHP_ends_in_def by blast
    obtain p s where ps: "dest_SHP \<alpha> Z \<omega> = (p, s)" by (cases "dest_SHP \<alpha> Z \<omega>")
    have s0: "0 \<le> s" using SHP_time_nonneg[of \<alpha> Z \<omega>] ps by (simp add: SHP_time.rep_eq)
    have T1: "s + (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP \<beta> k' \<omega>)) = ereal T"
      using T(1) ps by (simp add: SHP_time.rep_eq SHP_seq.rep_eq Let_def)
    have T2: "fst (dest_SHP (\<alpha> ; \<beta>) Z \<omega>) T = Some Z''"
      using T(2) by (simp add: SHP_process.rep_eq)
    have sfin: "s \<noteq> \<infinity>"
    proof
      assume "s = \<infinity>"
      moreover have "0 \<le> (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP \<beta> k' \<omega>))"
        by (auto split: option.splits intro: SHP_time_nonneg[of \<beta>, unfolded SHP_time.rep_eq, simplified])
      ultimately show False using T1 by (cases "case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP \<beta> k' \<omega>)") auto
    qed
    obtain s' where s': "s = ereal s'" using sfin s0 by (cases s) auto
    have s'0: "0 \<le> s'" using s0 s' by simp
    show "Z'' = Z2"
    proof (cases "p s'")
      case None
      then have "T = s'" using T1 s' by simp
      then show ?thesis using T2 None s' ps by (simp add: SHP_seq.rep_eq Let_def)
    next
      case (Some k')
      define e where "e = snd (dest_SHP \<beta> k' \<omega>)"
      have e0: "0 \<le> e" unfolding e_def using SHP_time_nonneg[of \<beta> k' \<omega>] by (simp add: SHP_time.rep_eq)
      have T1': "ereal s' + e = ereal T" using T1 Some s' e_def by simp
      obtain u where u: "e = ereal u" using T1' e0 by (cases e) auto
      have u0: "0 \<le> u" using e0 u by simp
      have Tu: "T = s' + u" using T1' u by simp
      have ea: "SHP_ends_in \<alpha> Z \<omega> k'"
        unfolding SHP_ends_in_def using ps s' Some by (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
      with a have k1: "k' = Z1" unfolding SHP_det_end_def by blast
      have "fst (dest_SHP \<beta> k' \<omega>) u = Some Z''"
        using T2 ps s' Some Tu u0 by (simp add: SHP_seq.rep_eq Let_def)
      then have "SHP_ends_in \<beta> Z1 \<omega> Z''"
        unfolding SHP_ends_in_def using u e_def k1 by (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
      with b show ?thesis unfolding SHP_det_end_def by blast
    qed
  qed
qed

text \<open> The diamond of a sequential composition splits at the end of the first program,
  for any formula and without assumptions on either program. \<close>

lemma fdia_seq_ends:
  "(\<langle>\<alpha> ; \<beta>\<rangle> f) Z \<omega> \<le> sup ((\<langle>\<alpha>\<rangle> f) Z \<omega>) (\<Squnion>{(\<langle>\<beta>\<rangle> f) Z' \<omega> | Z'. SHP_ends_in \<alpha> Z \<omega> Z'})"
  \<comment> \<open>Sketch. As in the proof of seq: times t < s are values of \<alpha>; if \<alpha>'s state at s is
    None, later values are 0, which is \<le> the \<alpha>-value at s (also 0); if it is Some Z', then
    SHP_ends_in \<alpha> Z \<omega> Z' and later values are \<beta>-values from Z' at t - s \<le> \<beta>'s stop.\<close>
proof -
  obtain p s where ps: "dest_SHP \<alpha> Z \<omega> = (p, s)" by (cases "dest_SHP \<alpha> Z \<omega>")
  have s0: "0 \<le> s" using SHP_time_nonneg[of \<alpha> Z \<omega>] ps by (simp add: SHP_time.rep_eq)
  define B where "B = \<Squnion>{(\<langle>\<beta>\<rangle> f) Z' \<omega> | Z'. SHP_ends_in \<alpha> Z \<omega> Z'}"
  have Aup: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> s \<Longrightarrow>
      (case p t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> (\<langle>\<alpha>\<rangle> f) Z \<omega>"
    unfolding fdia_app[of \<alpha> f Z \<omega>] ps by (intro Sup_upper) auto
  show ?thesis
    unfolding fdia_app[of "\<alpha> ; \<beta>" f Z \<omega>] SHP_seq.rep_eq ps B_def[symmetric]
  proof (rule Sup_least, clarsimp simp: Let_def)
    fix t assume t0: "0 \<le> t"
      and tle: "ereal t \<le> s + (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP \<beta> k' \<omega>))"
    show "(ereal t < s \<longrightarrow> (case p t of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>) \<le> max ((\<langle>\<alpha>\<rangle> f) Z \<omega>) B) \<and>
      (\<not> ereal t < s \<longrightarrow> (case case p (real_of_ereal s) of None \<Rightarrow> None
          | Some k' \<Rightarrow> fst (dest_SHP \<beta> k' \<omega>) (t - real_of_ereal s) of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>)
        \<le> max ((\<langle>\<alpha>\<rangle> f) Z \<omega>) B)"
    proof (intro conjI impI)
      assume True: "ereal t < s"
      show "(case p t of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>) \<le> max ((\<langle>\<alpha>\<rangle> f) Z \<omega>) B"
        using Aup[OF t0 less_imp_le[OF True]] by (auto split: option.splits intro: max.coboundedI1)
    next
      assume ns: "\<not> ereal t < s"
      define s' where "s' = real_of_ereal s"
      have se: "s = ereal s'" using ns s0 unfolding s'_def by (cases s) auto
      have s't: "s' \<le> t" using ns se by simp
      have s'0: "0 \<le> s'" using s0 se by simp
      have Au: "(case p s' of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> (\<langle>\<alpha>\<rangle> f) Z \<omega>"
        by (rule Aup[OF s'0]) (simp add: se)
      show "(case case p (real_of_ereal s) of None \<Rightarrow> None
          | Some k' \<Rightarrow> fst (dest_SHP \<beta> k' \<omega>) (t - real_of_ereal s) of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>)
        \<le> max ((\<langle>\<alpha>\<rangle> f) Z \<omega>) B"
      proof (cases "p s'")
        case None
        then show ?thesis unfolding s'_def[symmetric] using Au None by (simp add: max.coboundedI1)
      next
        case (Some k')
        have T0: "0 \<le> snd (dest_SHP \<beta> k' \<omega>)"
          using SHP_time_nonneg[of \<beta> k' \<omega>] by (simp add: SHP_time.rep_eq)
        have "ereal (t - s') \<le> snd (dest_SHP \<beta> k' \<omega>)"
        proof -
          have tle': "ereal t \<le> ereal s' + snd (dest_SHP \<beta> k' \<omega>)"
            using tle Some se unfolding s'_def[symmetric] by simp
          show ?thesis
            using tle' T0 by (cases "snd (dest_SHP \<beta> k' \<omega>)") (auto simp: field_simps)
        qed
        with s't have "(case fst (dest_SHP \<beta> k' \<omega>) (t - s') of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> (\<langle>\<beta>\<rangle> f) k' \<omega>"
          unfolding fdia_app[of \<beta> f k' \<omega>] by (intro Sup_upper) auto
        also have "\<dots> \<le> B"
          unfolding B_def
        proof (rule Sup_upper, clarsimp, rule exI[of _ k'])
          show "(\<langle>\<beta>\<rangle> f) k' \<omega> = (\<langle>\<beta>\<rangle> f) k' \<omega> \<and> SHP_ends_in \<alpha> Z \<omega> k'"
            unfolding SHP_ends_in_def using ps se Some
            by (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
        qed
        finally show ?thesis unfolding s'_def[symmetric] using Some by (simp add: max.coboundedI2)
      qed
    qed
  qed
qed

lemma fdia_ends_in: "SHP_ends_in \<alpha> Z \<omega> Z' \<Longrightarrow> app_sdl f Z' \<omega> \<le> (\<langle>\<alpha>\<rangle> f) Z \<omega>"
proof -
  assume "SHP_ends_in \<alpha> Z \<omega> Z'"
  then obtain t where t: "SHP_time \<alpha> Z \<omega> = ereal t" "SHP_process \<alpha> Z t \<omega> = Some Z'"
    unfolding SHP_ends_in_def by blast
  have t0: "0 \<le> t" using SHP_time_nonneg[of \<alpha> Z \<omega>] t(1) by simp
  show ?thesis
    unfolding fdia_app[of \<alpha> f Z \<omega>]
    using t t0 by (intro Sup_upper) (auto simp: SHP_time.rep_eq SHP_process.rep_eq intro!: exI[of _ t])
qed

subsection \<open> Ville's inequality for SDE programs \<close>

context sdl_brownian
begin

text \<open> From a fixed admissible initial state, the probability that a non-negative
  @{text "C\<^sup>2"} formula with non-positive generator reaches @{term c} along the SDE is at
  most its initial value divided by @{term c}. \<close>

lemma SDE_ville_aux:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B \<and> c * measure M B \<le> \<phi> Z"
  \<comment> \<open>Sketch. G = slice through Z, g = \<lambda>v. F (put x Z v), Y = sde_path, \<zeta> = sde_exit.
    (1) Interpret ito_lsde_process W F G b' \<sigma>' (\<lambda>_. get x Z) Y \<zeta> (b' \<sigma>' the sliced
    coefficients) from sde_ok_props / sde_sol_props_def (ito_lsde_process.intro; the
    relative_brownian_motion part is the locale's own).
    (2) The generator premise with L_SdL_fun_slice gives ito_generator b' \<sigma>' f' f'' \<le> 0 on G
    (f', f'' from sde_c2; vwb_lens: put x (put x Z v) = put x Z, get x (put x Z v) = v, and
    put x Z (get x Z) = Z).
    (3) The event is contained in the approximate Ville event
    {\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> \<and> c' < g (Y t)}: the diamond is a Sup over t \<le> \<zeta> of the values
    g (Y t) at reached times, so for c' < c some reached t has c' < g (Y t); if t = \<zeta> is reached,
    Y t is the left limit, Y t \<in> closure G and g is continuous on closure G (sde_c2), so
    c' < g (Y s) for some s < t close to t (s \<ge> 0, since 0 < \<zeta>).
    (4) ville_lsde (conclusions 3 and 4) with V = G, \<xi> = \<lambda>_. get x Z (integral = g (get x Z) =
    F Z, prob_space), and measure_mono_fmeasurable if the event is measurable; otherwise its
    measure is 0.\<close>
proof -
  have vwb: "vwb_lens x" using ok by (simp add: sde_ok_def)
  have Hop: "sde_open x H" using ok by (simp add: sde_ok_def)
  define G where "G = {v. H (put\<^bsub>x\<^esub> Z v)}"
  define g where "g = (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> Z v))"
  define Y where "Y = sde_path x b \<sigma> H Z"
  define \<zeta> where "\<zeta> = sde_exit x b \<sigma> H Z"
  have props: "sde_sol_props G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) (get\<^bsub>x\<^esub> Z) Y \<zeta>"
    using sde_ok_props[OF ok] unfolding G_def Y_def \<zeta>_def .
  have Gopen: "open G" using Hop unfolding sde_open_def G_def by blast
  have coef: "ito_lsde_coeffs G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v))"
    using ok unfolding G_def by (simp add: sde_ok_def sde_coeffs_ito_lsde)
  have x0G: "get\<^bsub>x\<^esub> Z \<in> G" using ok unfolding G_def by (simp add: sde_ok_def)
  interpret lp: ito_lsde_process W F G "\<lambda>v. b (put\<^bsub>x\<^esub> Z v)" "\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)"
      "\<lambda>_. get\<^bsub>x\<^esub> Z" Y \<zeta>
    using props Gopen coef x0G unfolding sde_sol_props_def
    by (intro ito_lsde_process.intro relative_brownian_motion_axioms ito_lsde_process_axioms.intro) blast+
  obtain f' f'' where c2g: "ito_c2_on G g f' f''"
    using c2 ok unfolding sde_c2_def g_def G_def sde_ok_def by blast
  have cl: "continuous_on (closure G) g"
    using c2 ok unfolding sde_c2_def g_def G_def sde_ok_def by blast
  have gZ: "g (get\<^bsub>x\<^esub> Z) = \<phi> Z" using vwb unfolding g_def by simp
  have genG: "ito_generator (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) f' f'' v \<le> 0" if v: "v \<in> G" for v
  proof -
    have Hv: "H (put\<^bsub>x\<^esub> Z v)" using v unfolding G_def by simp
    have "ereal (ito_generator (\<lambda>u. b (put\<^bsub>x\<^esub> Z u)) (\<lambda>u. \<sigma> (put\<^bsub>x\<^esub> Z u)) f' f'' v) \<le> 0"
      using gen[OF Hv] by (simp add: L_SdL_fun_slice[OF vwb Hop c2g[unfolded g_def G_def] Hv])
    then show ?thesis by simp
  qed
  have nnG: "\<And>v. v \<in> G \<Longrightarrow> 0 \<le> g v" using nn unfolding g_def by simp
  have intg: "integrable M (\<lambda>w. g (get\<^bsub>x\<^esub> Z))" by simp
  have ville: "c * measure M {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < g (Y t w)} \<le> \<phi> Z"
  proof -
    have "c * measure M {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < g (Y t w)}
        \<le> (\<integral>w. g (get\<^bsub>x\<^esub> Z) \<partial>M)"
      by (rule lp.ville_lsde(4)[OF Gopen subset_refl c2g nnG genG intg c])
    also have "\<dots> = \<phi> Z" proof -
      have "measure M (space M) = 1"
        using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
      then show ?thesis using gZ by simp
    qed
    finally show ?thesis .
  qed
  have sub: "{\<omega>\<in>space M. ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>}
      \<subseteq> {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < g (Y t w)}"
  proof (rule subsetI, clarsimp)
    fix \<omega> c' assume \<omega>: "\<omega> \<in> space M" and le: "ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>" and c': "c' < c"
    show "\<exists>t\<ge>0. ennreal t < \<zeta> \<omega> \<and> c' < g (Y t \<omega>)"
    proof (cases "c' < 0")
      case True
      then show ?thesis using lp.zeta_pos[of \<omega>] nn[of "put\<^bsub>x\<^esub> Z (Y 0 \<omega>)"] by (intro exI[of _ 0]) (simp add: g_def)
    next
      case False
      have "ereal c' < (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>" by (rule less_le_trans[OF _ le]) (simp add: c')
      then obtain e where e: "e \<in> {(case fst (dest_SHP (SDE x b \<sigma> H) Z \<omega>) t of Some v \<Rightarrow> app_sdl (SdL_fun \<phi>) v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP (SDE x b \<sigma> H) Z \<omega>)}" "ereal c' < e"
        unfolding fdia_app[of "SDE x b \<sigma> H" _ Z \<omega>] by (auto simp: less_Sup_iff)
      then obtain t where t0: "0 \<le> t" and tle: "ereal t \<le> enn2ereal (\<zeta> \<omega>)"
        and eq: "e = (case SHP_process (SDE x b \<sigma> H) Z t \<omega> of Some v \<Rightarrow> app_sdl (SdL_fun \<phi>) v \<omega> | None \<Rightarrow> 0)"
        using ok by (auto simp: SDE_rep SHP_process.rep_eq \<zeta>_def)
      have reach: "sde_reach Y \<zeta> t \<omega>"
      proof (rule ccontr)
        assume nr: "\<not> sde_reach Y \<zeta> t \<omega>"
        have "e = 0" using eq nr ok by (simp add: SHP_process_SDE Y_def \<zeta>_def)
        then show False using e(2) False by simp
      qed
      have ev: "e = ereal (g (Y t \<omega>))"
        using eq reach ok by (simp add: SHP_process_SDE Y_def \<zeta>_def g_def SdL_fun.rep_eq)
      have gt: "c' < g (Y t \<omega>)" using e(2) ev by simp
      from reach have "ennreal t < \<zeta> \<omega> \<or> (ennreal t = \<zeta> \<omega> \<and> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t))"
        unfolding sde_reach_def by blast
      then show ?thesis
      proof
        assume "ennreal t < \<zeta> \<omega>" then show ?thesis using t0 gt by blast
      next
        assume r: "ennreal t = \<zeta> \<omega> \<and> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t)"
        then have et: "ennreal t = \<zeta> \<omega>" and lim: "((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t)" by blast+
        have tpos: "0 < t"
        proof (rule ccontr)
          assume "\<not> 0 < t"
          then have "t = 0" using t0 by simp
          then show False using et lp.zeta_pos[of \<omega>] by simp
        qed
        have Ycl: "Y t \<omega> \<in> closure G" using props t0 unfolding sde_sol_props_def by blast
        have evI: "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
          using tpos by (auto simp: eventually_at_left intro!: exI[of _ 0])
        have evG: "eventually (\<lambda>s. Y s \<omega> \<in> closure G) (at_left t)"
          using props by (intro eventually_mono[OF evI]) (auto simp: sde_sol_props_def)
        have tend: "((\<lambda>s. g (Y s \<omega>)) \<longlongrightarrow> g (Y t \<omega>)) (at_left t)"
          by (rule continuous_on_tendsto_compose[OF cl lim Ycl evG])
        have ev2: "eventually (\<lambda>s. c' < g (Y s \<omega>)) (at_left t)"
          using tend gt by (rule order_tendstoD(1))
        obtain b where b: "b < t" "\<And>y. b < y \<Longrightarrow> y < t \<Longrightarrow> (0 < y \<and> y < t) \<and> c' < g (Y y \<omega>)"
          using eventually_conj[OF evI ev2] tpos by (auto simp: eventually_at_left)
        define s where "s = (max b 0 + t) / 2"
        have s: "0 \<le> s" "s < t" "c' < g (Y s \<omega>)"
        proof -
          have "b < s" "s < t" "0 < s" using b(1) tpos unfolding s_def by auto
          then show "0 \<le> s" "s < t" "c' < g (Y s \<omega>)" using b(2)[of s] by auto
        qed
        have "ennreal s < \<zeta> \<omega>" using s(2) s(1) et[symmetric] by (simp add: ennreal_lessI)
        then show ?thesis using s by blast
      qed
    qed
  qed
  have Fs: "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < g (Y t w)} \<in> sets M"
    by (rule lp.ville_lsde(3)[OF Gopen subset_refl c2g nnG genG intg c])
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  show ?thesis using sub ville Fs by (intro bexI[of _ "{w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < g (Y t w)}"]) auto
qed

lemma SDE_ville:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "c * \<P>(\<omega> in M. ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>) \<le> \<phi> Z"
proof -
  obtain B where B: "B \<in> sets M" "{\<omega>\<in>space M. ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B"
    "c * measure M B \<le> \<phi> Z" using SDE_ville_aux[OF ok c2 c nn gen] by blast
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have "c * \<P>(\<omega> in M. ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>) \<le> c * measure M B"
    using c B by (intro mult_left_mono finite_measure.finite_measure_mono[OF fm _ B(1)]) auto
  then show ?thesis using B(3) by linarith
qed


text \<open> The premise @{text "H \<longrightarrow>\<^sub>S L \<dots> \<le> 0"} gives the pointwise generator bound on the domain. \<close>

lemma SdL_imp_L_le_0:
  assumes "H \<longrightarrow>\<^sub>S f \<le> (0 :: ('o, 't) sdl)"
  shows "\<And>s \<omega>. H s \<Longrightarrow> app_sdl f s \<omega> \<le> 0"
proof -
  fix s \<omega> assume Hs: "H s"
  have "app_sdl (H \<longrightarrow>\<^sub>S f) s \<omega> \<le> app_sdl 0 s \<omega>"
    using assms by (simp add: less_eq_sdl.rep_eq le_fun_def)
  then show "app_sdl f s \<omega> \<le> 0"
    using Hs by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
qed

subsection \<open> The differential rule \<close>

text \<open> The differential rule (Platzer Thm 4), for an SDE run after a program with a
  deterministic end state. A random end state needs the flow theorem (Phase 5b). \<close>

text_raw \<open>\DefineSnippet{SdL_axioms_prob}{\<close>
theorem diff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>) \<le> p"
text_raw \<open>}%EndSnippet\<close>
  \<comment> \<open>Sketch. 0 \<le> p (pos: 0 \<le> \<langle>\<alpha>\<rangle> f \<le> k p). If 1 \<le> p: prob_space.prob_le_1 (or measure 0 if
    not measurable). Otherwise k p < k, so by fdia_seq_ends the event is contained in
    E = {\<omega>. \<exists>Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<and> k \<le> \<langle>SDE\<rangle> f Z'' \<omega>} = {SHP_ends_in \<alpha> Z \<omega> Z' \<and>
    k \<le> \<langle>SDE\<rangle> f Z' \<omega>} (SHP_det_end). If no \<omega> ends in Z', E is empty. Otherwise
    F Z' \<le> k p (fdia_ends_in). If sde_ok x b \<sigma> H Z': SDE_ville with c = k (the generator
    premise from H \<longrightarrow>_S \<dots> \<le> 0 at the states put x Z' v with H; SdL_imp_def, iverson) gives
    k \<cdot> P(k \<le> \<langle>SDE\<rangle> f Z') \<le> F Z' \<le> k p; transfer to the event by monotonicity (measure 0 if the
    event is not measurable). If not sde_ok: \<langle>SDE\<rangle> f Z' \<omega> = F Z' \<le> k p < k, so E is empty.\<close>
proof -
  note vwb = assms(1)
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have fnn: "\<And>s \<omega>. 0 \<le> app_sdl ?f s \<omega>" using nn' by (simp add: SdL_fun.rep_eq)
  have dia0: "0 \<le> (\<langle>\<alpha>\<rangle> ?f) Z w0"
  proof -
    have t0: "0 \<le> snd (dest_SHP \<alpha> Z w0)"
      using SHP_time_nonneg[of \<alpha> Z w0] by (simp add: SHP_time.rep_eq)
    have "(case fst (dest_SHP \<alpha> Z w0) 0 of Some v \<Rightarrow> app_sdl ?f v w0 | None \<Rightarrow> 0)
        \<le> (\<langle>\<alpha>\<rangle> ?f) Z w0"
      unfolding fdia_app[of \<alpha> ?f Z w0] using t0 by (intro Sup_upper) (auto intro!: exI[of _ 0] simp: zero_ereal_def)
    then show ?thesis using fnn by (auto split: option.splits intro: order_trans)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 assms(6)[of w0] by (rule order_trans)
    then show ?thesis using assms(5) by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 assms(5) by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>}"
    have inE: "SHP_ends_in \<alpha> Z \<omega> Z' \<and> ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>" by simp
      note sp = fdia_seq_ends[of \<alpha> "SDE x b \<sigma> H" ?f Z \<omega>]
      have a1: "(\<langle>\<alpha>\<rangle> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF assms(6)]) (simp add: kp)
      show ?thesis
      proof (cases "SHP_ends_in \<alpha> Z \<omega> Z'")
        case True
        have eq: "{(\<langle>SDE x b \<sigma> H\<rangle> ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''} = {(\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' \<omega>}"
          using True assms(9) unfolding SHP_det_end_def by blast
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle> ?f) Z \<omega>) ((\<langle>SDE x b \<sigma> H\<rangle> ?f) Z' \<omega>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 True unfolding le_sup_iff by (auto dest: leD)
      next
        case False
        have eq: "{(\<langle>SDE x b \<sigma> H\<rangle> ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''} = {}"
          using False assms(9) unfolding SHP_det_end_def by blast
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle> ?f) Z \<omega>) (-\<infinity>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 by simp
      qed
    qed
    show ?thesis
    proof (cases "?E = {}")
      case True
      have e: "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>} = {}" using True by blast
      show ?thesis by (simp only: e) (simp add: p0)
    next
      case False
      then obtain w1 where w1: "w1 \<in> ?E" by blast
      have e1: "SHP_ends_in \<alpha> Z w1 Z'" using inE[OF w1] by blast
      have fZ': "\<phi> Z' \<le> k * p"
      proof -
        have "ereal (\<phi> Z') \<le> (\<langle>\<alpha>\<rangle> ?f) Z w1"
          using fdia_ends_in[OF e1, of ?f] by (simp add: SdL_fun.rep_eq)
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

subsection \<open> The differential rule for a random end state on the slice \<close>

text \<open> Ville's bound for the SDE started at a random point of one slice, on an initial
  event @{term A} where that point is in the domain. \<close>

text \<open> Pointwise approximation of the diamond value: if the diamond from an admissible
  state reaches @{term c}, then for every @{term "c' < c"} the path, strictly before its
  exit time, has formula value above @{term "c'"} (at the exit time via the left limit and
  continuity on the closure of the slice). \<close>

lemma SDE_reach_approx:
  assumes ok: "sde_ok x b \<sigma> H k" and c2: "sde_c2 x H \<phi>" and nn: "\<And>k. 0 \<le> \<phi> k" and c': "c' < c"
    and le: "ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) k \<omega>"
  shows "\<exists>t\<ge>0. ennreal t < sde_exit x b \<sigma> H k \<omega> \<and> c' < \<phi> (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>))"
proof -
  have vwb: "vwb_lens x" using ok by (simp add: sde_ok_def)
  define G where "G = {v. H (put\<^bsub>x\<^esub> k v)}"
  define g where "g = (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
  define Y where "Y = sde_path x b \<sigma> H k"
  define \<zeta> where "\<zeta> = sde_exit x b \<sigma> H k"
  have props: "sde_sol_props G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (get\<^bsub>x\<^esub> k) Y \<zeta>"
    using sde_ok_props[OF ok] unfolding G_def Y_def \<zeta>_def .
  have zpos: "0 < \<zeta> \<omega>" using props unfolding sde_sol_props_def by blast
  have cl: "continuous_on (closure G) g"
    using c2 ok unfolding sde_c2_def g_def G_def sde_ok_def by blast
  have "\<exists>t\<ge>0. ennreal t < \<zeta> \<omega> \<and> c' < g (Y t \<omega>)"
  proof (cases "c' < 0")
    case True
    then show ?thesis using zpos nn[of "put\<^bsub>x\<^esub> k (Y 0 \<omega>)"] by (intro exI[of _ 0]) (simp add: g_def)
  next
    case False
    have "ereal c' < (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) k \<omega>" by (rule less_le_trans[OF _ le]) (simp add: c')
    then obtain e where e: "e \<in> {(case fst (dest_SHP (SDE x b \<sigma> H) k \<omega>) t of Some v \<Rightarrow> app_sdl (SdL_fun \<phi>) v \<omega> | None \<Rightarrow> 0)
               | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP (SDE x b \<sigma> H) k \<omega>)}" "ereal c' < e"
      unfolding fdia_app[of "SDE x b \<sigma> H" _ k \<omega>] by (auto simp: less_Sup_iff)
    then obtain t where t0: "0 \<le> t" and tle: "ereal t \<le> enn2ereal (\<zeta> \<omega>)"
      and eq: "e = (case SHP_process (SDE x b \<sigma> H) k t \<omega> of Some v \<Rightarrow> app_sdl (SdL_fun \<phi>) v \<omega> | None \<Rightarrow> 0)"
      using ok by (auto simp: SDE_rep SHP_process.rep_eq \<zeta>_def)
    have reach: "sde_reach Y \<zeta> t \<omega>"
    proof (rule ccontr)
      assume nr: "\<not> sde_reach Y \<zeta> t \<omega>"
      have "e = 0" using eq nr ok by (simp add: SHP_process_SDE Y_def \<zeta>_def)
      then show False using e(2) False by simp
    qed
    have ev: "e = ereal (g (Y t \<omega>))"
      using eq reach ok by (simp add: SHP_process_SDE Y_def \<zeta>_def g_def SdL_fun.rep_eq)
    have gt: "c' < g (Y t \<omega>)" using e(2) ev by simp
    from reach have "ennreal t < \<zeta> \<omega> \<or> (ennreal t = \<zeta> \<omega> \<and> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t))"
      unfolding sde_reach_def by blast
    then show ?thesis
    proof
      assume "ennreal t < \<zeta> \<omega>" then show ?thesis using t0 gt by blast
    next
      assume r: "ennreal t = \<zeta> \<omega> \<and> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t)"
      then have et: "ennreal t = \<zeta> \<omega>" and lim: "((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t)" by blast+
      have tpos: "0 < t"
      proof (rule ccontr)
        assume "\<not> 0 < t"
        then have "t = 0" using t0 by simp
        then show False using et zpos by simp
      qed
      have Ycl: "Y t \<omega> \<in> closure G" using props t0 unfolding sde_sol_props_def by blast
      have evI: "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
        using tpos by (auto simp: eventually_at_left intro!: exI[of _ 0])
      have evG: "eventually (\<lambda>s. Y s \<omega> \<in> closure G) (at_left t)"
        using props by (intro eventually_mono[OF evI]) (auto simp: sde_sol_props_def)
      have tend: "((\<lambda>s. g (Y s \<omega>)) \<longlongrightarrow> g (Y t \<omega>)) (at_left t)"
        by (rule continuous_on_tendsto_compose[OF cl lim Ycl evG])
      have ev2: "eventually (\<lambda>s. c' < g (Y s \<omega>)) (at_left t)"
        using tend gt by (rule order_tendstoD(1))
      obtain b where b: "b < t" "\<And>y. b < y \<Longrightarrow> y < t \<Longrightarrow> (0 < y \<and> y < t) \<and> c' < g (Y y \<omega>)"
        using eventually_conj[OF evI ev2] tpos by (auto simp: eventually_at_left)
      define s where "s = (max b 0 + t) / 2"
      have s: "0 \<le> s" "s < t" "c' < g (Y s \<omega>)"
      proof -
        have "b < s" "s < t" "0 < s" using b(1) tpos unfolding s_def by auto
        then show "0 \<le> s" "s < t" "c' < g (Y s \<omega>)" using b(2)[of s] by auto
      qed
      have "ennreal s < \<zeta> \<omega>" using s(2) s(1) et[symmetric] by (simp add: ennreal_lessI)
      then show ?thesis using s by blast
    qed
  qed
  then show ?thesis unfolding g_def Y_def \<zeta>_def .
qed

lemma SDE_ville_random_aux:
  assumes x: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H"
    and c2: "sde_c2 x H \<phi>" and c: "0 < c" and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)"
    and A: "A \<in> sets (ito_augment M F 0)" and AH: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R \<omega>))"
    and bnd: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<le> B"
  shows "\<exists>E\<in>sets M. {\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<partial>M)"
  \<comment> \<open>Sketch. Slice G through Z, flow (\<Phi>, \<zeta>) = sde_slice_flow (sde_slice_flow_ok); by
    sde_path_put / sde_exit_put, the SDE from put x Z v runs along \<Phi> v, \<zeta> v. Exhaust G by
    compact K_m = closure (ito_lsde_exhaust G m) (A_m = A \<inter> R^-1 K_m \<in> ito_augment M F 0,
    increasing, union A). Fix v0 \<in> G; for m large v0 \<in> K_m; \<xi>_m = R on A_m, v0 off A_m:
    ito_lsde_flow_substitution gives ito_lsde_props for \<xi>_m with paths \<Phi> (\<xi>_m w), hence
    ito_lsde_process (ito_lsde_props_process). ville_lsde_event (Ito_Dynkin) with
    weight A_m (\<phi>(\<xi>_m) bounded by max B (\<phi> v0), so integrable) bounds
    c P(A_m \<inter> approx event) \<le> \<integral>_(A_m) \<phi>(put x Z R) \<le> \<integral>_A \<dots> (non-negativity). As in
    SDE_ville_aux the target event on A_m is inside A_m \<inter> approx event (left limit at the
    exit time + continuity of \<phi> on the closure of the slice). E = \<Union>m (A_m \<inter> approx_m);
    continuity from below.\<close>
proof -
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have subA: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
  have Asp: "A \<subseteq> space M" using sets.sets_into_space[OF A] by simp
  have AM: "A \<in> sets M" using A subA unfolding subalgebra_def by blast
  have Rm: "R \<in> borel_measurable M" by (rule measurable_from_subalg[OF subA R])
  define G where "G = {v. H (put\<^bsub>x\<^esub> Z v)}"
  define g where "g = (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> Z v))"
  define \<Phi> where "\<Phi> = fst (sde_slice_flow x b \<sigma> H Z)"
  define \<zeta> where "\<zeta> = snd (sde_slice_flow x b \<sigma> H Z)"
  have pp: "put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> Z v) u = put\<^bsub>x\<^esub> Z u" for u v using x by simp
  have Gopen: "open G" using op unfolding sde_open_def G_def by blast
  have coef: "ito_lsde_coeffs G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v))"
    using co unfolding G_def by (rule sde_coeffs_ito_lsde)
  have flow: "ito_lsde_flow G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) \<Phi> \<zeta>"
    using sde_slice_flow_ok[OF x co op, of Z] unfolding G_def \<Phi>_def \<zeta>_def .
  have okA: "sde_ok x b \<sigma> H (put\<^bsub>x\<^esub> Z (R \<omega>))" if "\<omega> \<in> A" for \<omega>
    using x co op AH[OF that] unfolding sde_ok_def by blast
  have RG: "R \<omega> \<in> G" if "\<omega> \<in> A" for \<omega> using AH[OF that] unfolding G_def by simp
  define P where "P = (\<lambda>\<omega>. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> (R \<omega>) \<omega> \<and> c' < g (\<Phi> (R \<omega>) t \<omega>))"
  have reachP: "P \<omega>" if wA: "\<omega> \<in> A" and wle: "ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>" for \<omega>
  proof -
    have "\<exists>t\<ge>0. ennreal t < \<zeta> (R \<omega>) \<omega> \<and> c' < g (\<Phi> (R \<omega>) t \<omega>)" if c': "c' < c" for c'
    proof -
      have "\<exists>t\<ge>0. ennreal t < sde_exit x b \<sigma> H (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>
          \<and> c' < \<phi> (put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> Z (R \<omega>)) (sde_path x b \<sigma> H (put\<^bsub>x\<^esub> Z (R \<omega>)) t \<omega>))"
        by (rule SDE_reach_approx[OF okA[OF wA] c2 nn c' wle])
      then show ?thesis by (simp add: sde_path_put[OF x] sde_exit_put[OF x] pp \<Phi>_def \<zeta>_def g_def)
    qed
    then show ?thesis unfolding P_def by blast
  qed
  show ?thesis
  proof (cases "A = {}")
    case True
    have "0 \<le> (\<integral>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<partial>M)"
      using nn by (intro integral_nonneg_AE AE_I2 mult_nonneg_nonneg) auto
    then show ?thesis using True by (intro bexI[of _ "{}"]) auto
  next
    case False
    then obtain w0 where w0: "w0 \<in> A" by blast
    define v0 where "v0 = R w0"
    have v0G: "v0 \<in> G" using RG[OF w0] unfolding v0_def .
    have Hk0: "H (put\<^bsub>x\<^esub> Z v0)" using AH[OF w0] unfolding v0_def .
    have c2k: "(\<exists>f' f''. ito_c2_on G g f' f'') \<and> continuous_on (closure G) g"
      using c2[unfolded sde_c2_def, rule_format, OF Hk0] unfolding G_def g_def by (simp add: pp)
    then obtain f' f'' where c2g: "ito_c2_on G g f' f''" by blast
    have cl: "continuous_on (closure G) g" using c2k by blast
    have nnG: "\<And>v. v \<in> G \<Longrightarrow> 0 \<le> g v" using nn unfolding g_def by simp
    have genG: "ito_generator (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) f' f'' v \<le> 0" if v: "v \<in> G" for v
    proof -
      have Hv: "H (put\<^bsub>x\<^esub> Z v)" using v unfolding G_def by simp
      have "ereal (ito_generator (\<lambda>u. b (put\<^bsub>x\<^esub> Z u)) (\<lambda>u. \<sigma> (put\<^bsub>x\<^esub> Z u)) f' f'' v) \<le> 0"
        using gen[OF Hv] by (simp add: L_SdL_fun_slice[OF x op c2g[unfolded g_def G_def] Hv])
      then show ?thesis by simp
    qed
    define g' where "g' = (\<lambda>v. if v \<in> closure G then g v else 0)"
    have g'm: "g' \<in> borel_measurable borel"
      unfolding g'_def by (rule borel_measurable_continuous_on_if[OF _ cl]) (auto intro: continuous_on_const)
    obtain m0 where m0: "v0 \<in> ito_lsde_exhaust G m0"
      using v0G ito_lsde_exhaust_UN[OF Gopen] by blast
    define K where "K n = closure (ito_lsde_exhaust G (m0 + n))" for n
    have Kc: "compact (K n)" "K n \<subseteq> G" for n
      unfolding K_def using ito_lsde_exhaust_closure_subset[OF Gopen] by blast+
    have Kinc: "K n \<subseteq> K (Suc n)" for n
    proof -
      have "K n \<subseteq> ito_lsde_exhaust G (Suc (m0 + n))"
        unfolding K_def using ito_lsde_exhaust_closure_subset(2)[OF Gopen] by blast
      also have "\<dots> \<subseteq> K (Suc n)" unfolding K_def by (simp add: closure_subset)
      finally show ?thesis .
    qed
    have v0K: "v0 \<in> K n" for n
    proof -
      have "v0 \<in> ito_lsde_exhaust G (m0 + n)"
        using m0 ito_lsde_exhaust_mono[of m0 "m0 + n" G] by auto
      then show ?thesis unfolding K_def by (rule subsetD[OF closure_subset])
    qed
    define An where "An n = A \<inter> R -` K n" for n
    have Anm: "An n \<in> sets (ito_augment M F 0)" for n
    proof -
      have "R -` K n \<inter> space (ito_augment M F 0) \<in> sets (ito_augment M F 0)"
        by (rule measurable_sets[OF R]) (use Kc(1)[of n] in \<open>auto intro: borel_closed compact_imp_closed\<close>)
      then have "A \<inter> (R -` K n \<inter> space (ito_augment M F 0)) \<in> sets (ito_augment M F 0)"
        using A by blast
      moreover have "A \<inter> (R -` K n \<inter> space (ito_augment M F 0)) = An n"
        using Asp unfolding An_def by auto
      ultimately show ?thesis by simp
    qed
    have AnA: "An n \<subseteq> A" for n unfolding An_def by blast
    have Aninc: "An n \<subseteq> An (Suc n)" for n using Kinc[of n] unfolding An_def by blast
    have AnU: "\<exists>n. \<omega> \<in> An n" if wA: "\<omega> \<in> A" for \<omega>
    proof -
      obtain n where n: "R \<omega> \<in> ito_lsde_exhaust G n"
        using RG[OF wA] ito_lsde_exhaust_UN[OF Gopen] by blast
      have "R \<omega> \<in> ito_lsde_exhaust G (m0 + n)"
        using n ito_lsde_exhaust_mono[of n "m0 + n" G] by auto
      then have "R \<omega> \<in> K n" unfolding K_def by (rule subsetD[OF closure_subset])
      then show ?thesis using wA unfolding An_def by blast
    qed
    define h where "h = (\<lambda>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)))"
    have hg: "h \<omega> = indicator A \<omega> * g' (R \<omega>)" for \<omega>
      using RG unfolding h_def g'_def g_def by (cases "\<omega> \<in> A") (auto simp: closure_subset[THEN subsetD])
    have hm: "h \<in> borel_measurable M"
      unfolding hg[abs_def] using AM g'm Rm by (intro borel_measurable_times borel_measurable_indicator measurable_compose[OF Rm]) auto
    have hnn: "0 \<le> h \<omega>" for \<omega> unfolding h_def using nn by (simp add: mult_nonneg_nonneg)
    have hint: "integrable M h"
    proof (rule finite_measure.integrable_const_bound[OF fm, of _ "max B 0"])
      show "AE \<omega> in M. norm (h \<omega>) \<le> max B 0"
        by (rule AE_I2) (use hnn bnd in \<open>auto simp: h_def indicator_def intro: order_trans[OF _ max.cobounded1]\<close>)
    qed (rule hm)
    define E where "E n = {\<omega>\<in>space M. \<omega> \<in> An n \<and> P \<omega>}" for n
    have step: "E n \<in> sets M \<and> c * measure M (E n) \<le> (\<integral>\<omega>. h \<omega> \<partial>M)" for n
    proof -
      define \<xi> where "\<xi> = (\<lambda>\<omega>. if \<omega> \<in> An n then R \<omega> else v0)"
      have Ansp: "An n \<subseteq> space M" using AnA Asp by blast
      have setn: "{\<omega> \<in> space (ito_augment M F 0). \<omega> \<in> An n} \<in> sets (ito_augment M F 0)"
      proof -
        have "{\<omega> \<in> space (ito_augment M F 0). \<omega> \<in> An n} = An n" using Ansp by auto
        then show ?thesis using Anm[of n] by simp
      qed
      have \<xi>m: "\<xi> \<in> borel_measurable (ito_augment M F 0)"
        unfolding \<xi>_def by (rule measurable_If[OF R measurable_const setn]) simp
      have \<xi>K: "\<xi> \<omega> \<in> K n" for \<omega> unfolding \<xi>_def An_def using v0K by auto
      have \<xi>R: "\<xi> \<omega> = R \<omega>" if "\<omega> \<in> An n" for \<omega> using that unfolding \<xi>_def by simp
      have subst: "ito_lsde_props G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) \<xi> (\<lambda>t w. \<Phi> (\<xi> w) t w) (\<lambda>w. \<zeta> (\<xi> w) w)"
        by (rule ito_lsde_flow_substitution[OF Gopen coef flow \<xi>m Kc(1) Kc(2) \<xi>K])
      have \<xi>G: "\<And>w. \<xi> w \<in> G" using \<xi>K Kc(2) by blast
      interpret lp: ito_lsde_process W F G "\<lambda>v. b (put\<^bsub>x\<^esub> Z v)" "\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)"
          \<xi> "\<lambda>t w. \<Phi> (\<xi> w) t w" "\<lambda>w. \<zeta> (\<xi> w) w"
        by (rule ito_lsde_props_process[OF subst Gopen coef \<xi>G])
      have \<xi>mM: "\<xi> \<in> borel_measurable M" by (rule measurable_from_subalg[OF subA \<xi>m])
      obtain C where C: "\<And>v. v \<in> K n \<Longrightarrow> \<bar>g v\<bar> \<le> C"
      proof -
        have "bounded (g ` K n)"
          by (rule compact_imp_bounded[OF compact_continuous_image[OF continuous_on_subset[OF cl] Kc(1)]])
            (use Kc(2) closure_subset in blast)
        then show thesis using that unfolding bounded_iff by auto
      qed
      have intg: "integrable M (\<lambda>w. g (\<xi> w))"
      proof (rule finite_measure.integrable_const_bound[OF fm, of _ C])
        show "AE w in M. norm (g (\<xi> w)) \<le> C" using C \<xi>K by (intro AE_I2) simp
        have "(\<lambda>w. g' (\<xi> w)) \<in> borel_measurable M" by (rule measurable_compose[OF \<xi>mM g'm])
        moreover have "g' (\<xi> w) = g (\<xi> w)" for w
          unfolding g'_def using subsetD[OF closure_subset \<xi>G[of w]] by simp
        ultimately show "(\<lambda>w. g (\<xi> w)) \<in> borel_measurable M" by simp
      qed
      note ev = lp.ville_lsde_event[OF Gopen subset_refl c2g nnG genG intg c Anm[of n]]
      have eq: "{w\<in>space M. w \<in> An n \<and> (\<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> (\<xi> w) w \<and> c' < g (\<Phi> (\<xi> w) t w))} = E n"
        unfolding E_def P_def by (auto simp: \<xi>R)
      have eqI: "(\<integral>w. indicator (An n) w * g (\<xi> w) \<partial>M) = (\<integral>w. indicator (An n) w * g (R w) \<partial>M)"
        by (rule Bochner_Integration.integral_cong[OF refl]) (auto simp: \<xi>R indicator_def)
      have hn_le: "indicator (An n) w * g (R w) \<le> h w" for w
        using AnA nnG RG unfolding h_def g_def by (cases "w \<in> An n") (auto simp: indicator_def mult_nonneg_nonneg nn)
      have hn_nn: "0 \<le> indicator (An n) w * g (R w)" for w
        using AnA nnG RG by (cases "w \<in> An n") (auto simp: indicator_def)
      have AnM: "An n \<in> sets M" using Anm[of n] subA unfolding subalgebra_def by blast
      have hnm: "(\<lambda>w. indicator (An n) w * g (R w)) \<in> borel_measurable M"
      proof -
        have "(\<lambda>w. indicator (An n) w * g' (R w)) \<in> borel_measurable M"
          using AnM g'm Rm by (intro borel_measurable_times borel_measurable_indicator measurable_compose[OF Rm]) auto
        moreover have "indicator (An n) w * g' (R w) = indicator (An n) w * g (R w)" for w
        proof (cases "w \<in> An n")
          case True
          then have "R w \<in> closure G" using AnA RG closure_subset by blast
          then show ?thesis unfolding g'_def by simp
        next
          case False
          then show ?thesis by simp
        qed
        ultimately show ?thesis by simp
      qed
      have hnint: "integrable M (\<lambda>w. indicator (An n) w * g (R w))"
        by (rule Bochner_Integration.integrable_bound[OF hint hnm]) (use hn_nn hn_le hnn in \<open>auto intro!: AE_I2 intro: order_trans\<close>)
      have "(\<integral>w. indicator (An n) w * g (R w) \<partial>M) \<le> (\<integral>w. h w \<partial>M)"
        by (rule integral_mono[OF hnint hint hn_le])
      then show ?thesis using ev(3,4) eq eqI by simp
    qed
    have Em: "\<And>n. E n \<in> sets M" using step by blast
    have Einc: "incseq E"
      by (rule incseq_SucI) (use Aninc in \<open>unfold E_def, blast\<close>)
    have lim: "(\<lambda>n. measure M (E n)) \<longlonglongrightarrow> measure M (\<Union>n. E n)"
      by (rule finite_measure.finite_Lim_measure_incseq[OF fm _ Einc]) (use Em in auto)
    have "c * measure M (\<Union>n. E n) \<le> (\<integral>\<omega>. h \<omega> \<partial>M)"
      by (rule LIMSEQ_le_const2[OF tendsto_mult[OF tendsto_const lim]]) (use step in auto)
    moreover have "(\<Union>n. E n) \<in> sets M" using Em by blast
    moreover have "{\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> (\<Union>n. E n)"
    proof (rule subsetI, clarify)
      fix \<omega> assume \<omega>: "\<omega> \<in> space M" "\<omega> \<in> A" "ereal c \<le> (\<langle>SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>"
      obtain n where "\<omega> \<in> An n" using AnU \<omega>(2) by blast
      then show "\<omega> \<in> (\<Union>n. E n)" using \<omega> reachP unfolding E_def by blast
    qed
    ultimately show ?thesis unfolding h_def by blast
  qed
qed

text \<open> The differential rule when the prefix ends, on an initial event @{term A}, at a
  random point @{term "put\<^bsub>x\<^esub> Z' (R \<omega>)"} of one slice, and does not end otherwise. This
  covers random assignments to the moving coordinate followed by tests. \<close>

theorem diff_random:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> (SdL_fun \<phi>)) Z \<omega>) \<le> p"
  \<comment> \<open>Sketch. As diff: if 1 \<le> p trivial; else k p < k and, by fdia_seq_ends, the event is
    inside {\<omega> \<in> A. k \<le> \<langle>SDE\<rangle> \<phi> (put x Z' (R \<omega>)) \<omega>}. On A, \<phi> (put x Z' (R \<omega>)) \<le> k p
    (fdia_ends_in). Split A by A_H = A \<inter> {H (put x Z' (R \<omega>))} (in ito_augment M F 0:
    the slice is open, R measurable): off A_H the SDE is not ok and the diamond is
    \<phi> \<le> k p < k (SDE_not_ok_fdia). On A_H apply SDE_ville_random_aux with B = k p:
    k \<cdot> measure \<le> \<integral> indicator A_H \<cdot> \<phi> \<le> k p.\<close>
proof -
  note vwb = assms(1)
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have fnn: "\<And>s \<omega>. 0 \<le> app_sdl ?f s \<omega>" using nn' by (simp add: SdL_fun.rep_eq)
  have dia0: "0 \<le> (\<langle>\<alpha>\<rangle> ?f) Z w0"
  proof -
    have t0: "0 \<le> snd (dest_SHP \<alpha> Z w0)"
      using SHP_time_nonneg[of \<alpha> Z w0] by (simp add: SHP_time.rep_eq)
    have "(case fst (dest_SHP \<alpha> Z w0) 0 of Some v \<Rightarrow> app_sdl ?f v w0 | None \<Rightarrow> 0)
        \<le> (\<langle>\<alpha>\<rangle> ?f) Z w0"
      unfolding fdia_app[of \<alpha> ?f Z w0] using t0 by (intro Sup_upper) (auto intro!: exI[of _ 0] simp: zero_ereal_def)
    then show ?thesis using fnn by (auto split: option.splits intro: order_trans)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 assms(6)[of w0] by (rule order_trans)
    then show ?thesis using assms(5) by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 assms(5) by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>}"
    have inE: "\<omega> \<in> A \<and> ereal k \<le> (\<langle>SDE x b \<sigma> H\<rangle> ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> (\<langle>\<alpha> ; SDE x b \<sigma> H\<rangle> ?f) Z \<omega>" by simp
      note sp = fdia_seq_ends[of \<alpha> "SDE x b \<sigma> H" ?f Z \<omega>]
      have a1: "(\<langle>\<alpha>\<rangle> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF assms(6)]) (simp add: kp)
      show ?thesis
      proof (cases "\<omega> \<in> A")
        case True
        have eq: "{(\<langle>SDE x b \<sigma> H\<rangle> ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''}
            = {(\<langle>SDE x b \<sigma> H\<rangle> ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>}"
          using True ends by auto
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle> ?f) Z \<omega>) ((\<langle>SDE x b \<sigma> H\<rangle> ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 True unfolding le_sup_iff by (auto dest: leD)
      next
        case False
        have eq: "{(\<langle>SDE x b \<sigma> H\<rangle> ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''} = {}"
          using False ends by auto
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle> ?f) Z \<omega>) (-\<infinity>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 by simp
      qed
    qed
    have fA: "\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> k * p" if "\<omega> \<in> A" for \<omega>
    proof -
      have "ereal (\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>))) \<le> (\<langle>\<alpha>\<rangle> ?f) Z \<omega>"
        using fdia_ends_in[of \<alpha> Z \<omega> "put\<^bsub>x\<^esub> Z' (R \<omega>)" ?f] ends that by (simp add: SdL_fun.rep_eq)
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

end

end

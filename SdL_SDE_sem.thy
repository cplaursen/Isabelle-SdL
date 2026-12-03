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

lemma sde_sol_props_exist:
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "x0 \<in> G"
  shows "\<exists>Y \<zeta>. sde_sol_props G b \<sigma> x0 Y \<zeta>"
  by (rule ito_lsde_exists_deterministic[OF assms]) (unfold sde_sol_props_def, blast)

definition sde_sol :: "real set \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> (real \<Rightarrow> real) \<Rightarrow> real \<Rightarrow>
    (real \<Rightarrow> 'a \<Rightarrow> real) \<times> ('a \<Rightarrow> ennreal)" where
"sde_sol G b \<sigma> x0 = (SOME p. sde_sol_props G b \<sigma> x0 (fst p) (snd p))"

lemma sde_sol:
  assumes "open G" "ito_lsde_coeffs G b \<sigma>" "x0 \<in> G"
  shows "sde_sol_props G b \<sigma> x0 (fst (sde_sol G b \<sigma> x0)) (snd (sde_sol G b \<sigma> x0))"
proof -
  obtain Y \<zeta> where "sde_sol_props G b \<sigma> x0 Y \<zeta>" using sde_sol_props_exist[OF assms] by blast
  then show ?thesis
    unfolding sde_sol_def by (rule someI[of "\<lambda>p. sde_sol_props G b \<sigma> x0 (fst p) (snd p)" "(Y, \<zeta>)", simplified])
qed

text \<open> The path of the moving coordinate and its exit time, from initial state @{term k}. \<close>

definition sde_path :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    real \<Rightarrow> 'a \<Rightarrow> real" where
"sde_path x b \<sigma> H k = fst (sde_sol {v. H (put\<^bsub>x\<^esub> k v)}
   (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (get\<^bsub>x\<^esub> k))"

definition sde_exit :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    'a \<Rightarrow> ennreal" where
"sde_exit x b \<sigma> H k = snd (sde_sol {v. H (put\<^bsub>x\<^esub> k v)}
   (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (get\<^bsub>x\<^esub> k))"

lemma sde_ok_props:
  assumes "sde_ok x b \<sigma> H k"
  shows "sde_sol_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
           (get\<^bsub>x\<^esub> k) (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)"
  unfolding sde_path_def sde_exit_def
proof (rule sde_sol)
  show "open {v. H (put\<^bsub>x\<^esub> k v)}" using assms by (simp add: sde_ok_def sde_open_def)
  show "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"
    using assms by (simp add: sde_ok_def sde_coeffs_ito_lsde)
  show "get\<^bsub>x\<^esub> k \<in> {v. H (put\<^bsub>x\<^esub> k v)}" using assms by (simp add: sde_ok_def)
qed

subsection \<open> The SDE program \<close>

text \<open> With admissible data, the trajectory is the solution up to and including the exit
  time, where it takes the frozen value (in the closure of the slice); it is undefined
  after a finite exit time, and the stop time is the exit time (@{term \<infinity>} if the solution
  neither leaves nor explodes). Otherwise the program stops immediately in @{term k}. \<close>

text_raw \<open>\DefineSnippet{SDE_def}{\<close>
definition SDE :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
"SDE x b \<sigma> H = mk_SHP (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if 0 \<le> t \<and> ennreal t \<le> sde_exit x b \<sigma> H k \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_exit x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"
text_raw \<open>}%EndSnippet\<close>

lemma SDE_rep: "dest_SHP (SDE x b \<sigma> H) = (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if 0 \<le> t \<and> ennreal t \<le> sde_exit x b \<sigma> H k \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_exit x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"
  unfolding SDE_def by (rule mk_SHP_inverse) (auto simp: wb_SHP_def)

lemma SHP_process_SDE:
  "SHP_process (SDE x b \<sigma> H) k t \<omega> =
   (if sde_ok x b \<sigma> H k
    then (if 0 \<le> t \<and> ennreal t \<le> sde_exit x b \<sigma> H k \<omega>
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
    then have "sde_path x b \<sigma> H k 0 \<omega> = get\<^bsub>x\<^esub> k"
      using sde_ok_props[OF True] by (simp add: sde_sol_props_def)
    with True x show ?thesis by (simp add: SHP_process_SDE)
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

text \<open> For a fixed initial state the trajectory is jointly measurable in time and outcome,
  and the stop time is measurable. The update @{term "put\<^bsub>x\<^esub> k"} must be measurable
  into the state space. \<close>

lemma SDE_process_measurable:
  assumes x: "vwb_lens x" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "(\<lambda>(t, \<omega>). SHP_process (SDE x b \<sigma> H) k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof (cases "sde_ok x b \<sigma> H k")
  case True
  have eq: "(\<lambda>(t, \<omega>). SHP_process (SDE x b \<sigma> H) k t \<omega>) =
     (\<lambda>p. if 0 \<le> fst p \<and> ennreal (fst p) \<le> sde_exit x b \<sigma> H k (snd p)
          then Some (put\<^bsub>x\<^esub> k ((\<lambda>(t, \<omega>). sde_path x b \<sigma> H k (max 0 t) \<omega>) p)) else None)"
    using True by (auto simp: SHP_process_SDE fun_eq_iff)
  have ex: "sde_exit x b \<sigma> H k \<in> borel_measurable M" by (rule sde_exit_measurable[OF True])
  note path = sde_path_measurable[OF True]
  show ?thesis
    unfolding eq
    by (intro measurable_If measurable_compose[OF measurable_compose[OF path put] measurable_Some_option_measure])
       (use ex in measurable)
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
    using ev by (rule eventually_mono) (use ok in \<open>auto simp: D_def fdia_val_def SHP_process_SDE\<close>)
  have V: "fdia_val (SDE x b \<sigma> H) f k t \<omega> = ?g (?Y t)"
    using tD ok by (auto simp: D_def fdia_val_def SHP_process_SDE)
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

subsection \<open> The differential rule \<close>

text \<open> The differential rule (Platzer Thm 4) for the concrete SDE programs is proved in
  Phase 5; until then it is the assumption of its own locale over the Brownian setting. \<close>

text_raw \<open>\DefineSnippet{SdL_axioms_prob}{\<close>
locale sdl_diff = sdl_brownian W F S
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure" +
  assumes diff: "\<lbrakk>vwb_lens x; sde_coeffs x b \<sigma> H; sde_open x H;
                  0 < k; \<And>\<omega>. SdL_fdia \<alpha> f Z \<omega> \<le> ereal (k * p); 0 \<le> f;
                  SdL_imp H (L x b \<sigma> f) \<le> 0\<rbrakk> \<Longrightarrow>
    \<P>(\<omega> in M. ereal k \<le> SdL_fdia (\<alpha> ; SDE x b \<sigma> H) f Z \<omega>) \<le> p"
text_raw \<open>}%EndSnippet\<close>

end

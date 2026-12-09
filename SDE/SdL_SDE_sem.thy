theory SdL_SDE_sem
  imports SdL_SDE "Ito_Integral.Ito_Local_Lipschitz_SDE" "Ito_Integral.Ito_Param_Flow_Regular"
begin

section \<open> Semantics of scalar SDE programs \<close>

text \<open> From a fixed initial state @{term k}, @{term "SDE_sc x b \<sigma> H"} solves the scalar SDE on
  the slice @{term "{v. H (put\<^bsub>x\<^esub> k v)}"}, started at @{term "get\<^bsub>x\<^esub> k"}, and stops at the
  exit time from the slice (or at explosion). There are two versions. The reference program
  @{text SDE_ref} takes, for each slice, one flow of the locally Lipschitz solver of
  @{theory Ito_Integral.Ito_Local_Lipschitz_SDE}. The program @{term "SDE_sc x b \<sigma> H"} takes,
  when the data are measurable in the state (@{text sde_meas}), the pathwise regular version
  of one parametric flow for all slices (@{theory Ito_Integral.Ito_Param_Flow_Regular}), and
  stops at once on the null set where that version is not regular; it is then jointly
  measurable in time, state and outcome (@{text SDE_measurable}).
  Otherwise it is the reference program. For each initial state the two agree almost surely
  (@{text SDE_ae_ref}). This is the scalar program; after the switch to the
  Euclidean program (@{text SdL_SDE_Scalar}) it is kept as the reference semantics of the scalar case
  and the name @{text SDE} denotes the Euclidean program of @{text SdL_SDE_Sem_MD}. \<close>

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

subsection \<open> The reference program \<close>

text \<open> The trajectory reaches the exit time @{term \<zeta>} only when the path has a left limit
  there (which is then its frozen value, on the frontier of the slice). At an explosion,
  or if the path oscillates, the exit state is undefined. Otherwise the frozen value would
  be an arbitrary point of the closure, and the differential rule would fail. \<close>

definition sde_reach :: "(real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
"sde_reach Y \<zeta> t \<omega> \<longleftrightarrow> 0 \<le> t \<and> (ennreal t < \<zeta> \<omega> \<or>
   (ennreal t = \<zeta> \<omega> \<and> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y t \<omega>) (at_left t)))"

end

context sdl_filtered
begin

definition sde_reach_md :: "(real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> bool" where
  "sde_reach_md Y T t w \<longleftrightarrow> 0 \<le> t \<and> (ennreal t < T w \<or>
    (ennreal t = T w \<and> ((\<lambda>s. Y s w) \<longlongrightarrow> Y t w) (at_left t)))"

end

context sdl_brownian
begin

lemma sde_reach_md_real: "sde_reach_md Y T t w \<longleftrightarrow> sde_reach Y T t w"
  by (simp only: sde_reach_md_def sde_reach_def)

text \<open> With admissible data, the trajectory is the solution before the exit time and, when
  reached, at the exit time; it is undefined afterwards, and the stop time is the exit time
  (@{term \<infinity>} if the solution neither leaves nor explodes). Otherwise the program stops
  immediately in @{term k}. \<close>

definition SDE_ref :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
"SDE_ref x b \<sigma> H = mk_SHP_time (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_exit x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"

lemma SDE_ref_rep: "dest_SHP_time (SDE_ref x b \<sigma> H) = (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_exit x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"
  unfolding SDE_ref_def by (rule mk_SHP_time_inverse) (auto simp: wb_SHP_def)

lemma SHP_process_SDE_ref:
  "SHP_process (SDE_ref x b \<sigma> H) k t \<omega> =
   (if sde_ok x b \<sigma> H k
    then (if sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega>
          then Some (put\<^bsub>x\<^esub> k (sde_path x b \<sigma> H k t \<omega>)) else None)
    else (if t = 0 then Some k else None))"
  by (simp add: SHP_process.rep_eq SDE_ref_rep)

lemma SHP_time_SDE_ref:
  "SHP_time (SDE_ref x b \<sigma> H) k \<omega> = (if sde_ok x b \<sigma> H k then enn2ereal (sde_exit x b \<sigma> H k \<omega>) else 0)"
  by (simp add: SHP_time.rep_eq SDE_ref_rep)

end

context sdl_filtered
begin

text \<open> Comparing real times with the exit time. \<close>

lemma ereal_le_enn2ereal: "0 \<le> t \<Longrightarrow> ereal t \<le> enn2ereal z \<longleftrightarrow> ennreal t \<le> z"
  by (simp add: less_eq_ennreal.rep_eq)

lemma ereal_less_enn2ereal: "0 \<le> t \<Longrightarrow> ereal t < enn2ereal z \<longleftrightarrow> ennreal t < z"
  by (simp add: less_ennreal.rep_eq)

end

subsection \<open> Data measurable in the state \<close>

text \<open> PLAN.md, steps 5b.3 and 6F.5. A parametric flow
  (@{thm [source] relative_brownian_motion.ito_lsde_param_flow_exists_natural}) with the start
  state as parameter needs the coefficients of the slices to be measurable in the state. These
  are the extra hypotheses: the update is jointly measurable, the coefficients and the domain
  are measurable, and the distance to the complement of a slice is jointly measurable (this
  makes the compact exhaustion of the slices measurable in the state). The program also reads
  the moving coordinate, so its getter is measurable too. \<close>

definition sde_meas :: "'s measure \<Rightarrow> (real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> bool" where
"sde_meas S x b \<sigma> H \<longleftrightarrow> (\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<and>
   b \<in> borel_measurable S \<and> \<sigma> \<in> borel_measurable S \<and> {k \<in> space S. H k} \<in> sets S \<and>
   (\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel) \<and>
   get\<^bsub>x\<^esub> \<in> borel_measurable S"

lemma (in sdl_brownian) sde_param_coeffs:
  assumes co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H" and m: "sde_meas S x b \<sigma> H"
  shows "ito_lsde_param_coeffs S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v))"
proof -
  have putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" and bm: "b \<in> borel_measurable S"
    and sm: "\<sigma> \<in> borel_measurable S" and Hm: "{k \<in> space S. H k} \<in> sets S"
    and dm: "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using m unfolding sde_meas_def by blast+
  have graph: "{(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}} \<in> sets (S \<Otimes>\<^sub>M borel)"
  proof -
    have "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) -` {k \<in> space S. H k} \<inter> space (S \<Otimes>\<^sub>M borel) \<in> sets (S \<Otimes>\<^sub>M borel)"
      by (rule measurable_sets[OF putm Hm])
    moreover have "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) -` {k \<in> space S. H k} \<inter> space (S \<Otimes>\<^sub>M borel) =
        {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}}"
      using measurable_space[OF putm] by (auto simp: space_pair_measure)
    ultimately show ?thesis by simp
  qed
  have bm': "(\<lambda>(k, v). b (put\<^bsub>x\<^esub> k v)) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using measurable_compose[OF putm bm] by (simp add: case_prod_beta')
  have sm': "(\<lambda>(k, v). \<sigma> (put\<^bsub>x\<^esub> k v)) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using measurable_compose[OF putm sm] by (simp add: case_prod_beta')
  show ?thesis
    unfolding ito_lsde_param_coeffs_def
  proof (intro conjI ballI)
    fix k assume "k \<in> space S"
    show "open {v. H (put\<^bsub>x\<^esub> k v)}" using op unfolding sde_open_def by blast
    show "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"
      by (rule sde_coeffs_ito_lsde[OF co])
  next
    show "{(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}} \<in> sets (S \<Otimes>\<^sub>M borel)" by (rule graph)
    show "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)" by (rule dm)
    show "(\<lambda>(k, v). b (put\<^bsub>x\<^esub> k v)) \<in> borel_measurable
        (restrict_space (S \<Otimes>\<^sub>M borel) {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}})"
      by (rule measurable_restrict_space1[OF bm'])
    show "(\<lambda>(k, v). \<sigma> (put\<^bsub>x\<^esub> k v)) \<in> borel_measurable
        (restrict_space (S \<Otimes>\<^sub>M borel) {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}})"
      by (rule measurable_restrict_space1[OF sm'])
  qed
qed


text \<open> Hence the slices of an admissible SDE have a parametric flow driven by the natural
  filtration of @{term W}, jointly measurable in the start state. Each member is only
  indistinguishable from a flow, so it cannot replace @{text sde_slice_flow} in the pointwise
  semantics without a regularisation, which follows. \<close>

lemma (in sdl_brownian) sde_param_flow_exists:
  assumes "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_meas S x b \<sigma> H"
  obtains \<Phi> \<zeta> where "ito_lsde_param_flow S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v))
      (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v)) \<Phi> \<zeta>"
    and "\<And>k v t. k \<in> space S \<Longrightarrow> H (put\<^bsub>x\<^esub> k v) \<Longrightarrow>
      (\<lambda>w. \<Phi> k v t w) \<in> borel_measurable (ito_augment M (real_natural_filtration M (process W)) (max 0 t))"
    and "\<And>k v. k \<in> space S \<Longrightarrow> H (put\<^bsub>x\<^esub> k v) \<Longrightarrow>
      ito_stopping_time M (ito_augment M (real_natural_filtration M (process W))) (\<zeta> k v)"
  using ito_lsde_param_flow_exists_natural[OF sde_param_coeffs[OF assms]] by auto

context sdl_brownian
begin

subsection \<open> The chosen parametric flow \<close>

text \<open> The slices of the domain, and the coefficients on them, as functions of the state. A
  state @{term k} is on the slice of the parameter @{term "put\<^bsub>x\<^esub> k 0"}, which is the same
  for every state of the slice. \<close>

definition sde_pflow :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow>
    ('s \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real) \<times> ('s \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ennreal)" where
"sde_pflow x b \<sigma> H = (SOME p.
   ito_lsde_param_flow S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v)) (fst p) (snd p) \<and>
   (\<forall>t\<ge>0. (\<lambda>((k, v), s, w). fst p k v s w) \<in>
      borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M)) \<and>
   (\<lambda>((k, v), w). snd p k v w) \<in> borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M))"

lemma sde_pflow:
  assumes co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H" and m: "sde_meas S x b \<sigma> H"
  shows "ito_lsde_param_flow S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (fst (sde_pflow x b \<sigma> H)) (snd (sde_pflow x b \<sigma> H))"
    and "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((k, v), s, w). fst (sde_pflow x b \<sigma> H) k v s w) \<in>
      borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M)"
    and "(\<lambda>((k, v), w). snd (sde_pflow x b \<sigma> H) k v w) \<in> borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M)"
proof -
  obtain \<Phi> \<zeta> where "ito_lsde_param_flow S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v)) \<Phi> \<zeta>"
    "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((k, v), s, w). \<Phi> k v s w) \<in>
      borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M)"
    "(\<lambda>((k, v), w). \<zeta> k v w) \<in> borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M)"
    by (rule ito_lsde_param_flow_total[OF sde_param_coeffs[OF co op m]]) blast
  then have ex: "\<exists>p. ito_lsde_param_flow S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v)) (fst p) (snd p) \<and>
   (\<forall>t\<ge>0. (\<lambda>((k, v), s, w). fst p k v s w) \<in>
      borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M)) \<and>
   (\<lambda>((k, v), w). snd p k v w) \<in> borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M)"
    by (intro exI[of _ "(\<Phi>, \<zeta>)"]) simp
  note s = someI_ex[OF ex, folded sde_pflow_def]
  show "ito_lsde_param_flow S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (fst (sde_pflow x b \<sigma> H)) (snd (sde_pflow x b \<sigma> H))"
    "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>((k, v), s, w). fst (sde_pflow x b \<sigma> H) k v s w) \<in>
      borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M M)"
    "(\<lambda>((k, v), w). snd (sde_pflow x b \<sigma> H) k v w) \<in> borel_measurable ((S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M)"
    using s by blast+
qed

text \<open> The regularised run is used when the data are measurable and the slice's parameter is a
  state of the space; otherwise the run of @{const sde_slice_flow}. \<close>

definition sde_regb :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" where
"sde_regb x b \<sigma> H k \<longleftrightarrow> sde_meas S x b \<sigma> H \<and> put\<^bsub>x\<^esub> k 0 \<in> space S"

definition sde_good :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"sde_good x b \<sigma> H k \<omega> \<longleftrightarrow> pflow_good (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (fst (sde_pflow x b \<sigma> H)) (snd (sde_pflow x b \<sigma> H))
   (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega>"

text \<open> The path and the exit time actually used. On the good set the path is the regularised
  one before the exit time and its value from the left at and after it; off the good set the
  run stops at once. \<close>

definition sde_Y :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real" where
"sde_Y x b \<sigma> H k t \<omega> =
   (if sde_regb x b \<sigma> H k then
      (if sde_good x b \<sigma> H k \<omega> then
         (if ennreal t < snd (sde_pflow x b \<sigma> H) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega>
          then pflow_reg (fst (sde_pflow x b \<sigma> H)) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) t \<omega>
          else pflow_left (fst (sde_pflow x b \<sigma> H)) (snd (sde_pflow x b \<sigma> H)) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega>)
       else get\<^bsub>x\<^esub> k)
    else sde_path x b \<sigma> H k t \<omega>)"

definition sde_T :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> ennreal" where
"sde_T x b \<sigma> H k \<omega> =
   (if sde_regb x b \<sigma> H k then
      (if sde_good x b \<sigma> H k \<omega> then snd (sde_pflow x b \<sigma> H) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega> else 0)
    else sde_exit x b \<sigma> H k \<omega>)"

lemma sde_regb_put: "vwb_lens x \<Longrightarrow> sde_regb x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<longleftrightarrow> sde_regb x b \<sigma> H k"
  by (simp add: sde_regb_def)

lemma sde_good_put: "vwb_lens x \<Longrightarrow> sde_good x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> =
    pflow_good (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (fst (sde_pflow x b \<sigma> H)) (snd (sde_pflow x b \<sigma> H)) (put\<^bsub>x\<^esub> k 0) v \<omega>"
  by (simp add: sde_good_def)

subsection \<open> Pathwise properties \<close>

text \<open> The properties of a run used by the pathwise rules, for every outcome. \<close>

definition sde_run :: "real set \<Rightarrow> real \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> ennreal) \<Rightarrow> bool" where
"sde_run G x0 Y T \<longleftrightarrow> (\<forall>\<omega>. Y 0 \<omega> = x0 \<and> sde_reach Y T 0 \<omega> \<and>
   continuous_on {t. 0 \<le> t \<and> ennreal t < T \<omega>} (\<lambda>t. Y t \<omega>) \<and>
   (\<forall>t. 0 \<le> t \<longrightarrow> ennreal t < T \<omega> \<longrightarrow> Y t \<omega> \<in> G) \<and>
   (\<forall>t. sde_reach Y T t \<omega> \<longrightarrow> Y t \<omega> \<in> closure G))"

lemma sde_run_ok:
  assumes ok: "sde_ok x b \<sigma> H k"
  shows "sde_run {v. H (put\<^bsub>x\<^esub> k v)} (get\<^bsub>x\<^esub> k) (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k)"
  unfolding sde_run_def
proof (rule allI)
  fix \<omega>
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?Y = "sde_Y x b \<sigma> H k" and ?T = "sde_T x b \<sigma> H k"
  have vwb: "vwb_lens x" and Hk: "H k" and op: "open ?G" using ok by (simp_all add: sde_ok_def sde_open_def)
  have x0G: "get\<^bsub>x\<^esub> k \<in> ?G" using vwb Hk by simp
  have Gp: "{v. H (put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> k 0) v)} = ?G" using vwb by simp
  have "?Y 0 \<omega> = get\<^bsub>x\<^esub> k \<and> sde_reach ?Y ?T 0 \<omega> \<and> continuous_on {t. 0 \<le> t \<and> ennreal t < ?T \<omega>} (\<lambda>t. ?Y t \<omega>) \<and>
     (\<forall>t. 0 \<le> t \<longrightarrow> ennreal t < ?T \<omega> \<longrightarrow> ?Y t \<omega> \<in> ?G) \<and> (\<forall>t. sde_reach ?Y ?T t \<omega> \<longrightarrow> ?Y t \<omega> \<in> closure ?G)"
  proof (cases "sde_regb x b \<sigma> H k")
    case False
    have props: "sde_sol_props ?G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (get\<^bsub>x\<^esub> k)
        (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)" by (rule sde_ok_props[OF ok])
    have Y: "?Y = sde_path x b \<sigma> H k" and T: "?T = sde_exit x b \<sigma> H k"
      using False by (simp_all add: sde_Y_def[abs_def] sde_T_def[abs_def])
    have "\<forall>w. sde_path x b \<sigma> H k 0 w = get\<^bsub>x\<^esub> k" "\<forall>w. 0 < sde_exit x b \<sigma> H k w"
      "\<forall>w. continuous_on {t. 0 \<le> t \<and> ennreal t < sde_exit x b \<sigma> H k w} (\<lambda>t. sde_path x b \<sigma> H k t w)"
      "\<forall>w t. 0 \<le> t \<longrightarrow> ennreal t < sde_exit x b \<sigma> H k w \<longrightarrow> sde_path x b \<sigma> H k t w \<in> ?G"
      "\<forall>w t. 0 \<le> t \<longrightarrow> sde_path x b \<sigma> H k t w \<in> closure ?G"
      using props unfolding sde_sol_props_def by blast+
    moreover have "sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) t \<omega> \<Longrightarrow> 0 \<le> t" for t
      by (simp add: sde_reach_def)
    ultimately show ?thesis unfolding Y T by (simp add: sde_reach_def)
  next
    case True
    let ?\<Phi> = "fst (sde_pflow x b \<sigma> H)" and ?\<zeta> = "snd (sde_pflow x b \<sigma> H)" and ?p = "put\<^bsub>x\<^esub> k 0"
      and ?Gf = "\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}"
    show ?thesis
    proof (cases "sde_good x b \<sigma> H k \<omega>")
      case False
      have Y: "\<And>t. ?Y t \<omega> = get\<^bsub>x\<^esub> k" and T: "?T \<omega> = 0"
        using True False by (simp_all add: sde_Y_def sde_T_def)
      have r: "sde_reach ?Y ?T t \<omega> \<longleftrightarrow> t = 0" for t
        by (auto simp: sde_reach_def Y T)
      have "get\<^bsub>x\<^esub> k \<in> closure ?G" by (rule closure_subset[THEN subsetD, OF x0G])
      then show ?thesis by (auto simp: Y T r simp del: mem_Collect_eq)
    next
      case good: True
      have g: "pflow_good ?Gf ?\<Phi> ?\<zeta> ?p (get\<^bsub>x\<^esub> k) \<omega>" using good by (simp add: sde_good_def)
      have opp: "open (?Gf ?p)" using op Gp by simp
      have T: "?T \<omega> = ?\<zeta> ?p (get\<^bsub>x\<^esub> k) \<omega>" using True good by (simp add: sde_T_def)
      have Yl: "?Y t \<omega> = pflow_reg ?\<Phi> ?p (get\<^bsub>x\<^esub> k) t \<omega>" if "ennreal t < ?\<zeta> ?p (get\<^bsub>x\<^esub> k) \<omega>" for t
        using True good that by (simp add: sde_Y_def)
      have pos: "0 < ?\<zeta> ?p (get\<^bsub>x\<^esub> k) \<omega>" using g unfolding pflow_good_def by blast
      have Y0: "?Y 0 \<omega> = get\<^bsub>x\<^esub> k" using Yl[of 0] pos pflow_good_zero[OF g] by simp
      have cont: "continuous_on {t. 0 \<le> t \<and> ennreal t < ?T \<omega>} (\<lambda>t. ?Y t \<omega>)"
        unfolding T by (rule continuous_on_cong[THEN iffD1, OF refl _ pflow_good_continuous[OF g]]) (simp add: Yl)
      have inG: "?Y t \<omega> \<in> ?G" if "0 \<le> t" "ennreal t < ?T \<omega>" for t
        using pflow_good_in_domain[OF opp g, of t] that Gp Yl by (simp add: T)
      have cl: "?Y t \<omega> \<in> closure ?G" if r: "sde_reach ?Y ?T t \<omega>" for t
      proof -
        from r have t0: "0 \<le> t" and r': "ennreal t < ?T \<omega> \<or> (ennreal t = ?T \<omega> \<and> ((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> ?Y t \<omega>) (at_left t))"
          unfolding sde_reach_def by blast+
        show ?thesis
        proof (cases "ennreal t < ?T \<omega>")
          case True show ?thesis by (rule closure_subset[THEN subsetD, OF inG[OF t0 True]])
        next
          case False
          with r' have et: "ennreal t = ?T \<omega>" and lim: "((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> ?Y t \<omega>) (at_left t)" by blast+
          have tp: "0 < t" using et pos T t0 by (cases "t = 0") auto
          have ev: "eventually (\<lambda>s. ?Y s \<omega> \<in> closure ?G) (at_left t)"
          proof -
            have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
              using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
            then show ?thesis
            proof (rule eventually_mono)
              fix s assume "0 < s \<and> s < t"
              then have "ennreal s < ?T \<omega>" using et[symmetric] by (simp add: ennreal_lessI)
              then show "?Y s \<omega> \<in> closure ?G"
                using \<open>0 < s \<and> s < t\<close> by (intro closure_subset[THEN subsetD] inG) auto
            qed
          qed
          show ?thesis by (rule Lim_in_closed_set[OF closed_closure ev _ lim]) simp
        qed
      qed
      have r0: "sde_reach ?Y ?T 0 \<omega>" using pos T by (simp add: sde_reach_def)
      show ?thesis using Y0 r0 cont inG cl by blast
    qed
  qed
  then show "?Y 0 \<omega> = get\<^bsub>x\<^esub> k \<and> sde_reach ?Y ?T 0 \<omega> \<and> continuous_on {t. 0 \<le> t \<and> ennreal t < ?T \<omega>} (\<lambda>t. ?Y t \<omega>) \<and>
     (\<forall>t. 0 \<le> t \<longrightarrow> ennreal t < ?T \<omega> \<longrightarrow> ?Y t \<omega> \<in> ?G) \<and> (\<forall>t. sde_reach ?Y ?T t \<omega> \<longrightarrow> ?Y t \<omega> \<in> closure ?G)" .
qed


subsection \<open> The run is almost surely a flow \<close>

text \<open> For an admissible state, the runs from all states of its slice follow, for almost every
  outcome, one flow of the sliced equation. \<close>

lemma sde_run_flow:
  assumes vwb: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H"
  obtains \<Phi>' \<zeta>' where "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) \<Phi>' \<zeta>'"
    and "AE \<omega> in M. \<forall>v. H (put\<^bsub>x\<^esub> k v) \<longrightarrow> 0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> \<and>
      sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> = \<zeta>' v \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta>' v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> k v) t \<omega> = \<Phi>' v t \<omega>)"
proof -
  show thesis
  proof (cases "sde_regb x b \<sigma> H k")
    case False
    let ?\<Phi> = "fst (sde_slice_flow x b \<sigma> H k)" and ?\<zeta> = "snd (sde_slice_flow x b \<sigma> H k)"
    have flow: "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) ?\<Phi> ?\<zeta>"
      by (rule sde_slice_flow_ok[OF vwb co op])
    have pos: "0 < ?\<zeta> v \<omega>" if "H (put\<^bsub>x\<^esub> k v)" for v \<omega>
    proof -
      have "ito_lsde_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (\<lambda>_. v) (?\<Phi> v) (?\<zeta> v)"
        using flow that unfolding ito_lsde_flow_def by blast
      then show ?thesis unfolding ito_lsde_props_def by blast
    qed
    show thesis
    proof (rule that[OF flow], rule AE_I2, intro allI impI conjI)
      fix \<omega> v assume Hv: "H (put\<^bsub>x\<^esub> k v)"
      have nr: "\<not> sde_regb x b \<sigma> H (put\<^bsub>x\<^esub> k v)" using False sde_regb_put[OF vwb] by simp
      have T: "sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> = ?\<zeta> v \<omega>"
        using nr by (simp add: sde_T_def sde_exit_put[OF vwb])
      show "0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega>" using pos[OF Hv] T by simp
      show "sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> = ?\<zeta> v \<omega>" by (rule T)
      fix t :: real
      show "sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> k v) t \<omega> = ?\<Phi> v t \<omega>"
        using nr by (simp add: sde_Y_def sde_path_put[OF vwb])
    qed
  next
    case True
    then have m: "sde_meas S x b \<sigma> H" and p: "put\<^bsub>x\<^esub> k 0 \<in> space S"
      by (simp_all add: sde_regb_def)
    let ?\<Phi> = "fst (sde_pflow x b \<sigma> H)" and ?\<zeta> = "snd (sde_pflow x b \<sigma> H)" and ?p = "put\<^bsub>x\<^esub> k 0"
    obtain \<Phi>' \<zeta>' where flow: "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> ?p v)} (\<lambda>v. b (put\<^bsub>x\<^esub> ?p v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> ?p v)) \<Phi>' \<zeta>'"
      and ae: "AE w in M. \<forall>v\<in>{v. H (put\<^bsub>x\<^esub> ?p v)}. pflow_good (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) ?\<Phi> ?\<zeta> ?p v w \<and>
        ?\<zeta> ?p v w = \<zeta>' v w \<and> (\<forall>t\<ge>0. ennreal t < \<zeta>' v w \<longrightarrow> pflow_reg ?\<Phi> ?p v t w = \<Phi>' v t w)"
      by (rule ito_lsde_param_flow_good_AE[OF sde_param_coeffs[OF co op m] sde_pflow(1)[OF co op m] p])
    have pp: "put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> k 0) v = put\<^bsub>x\<^esub> k v" for v using vwb by simp
    show thesis
    proof (rule that)
      show "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) \<Phi>' \<zeta>'"
        using flow by (simp add: pp)
      show "AE \<omega> in M. \<forall>v. H (put\<^bsub>x\<^esub> k v) \<longrightarrow> 0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> \<and>
          sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> = \<zeta>' v \<omega> \<and>
          (\<forall>t\<ge>0. ennreal t < \<zeta>' v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> k v) t \<omega> = \<Phi>' v t \<omega>)"
        using ae
      proof eventually_elim
        case (elim w)
        show ?case
        proof (intro allI impI conjI)
          fix v assume Hv: "H (put\<^bsub>x\<^esub> k v)"
          have rv: "sde_regb x b \<sigma> H (put\<^bsub>x\<^esub> k v)" using True sde_regb_put[OF vwb] by simp
          have g: "pflow_good (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) ?\<Phi> ?\<zeta> ?p v w" and z: "?\<zeta> ?p v w = \<zeta>' v w"
            and Y: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta>' v w \<Longrightarrow> pflow_reg ?\<Phi> ?p v t w = \<Phi>' v t w"
            using elim Hv by (simp_all add: pp)
          have gv: "sde_good x b \<sigma> H (put\<^bsub>x\<^esub> k v) w" using g by (simp add: sde_good_put[OF vwb])
          have T: "sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) w = \<zeta>' v w"
            using rv gv z vwb by (simp add: sde_T_def)
          show "0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) w" using g z T unfolding pflow_good_def by simp
          show "sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) w = \<zeta>' v w" by (rule T)
          fix t :: real assume t: "0 \<le> t" "ennreal t < \<zeta>' v w"
          show "sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> k v) t w = \<Phi>' v t w"
            using rv gv z vwb t Y[OF t] by (simp add: sde_Y_def)
        qed
      qed
    qed
  qed
qed


subsection \<open> The program \<close>

text \<open> With admissible data, the trajectory is the run before its stop time and, when reached,
  at the stop time; it is undefined afterwards. Otherwise the program stops immediately in
  @{term k}. \<close>

definition SDE_sc :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp_time" where
"SDE_sc x b \<sigma> H = mk_SHP_time (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_Y x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_T x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"

lemma SDE_rep: "dest_SHP_time (SDE_sc x b \<sigma> H) = (\<lambda>k \<omega>.
   if sde_ok x b \<sigma> H k
   then ((\<lambda>t. if sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega>
              then Some (put\<^bsub>x\<^esub> k (sde_Y x b \<sigma> H k t \<omega>)) else None),
         enn2ereal (sde_T x b \<sigma> H k \<omega>))
   else ((\<lambda>t. if t = 0 then Some k else None), 0))"
  unfolding SDE_sc_def by (rule mk_SHP_time_inverse) (auto simp: wb_SHP_def)

lemma SHP_process_SDE:
  "SHP_process (SDE_sc x b \<sigma> H) k t \<omega> =
   (if sde_ok x b \<sigma> H k
    then (if sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega>
          then Some (put\<^bsub>x\<^esub> k (sde_Y x b \<sigma> H k t \<omega>)) else None)
    else (if t = 0 then Some k else None))"
  by (simp add: SHP_process.rep_eq SDE_rep)

lemma SHP_time_SDE:
  "SHP_time (SDE_sc x b \<sigma> H) k \<omega> = (if sde_ok x b \<sigma> H k then enn2ereal (sde_T x b \<sigma> H k \<omega>) else 0)"
  by (simp add: SHP_time.rep_eq SDE_rep)

lemma sde_run_ok_D:
  assumes "sde_ok x b \<sigma> H k"
  shows sde_Y_zero: "sde_Y x b \<sigma> H k 0 \<omega> = get\<^bsub>x\<^esub> k"
    and sde_reach_zero: "sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) 0 \<omega>"
    and sde_Y_cont: "continuous_on {t. 0 \<le> t \<and> ennreal t < sde_T x b \<sigma> H k \<omega>} (\<lambda>t. sde_Y x b \<sigma> H k t \<omega>)"
    and sde_Y_dom: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < sde_T x b \<sigma> H k \<omega> \<Longrightarrow> sde_Y x b \<sigma> H k t \<omega> \<in> {v. H (put\<^bsub>x\<^esub> k v)}"
    and sde_Y_closure: "\<And>t. sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega> \<Longrightarrow>
      sde_Y x b \<sigma> H k t \<omega> \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
  using sde_run_ok[OF assms] unfolding sde_run_def by blast+

lemma SDE_process_closure:
  assumes "sde_ok x b \<sigma> H k" "SHP_process (SDE_sc x b \<sigma> H) k t \<omega> = Some v"
  shows "\<exists>u\<in>closure {v. H (put\<^bsub>x\<^esub> k v)}. v = put\<^bsub>x\<^esub> k u"
  using assms sde_Y_closure[OF assms(1)] by (auto simp: SHP_process_SDE split: if_splits)

lemma SDE_starts: "vwb_lens x \<Longrightarrow> SHP_starts_time (SDE_sc x b \<sigma> H)"
proof -
  assume x: "vwb_lens x"
  have "SHP_process (SDE_sc x b \<sigma> H) k 0 \<omega> = Some k" for k \<omega>
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    then show ?thesis using x sde_Y_zero[OF True] sde_reach_zero[OF True] by (simp add: SHP_process_SDE)
  qed (simp add: SHP_process_SDE)
  then show ?thesis unfolding SHP_starts_time_def by blast
qed

lemma SDE_mon:
  assumes x: "vwb_lens x"
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
    and H: "H k" and l: "0 \<le> l"
  shows "(\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> \<le> l"
  unfolding fdia_eq_Sup_val
proof (rule Sup_least, safe)
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> SHP_time (SDE_sc x b \<sigma> H) k \<omega>"
  show "fdia_val (SDE_sc x b \<sigma> H) f k t \<omega> \<le> l"
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    show ?thesis
    proof (cases "sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega>")
      case r: True
      then show ?thesis using True f sde_Y_closure[OF True r] by (simp add: fdia_val_def SHP_process_SDE)
    qed (use True l in \<open>simp add: fdia_val_def SHP_process_SDE\<close>)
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

lemma SDE_not_ok_fdia: "\<not> sde_ok x b \<sigma> H k \<Longrightarrow> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> = app_sdl f k \<omega>"
proof -
  assume n: "\<not> sde_ok x b \<sigma> H k"
  have "{fdia_val (SDE_sc x b \<sigma> H) f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time (SDE_sc x b \<sigma> H) k \<omega>}
      = {app_sdl f k \<omega>}"
    using n by (auto simp: fdia_val_def SHP_process_SDE SHP_time_SDE zero_ereal_def)
  then show ?thesis unfolding fdia_eq_Sup_val by simp
qed

lemma SDE_rcont:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_time_rcont (SDE_sc x b \<sigma> H) f"
  unfolding shp_time_rcont_def
proof (intro allI impI)
  fix k \<omega> and t :: real
  assume t: "0 \<le> t" "ereal t < SHP_time (SDE_sc x b \<sigma> H) k \<omega>"
  then have ok: "sde_ok x b \<sigma> H k"
    by (auto simp: SHP_time_SDE split: if_splits)
  let ?\<zeta> = "sde_T x b \<sigma> H k \<omega>" and ?Y = "\<lambda>s. sde_Y x b \<sigma> H k s \<omega>"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}" and ?g = "\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>"
  have tz: "ennreal t < ?\<zeta>"
    using t ok by (simp add: SHP_time_SDE ereal_less_enn2ereal)
  define D where "D = {s. 0 \<le> s \<and> ennreal s < ?\<zeta>}"
  have Ycont: "continuous_on D ?Y" unfolding D_def by (rule sde_Y_cont[OF ok])
  have YG: "\<And>s. s \<in> D \<Longrightarrow> ?Y s \<in> ?G" unfolding D_def using sde_Y_dom[OF ok] by blast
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
  have E: "eventually (\<lambda>s. ?g (?Y s) = fdia_val (SDE_sc x b \<sigma> H) f k s \<omega>) (at_right t)"
    using ev by (rule eventually_mono) (use ok in \<open>auto simp: D_def fdia_val_def SHP_process_SDE sde_reach_def\<close>)
  have V: "fdia_val (SDE_sc x b \<sigma> H) f k t \<omega> = ?g (?Y t)"
    using tD ok by (auto simp: D_def fdia_val_def SHP_process_SDE sde_reach_def)
  show "continuous (at_right t) (\<lambda>s. fdia_val (SDE_sc x b \<sigma> H) f k s \<omega>)"
    unfolding continuous_within V using c E unfolding continuous_within by (rule Lim_transform_eventually)
qed

end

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

end

context sdl_filtered
begin

lemma progressive_path_measurable:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space"
  assumes pr: "progressive_process M (ito_augment M F) 0 Y"
  shows "(\<lambda>(t, \<omega>). Y (max 0 t) \<omega>) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M M)"
proof -
  let ?G = "ito_augment M F"
  have sub: "subalgebra M (?G t)" if "0 \<le> t" for t
    using filtered_measure.subalgebras[OF progressive_process.axioms(1)[OF pr] that] .
  show ?thesis
  proof (rule measurable_piecewise_restrict2[where A="\<lambda>n. {..real n} \<times> space M"])
    show "{..real n} \<times> space M \<in> sets (borel \<Otimes>\<^sub>M M)" for n
      by (intro pair_measureI) auto
    show "space (borel \<Otimes>\<^sub>M M) = (\<Union>n. {..real n} \<times> space M)"
      by (auto simp: space_pair_measure intro: real_arch_simple)
    fix n :: nat
    have Yn: "(\<lambda>(i, w). Y i w) \<in> borel_measurable (restrict_space borel {0..real n} \<Otimes>\<^sub>M ?G (real n))"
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
        (\<lambda>(t, \<omega>). Y (max 0 t) \<omega>) p = h p"
      using measurable_comp[OF inner Yn]
      by (intro bexI[of _ "(\<lambda>(i, w). Y i w) \<circ> (\<lambda>p. (min (real n) (max 0 (fst p)), snd p))"])
         (auto simp: min_def max_def)
  qed
qed

end

context sdl_brownian
begin


lemma sde_path_measurable:
  assumes "sde_ok x b \<sigma> H k"
  shows "(\<lambda>(t, \<omega>). sde_path x b \<sigma> H k (max 0 t) \<omega>) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M M)"
  by (rule progressive_path_measurable) (use sde_ok_props[OF assms] in \<open>simp add: sde_sol_props_def\<close>)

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
    from left_limit_rat_iff[OF zp c this]
    show ?thesis using True z unfolding C_def by (simp add: dist_real_def)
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

text \<open> For a fixed initial state the trajectory of the reference program is jointly
  measurable in time and outcome. The update @{term "put\<^bsub>x\<^esub> k"} must be measurable
  into the state space. \<close>

lemma SDE_ref_process_measurable:
  assumes x: "vwb_lens x" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "(\<lambda>(t, \<omega>). SHP_process (SDE_ref x b \<sigma> H) k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof (cases "sde_ok x b \<sigma> H k")
  case True
  let ?R = "{p. sde_reach (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k) (fst p) (snd p)}"
  have eq: "(\<lambda>(t, \<omega>). SHP_process (SDE_ref x b \<sigma> H) k t \<omega>) =
     (\<lambda>p. if p \<in> ?R
          then Some (put\<^bsub>x\<^esub> k ((\<lambda>(t, \<omega>). sde_path x b \<sigma> H k (max 0 t) \<omega>) p)) else None)"
    using True
    by (auto simp: SHP_process_SDE_ref fun_eq_iff sde_reach_def)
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
  have eq: "(\<lambda>(t, \<omega>). SHP_process (SDE_ref x b \<sigma> H) k t \<omega>) = (\<lambda>p. if fst p = 0 then Some k else None)"
    using False by (auto simp: SHP_process_SDE_ref fun_eq_iff)
  show ?thesis
    unfolding eq using k by (intro measurable_If) (auto simp: space_option_measure)
qed

subsection \<open> Joint measurability \<close>

lemma sde_reach_reg:
  assumes r: "sde_regb x b \<sigma> H k"
  shows "sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega> \<longleftrightarrow>
    (if sde_good x b \<sigma> H k \<omega>
     then 0 \<le> t \<and> (ennreal t < snd (sde_pflow x b \<sigma> H) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega> \<or>
       (ennreal t = snd (sde_pflow x b \<sigma> H) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega> \<and>
        pflow_has_left (fst (sde_pflow x b \<sigma> H)) (snd (sde_pflow x b \<sigma> H)) (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega>))
     else t = 0)"
proof (cases "sde_good x b \<sigma> H k \<omega>")
  case False
  then have "(\<lambda>s. sde_Y x b \<sigma> H k s \<omega>) = (\<lambda>_. get\<^bsub>x\<^esub> k)" using r by (simp add: fun_eq_iff sde_Y_def)
  then show ?thesis using r False by (auto simp: sde_reach_def sde_T_def sde_Y_def)
next
  case g: True
  let ?\<Phi> = "fst (sde_pflow x b \<sigma> H)" and ?\<zeta> = "snd (sde_pflow x b \<sigma> H)" and ?p = "put\<^bsub>x\<^esub> k 0" and ?v = "get\<^bsub>x\<^esub> k"
  have T: "sde_T x b \<sigma> H k \<omega> = ?\<zeta> ?p ?v \<omega>" using r g by (simp add: sde_T_def)
  have zpos: "0 < ?\<zeta> ?p ?v \<omega>" using g unfolding sde_good_def pflow_good_def by blast
  have eq: "ennreal t = ?\<zeta> ?p ?v \<omega> \<and> ((\<lambda>s. sde_Y x b \<sigma> H k s \<omega>) \<longlongrightarrow> sde_Y x b \<sigma> H k t \<omega>) (at_left t) \<longleftrightarrow>
      ennreal t = ?\<zeta> ?p ?v \<omega> \<and> pflow_has_left ?\<Phi> ?\<zeta> ?p ?v \<omega>" if t0: "0 \<le> t"
  proof (cases "ennreal t = ?\<zeta> ?p ?v \<omega>")
    case et: True
    have tpos: "0 < t" using et zpos t0 by (cases "t = 0") auto
    have Yt: "sde_Y x b \<sigma> H k t \<omega> = pflow_left ?\<Phi> ?\<zeta> ?p ?v \<omega>" using r g et by (simp add: sde_Y_def)
    have fin: "?\<zeta> ?p ?v \<omega> < \<infinity>" using et[symmetric] by simp
    have zr: "enn2real (?\<zeta> ?p ?v \<omega>) = t" using et[symmetric] t0 by simp
    have ev: "eventually (\<lambda>s. pflow_reg ?\<Phi> ?p ?v s \<omega> = sde_Y x b \<sigma> H k s \<omega>) (at_left t)"
    proof -
      have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
        using tpos by (auto simp: eventually_at_left intro!: exI[of _ 0])
      then show ?thesis
      proof (rule eventually_mono)
        fix s assume "0 < s \<and> s < t"
        then have "ennreal s < ?\<zeta> ?p ?v \<omega>" using et[symmetric] by (simp add: ennreal_lessI)
        then show "pflow_reg ?\<Phi> ?p ?v s \<omega> = sde_Y x b \<sigma> H k s \<omega>" using r g by (simp add: sde_Y_def)
      qed
    qed
    have "((\<lambda>s. sde_Y x b \<sigma> H k s \<omega>) \<longlongrightarrow> sde_Y x b \<sigma> H k t \<omega>) (at_left t) \<longleftrightarrow>
        ((\<lambda>s. pflow_reg ?\<Phi> ?p ?v s \<omega>) \<longlongrightarrow> pflow_left ?\<Phi> ?\<zeta> ?p ?v \<omega>) (at_left t)"
      unfolding Yt by (rule tendsto_cong[OF ev, symmetric])
    then show ?thesis using et fin zr by (simp add: pflow_has_left_def)
  qed simp
  show ?thesis using g T eq by (auto simp: sde_reach_def)
qed


theorem SDE_measurable:
  assumes mg: "sde_meas S x b \<sigma> H"
  shows "shp_time_measurable (SDE_sc x b \<sigma> H)"
proof (cases "vwb_lens x \<and> sde_coeffs x b \<sigma> H \<and> sde_open x H")
  case False
  then have n: "\<And>k. \<not> sde_ok x b \<sigma> H k" by (auto simp: sde_ok_def)
  have z0: "Measurable.pred (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)) (\<lambda>y. fst y = (0::real))"
    by measurable
  have "(\<lambda>y. if fst y = (0::real) then Some (fst (snd y)) else None) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    by (intro measurable_If measurable_compose[OF _ measurable_Some_option_measure] measurable_None_option_measure) (auto intro!: predE[OF z0])
  then show ?thesis unfolding shp_time_measurable_def
    by (simp add: SHP_time_SDE SHP_process_SDE n case_prod_unfold)
next
  case True
  then have vwb: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H" by blast+
  have m: "sde_meas S x b \<sigma> H" by (rule mg)
  have gm[measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S" using mg by (simp add: sde_meas_def)
  have putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" and Hs: "{k \<in> space S. H k} \<in> sets S"
    using m by (simp_all add: sde_meas_def)
  have Hm[measurable]: "Measurable.pred S H"
    by (rule measurable_cong[THEN iffD1, OF _ pred_sets1[OF Hs measurable_ident_sets[OF refl]]]) auto
  define \<Phi> where "\<Phi> = fst (sde_pflow x b \<sigma> H)"
  define \<zeta> where "\<zeta> = snd (sde_pflow x b \<sigma> H)"
  define G where "G = (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)})"
  note \<Phi>m = sde_pflow(2)[OF co op m, folded \<Phi>_def]
  note \<zeta>m = sde_pflow(3)[OF co op m, folded \<zeta>_def]
  have Um: "\<And>n. {(p, y). p \<in> space S \<and> y \<in> ito_lsde_exhaust (G p) n} \<in> sets (S \<Otimes>\<^sub>M borel)"
    unfolding G_def by (rule ito_lsde_param_exhaust_measurable[OF sde_param_coeffs[OF co op m]])
  have p0[measurable]: "(\<lambda>k. put\<^bsub>x\<^esub> k 0) \<in> S \<rightarrow>\<^sub>M S"
    using measurable_compose[OF _ putm, of "\<lambda>k. (k, 0)" S] by simp
  have mp: "(\<lambda>z. ((put\<^bsub>x\<^esub> (fst z) 0, get\<^bsub>x\<^esub> (fst z)), snd z)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M"
    by measurable
  have mp2: "(\<lambda>y. ((put\<^bsub>x\<^esub> (fst (snd y)) 0, get\<^bsub>x\<^esub> (fst (snd y))), fst y, snd (snd y))) \<in>
      borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M M"
    by measurable
  have gd[measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>z. sde_good x b \<sigma> H (fst z) (snd z))"
    using measurable_compose[OF mp pflow_good_measurable[OF \<Phi>m \<zeta>m Um]]
    by (simp add: sde_good_def \<Phi>_def \<zeta>_def G_def)
  have gl[measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>z. pflow_good G \<Phi> \<zeta> (put\<^bsub>x\<^esub> (fst z) 0) (get\<^bsub>x\<^esub> (fst z)) (snd z) \<and>
      pflow_has_left \<Phi> \<zeta> (put\<^bsub>x\<^esub> (fst z) 0) (get\<^bsub>x\<^esub> (fst z)) (snd z))"
    using measurable_compose[OF mp pflow_good_left_measurable[OF \<Phi>m \<zeta>m Um]] by simp
  have zm[measurable]: "(\<lambda>z. \<zeta> (put\<^bsub>x\<^esub> (fst z) 0) (get\<^bsub>x\<^esub> (fst z)) (snd z)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using measurable_compose[OF mp \<zeta>m] by simp
  have lm[measurable]: "(\<lambda>z. pflow_left \<Phi> \<zeta> (put\<^bsub>x\<^esub> (fst z) 0) (get\<^bsub>x\<^esub> (fst z)) (snd z)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using measurable_compose[OF mp pflow_left_measurable[OF \<Phi>m \<zeta>m Um]] by simp
  have rm[measurable]: "(\<lambda>y. pflow_reg \<Phi> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (max 0 (fst y)) (snd (snd y)))
      \<in> borel_measurable (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M))"
    using measurable_compose[OF mp2 pflow_reg_measurable[OF \<Phi>m]] by simp
  have ok: "\<And>k. sde_ok x b \<sigma> H k \<longleftrightarrow> H k" using True by (simp add: sde_ok_def)
  have rb: "\<And>k. k \<in> space S \<Longrightarrow> sde_regb x b \<sigma> H k"
    using mg measurable_space[OF p0] by (simp add: sde_regb_def)
  show ?thesis unfolding shp_time_measurable_def
  proof
    have "(\<lambda>z. if H (fst z) then enn2ereal (if sde_good x b \<sigma> H (fst z) (snd z)
        then \<zeta> (put\<^bsub>x\<^esub> (fst z) 0) (get\<^bsub>x\<^esub> (fst z)) (snd z) else 0) else 0) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by measurable
    then show "(\<lambda>(k, \<omega>). SHP_time (SDE_sc x b \<sigma> H) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by (rule measurable_cong[THEN iffD1, rotated])
        (auto simp: SHP_time_SDE ok sde_T_def rb space_pair_measure \<zeta>_def)
  next
    define R where "R = (\<lambda>y. if sde_good x b \<sigma> H (fst (snd y)) (snd (snd y))
      then 0 \<le> fst y \<and> (ennreal (fst y) < \<zeta> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (snd (snd y)) \<or>
        (ennreal (fst y) = \<zeta> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (snd (snd y)) \<and>
         (pflow_good G \<Phi> \<zeta> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (snd (snd y)) \<and>
          pflow_has_left \<Phi> \<zeta> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (snd (snd y)))))
      else fst y = 0)"
    define V where "V = (\<lambda>y. if sde_good x b \<sigma> H (fst (snd y)) (snd (snd y))
      then (if ennreal (fst y) < \<zeta> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (snd (snd y))
            then pflow_reg \<Phi> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (max 0 (fst y)) (snd (snd y))
            else pflow_left \<Phi> \<zeta> (put\<^bsub>x\<^esub> (fst (snd y)) 0) (get\<^bsub>x\<^esub> (fst (snd y))) (snd (snd y)))
      else get\<^bsub>x\<^esub> (fst (snd y)))"
    have Rm[measurable]: "Measurable.pred (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)) R" unfolding R_def by measurable
    have Vm: "V \<in> borel_measurable (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M))" unfolding V_def by measurable
    have PV[measurable]: "(\<lambda>y. put\<^bsub>x\<^esub> (fst (snd y)) (V y)) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M S"
      using measurable_compose[OF measurable_Pair[OF measurable_compose[OF measurable_snd measurable_fst] Vm] putm]
      by simp
    have "(\<lambda>y. if H (fst (snd y)) then (if R y then Some (put\<^bsub>x\<^esub> (fst (snd y)) (V y)) else None)
        else (if fst y = 0 then Some (fst (snd y)) else None)) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
      by measurable
    moreover have "SHP_process (SDE_sc x b \<sigma> H) k t \<omega> = (if H k then (if R (t, k, \<omega>) then Some (put\<^bsub>x\<^esub> k (V (t, k, \<omega>))) else None)
        else (if t = 0 then Some k else None))" if k: "k \<in> space S" for k t \<omega>
    proof (cases "H k")
      case Hk: True
      have r: "sde_regb x b \<sigma> H k" by (rule rb[OF k])
      have Rr: "sde_reach (sde_Y x b \<sigma> H k) (sde_T x b \<sigma> H k) t \<omega> \<longleftrightarrow> R (t, k, \<omega>)"
        unfolding sde_reach_reg[OF r] R_def by (simp add: \<zeta>_def \<Phi>_def G_def sde_good_def)
      have YV: "sde_Y x b \<sigma> H k t \<omega> = V (t, k, \<omega>)" if "R (t, k, \<omega>)"
        using that r by (auto simp: R_def V_def sde_Y_def \<zeta>_def \<Phi>_def max_def split: if_splits)
      show ?thesis using Hk Rr YV by (simp add: SHP_process_SDE ok)
    qed (simp add: SHP_process_SDE ok)
    ultimately show "(\<lambda>(t, k, \<omega>). SHP_process (SDE_sc x b \<sigma> H) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
      by (subst measurable_cong[where g="\<lambda>y. if H (fst (snd y)) then (if R y then Some (put\<^bsub>x\<^esub> (fst (snd y)) (V y)) else None)
        else (if fst y = 0 then Some (fst (snd y)) else None)"]) (auto simp: space_pair_measure)
  qed
qed


text \<open> Off @{const sde_regb} the run is the reference run. \<close>

lemma sde_not_regb:
  assumes "\<not> sde_regb x b \<sigma> H k"
  shows "sde_Y x b \<sigma> H k = sde_path x b \<sigma> H k" and "sde_T x b \<sigma> H k = sde_exit x b \<sigma> H k"
  using assms by (simp_all add: fun_eq_iff sde_Y_def sde_T_def)

text \<open> For a fixed initial state the trajectory is jointly measurable in time and outcome,
  and the stop time is measurable. On @{const sde_regb} the trajectory is a section of
  @{thm [source] SDE_measurable}; otherwise it is the reference trajectory. The update
  @{term "put\<^bsub>x\<^esub> k"} must be measurable into the state space. \<close>

lemma SDE_process_measurable:
  assumes x: "vwb_lens x" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "(\<lambda>(t, \<omega>). SHP_process (SDE_sc x b \<sigma> H) k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof (cases "sde_regb x b \<sigma> H k")
  case True
  then have m: "sde_meas S x b \<sigma> H" by (simp add: sde_regb_def)
  have k: "k \<in> space S" using measurable_space[OF put, of "get\<^bsub>x\<^esub> k"] x by simp
  have j: "(\<lambda>(t, k, \<omega>). SHP_process (SDE_sc x b \<sigma> H) k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using SDE_measurable[OF m] by (simp add: shp_time_measurable_def)
  have i: "(\<lambda>p. (fst p, k, snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
    by (intro measurable_Pair measurable_const[OF k]) auto
  from measurable_compose[OF i j] show ?thesis by (simp add: case_prod_unfold)
next
  case False
  show ?thesis
    unfolding SHP_process_SDE sde_not_regb[OF False] SHP_process_SDE_ref[symmetric]
    by (rule SDE_ref_process_measurable[OF x put])
qed

lemma sde_T_measurable:
  assumes ok: "sde_ok x b \<sigma> H k"
  shows "sde_T x b \<sigma> H k \<in> borel_measurable M"
proof (cases "sde_regb x b \<sigma> H k")
  case True
  then have m: "sde_meas S x b \<sigma> H" and p: "put\<^bsub>x\<^esub> k 0 \<in> space S" by (simp_all add: sde_regb_def)
  have co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H" using ok by (simp_all add: sde_ok_def)
  define \<Phi> where "\<Phi> = fst (sde_pflow x b \<sigma> H)"
  define \<zeta> where "\<zeta> = snd (sde_pflow x b \<sigma> H)"
  define G where "G = (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)})"
  note \<Phi>m = sde_pflow(2)[OF co op m, folded \<Phi>_def]
  note \<zeta>m = sde_pflow(3)[OF co op m, folded \<zeta>_def]
  have Um: "\<And>n. {(p, y). p \<in> space S \<and> y \<in> ito_lsde_exhaust (G p) n} \<in> sets (S \<Otimes>\<^sub>M borel)"
    unfolding G_def by (rule ito_lsde_param_exhaust_measurable[OF sde_param_coeffs[OF co op m]])
  have mp: "(\<lambda>\<omega>. ((put\<^bsub>x\<^esub> k 0, get\<^bsub>x\<^esub> k), \<omega>)) \<in> M \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M M"
    by (intro measurable_Pair measurable_const p) auto
  have gd[measurable]: "Measurable.pred M (sde_good x b \<sigma> H k)"
    using measurable_compose[OF mp pflow_good_measurable[OF \<Phi>m \<zeta>m Um]]
    by (simp add: sde_good_def[abs_def] \<Phi>_def \<zeta>_def G_def)
  have zm[measurable]: "(\<lambda>\<omega>. \<zeta> (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega>) \<in> borel_measurable M"
    using measurable_compose[OF mp \<zeta>m] by simp
  have eq: "sde_T x b \<sigma> H k = (\<lambda>\<omega>. if sde_good x b \<sigma> H k \<omega> then \<zeta> (put\<^bsub>x\<^esub> k 0) (get\<^bsub>x\<^esub> k) \<omega> else 0)"
    using True by (simp add: fun_eq_iff sde_T_def \<zeta>_def)
  show ?thesis unfolding eq by measurable
next
  case False
  show ?thesis using sde_exit_measurable[OF ok] by (simp add: sde_not_regb[OF False])
qed

lemma SDE_time_measurable: "SHP_time (SDE_sc x b \<sigma> H) k \<in> borel_measurable M"
proof (cases "sde_ok x b \<sigma> H k")
  case True
  then show ?thesis
    using sde_T_measurable[OF True] by (simp add: SHP_time_SDE[abs_def])
qed (simp add: SHP_time_SDE[abs_def])


end

text \<open> Hence the diamond of an SDE from a fixed initial state is measurable, for formulas
  that are jointly measurable and continuous along the slices. \<close>

lemma (in sdl_brownian) SDE_fdia_borel_measurable:
  assumes x: "vwb_lens x" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
    and f: "sdl_measurable f"
    and fc: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "(\<lambda>\<omega>. SdL_fdia_time (SDE_sc x b \<sigma> H) f k \<omega>) \<in> borel_measurable M"
proof -
  have val: "(\<lambda>\<omega>. fdia_val (SDE_sc x b \<sigma> H) f k (T \<omega>) \<omega>) \<in> borel_measurable M"
    if T: "T \<in> borel_measurable M" for T
  proof -
    have pair: "(\<lambda>\<omega>. (T \<omega>, \<omega>)) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M"
      using T by (intro measurable_Pair) auto
    have h: "(\<lambda>\<omega>. SHP_process (SDE_sc x b \<sigma> H) k (T \<omega>) \<omega>) \<in> M \<rightarrow>\<^sub>M option_measure S"
      using measurable_compose[OF pair SDE_process_measurable[OF x put]] by simp
    have g: "(\<lambda>(v, \<omega>). app_sdl f v \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      using f unfolding sdl_measurable_def .
    show ?thesis
      unfolding fdia_val_def by (rule measurable_case_option_measure[OF h _ g]) simp
  qed
  show ?thesis
  proof (rule fdia_measurable)
    show "SHP_time (SDE_sc x b \<sigma> H) k \<in> borel_measurable M"
      by (rule SDE_time_measurable)
    show "(\<lambda>\<omega>. fdia_val (SDE_sc x b \<sigma> H) f k t \<omega>) \<in> borel_measurable M" for t
      using val[of "\<lambda>_. t"] by simp
    have "(\<lambda>\<omega>. real_of_ereal (SHP_time (SDE_sc x b \<sigma> H) k \<omega>)) \<in> borel_measurable M"
      using SDE_time_measurable by measurable
    then show "(\<lambda>\<omega>. fdia_val (SDE_sc x b \<sigma> H) f k (real_of_ereal (SHP_time (SDE_sc x b \<sigma> H) k \<omega>)) \<omega>)
        \<in> borel_measurable M"
      by (rule val)
    show "continuous (at_right t) (\<lambda>s. fdia_val (SDE_sc x b \<sigma> H) f k s \<omega>)"
      if "0 \<le> t" "ereal t < SHP_time (SDE_sc x b \<sigma> H) k \<omega>" for \<omega> t
      using SDE_rcont[OF fc] that unfolding shp_time_rcont_def by blast
  qed
qed

subsection \<open> Programs with a deterministic end state \<close>

text \<open> @{term "SHP_ends_in \<alpha> Z \<omega> Z'"}: from @{term Z}, @{term \<alpha>} stops at a finite time in the
  state @{term Z'}. A program has a deterministic end state if it can only end in one state
  (it may also diverge or fail, depending on the outcome). \<close>

definition SHP_ends_in :: "('a, 's) shp_time \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" where
"SHP_ends_in \<alpha> Z \<omega> Z' \<longleftrightarrow> (\<exists>t. SHP_time \<alpha> Z \<omega> = ereal t \<and> SHP_process \<alpha> Z t \<omega> = Some Z')"

definition SHP_det_end :: "('a, 's) shp_time \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bool" where
"SHP_det_end \<alpha> Z Z' \<longleftrightarrow> (\<forall>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longrightarrow> Z'' = Z')"

lemma SHP_det_end_discrete: "(\<And>\<omega>. P Z \<omega> \<in> {None, Some Z'}) \<Longrightarrow> SHP_det_end (discrete_SHP_time P) Z Z'"
  unfolding SHP_det_end_def SHP_ends_in_def
proof (intro allI impI)
  fix \<omega> Z'' assume "\<exists>t. SHP_time (discrete_SHP_time P) Z \<omega> = ereal t \<and> SHP_process (discrete_SHP_time P) Z t \<omega> = Some Z''"
  then have "P Z \<omega> = Some Z''" by auto
  moreover assume "\<And>\<omega>. P Z \<omega> \<in> {None, Some Z'}"
  then have "P Z \<omega> \<in> {None, Some Z'}" .
  ultimately show "Z'' = Z'" by auto
qed

lemma SHP_det_end_test: "SHP_det_end (SHP_test_time P) Z Z"
  unfolding SHP_test_time_def by (rule SHP_det_end_discrete) simp

lemma SHP_det_end_assign: "SHP_det_end (SHP_assign_time \<sigma>) Z (\<sigma> Z)"
  unfolding SHP_assign_time_def by (rule SHP_det_end_discrete) simp

lemma SHP_det_end_seq:
  "SHP_det_end \<alpha> Z Z1 \<Longrightarrow> SHP_det_end \<beta> Z1 Z2 \<Longrightarrow> SHP_det_end (\<alpha> ;\<^sub>T \<beta>) Z Z2"
  \<comment> \<open>Sketch. Unfold SHP_seq.rep_eq. If \<alpha>'s stop s is \<infinity>, so is the total. Otherwise the
    total is s + (\<beta>'s stop from \<alpha>'s state at s, or 0 if that is None); at the total time the
    process is None, or \<beta>'s process at its own stop time from the state Z1.\<close>
proof -
  assume a: "SHP_det_end \<alpha> Z Z1" and b: "SHP_det_end \<beta> Z1 Z2"
  show ?thesis
    unfolding SHP_det_end_def
  proof (intro allI impI)
    fix \<omega> Z'' assume "SHP_ends_in (\<alpha> ;\<^sub>T \<beta>) Z \<omega> Z''"
    then obtain T where T: "SHP_time (\<alpha> ;\<^sub>T \<beta>) Z \<omega> = ereal T" "SHP_process (\<alpha> ;\<^sub>T \<beta>) Z T \<omega> = Some Z''"
      unfolding SHP_ends_in_def by blast
    obtain p s where ps: "dest_SHP_time \<alpha> Z \<omega> = (p, s)" by (cases "dest_SHP_time \<alpha> Z \<omega>")
    have s0: "0 \<le> s" using SHP_time_nonneg[of \<alpha> Z \<omega>] ps by (simp add: SHP_time.rep_eq)
    have T1: "s + (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP_time \<beta> k' \<omega>)) = ereal T"
      using T(1) ps by (simp add: SHP_time.rep_eq SHP_seq_time.rep_eq Let_def)
    have T2: "fst (dest_SHP_time (\<alpha> ;\<^sub>T \<beta>) Z \<omega>) T = Some Z''"
      using T(2) by (simp add: SHP_process.rep_eq)
    have sfin: "s \<noteq> \<infinity>"
    proof
      assume "s = \<infinity>"
      moreover have "0 \<le> (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP_time \<beta> k' \<omega>))"
        by (auto split: option.splits intro: SHP_time_nonneg[of \<beta>, unfolded SHP_time.rep_eq, simplified])
      ultimately show False using T1 by (cases "case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP_time \<beta> k' \<omega>)") auto
    qed
    obtain s' where s': "s = ereal s'" using sfin s0 by (cases s) auto
    have s'0: "0 \<le> s'" using s0 s' by simp
    show "Z'' = Z2"
    proof (cases "p s'")
      case None
      then have "T = s'" using T1 s' by simp
      then show ?thesis using T2 None s' ps by (simp add: SHP_seq_time.rep_eq Let_def)
    next
      case (Some k')
      define e where "e = snd (dest_SHP_time \<beta> k' \<omega>)"
      have e0: "0 \<le> e" unfolding e_def using SHP_time_nonneg[of \<beta> k' \<omega>] by (simp add: SHP_time.rep_eq)
      have T1': "ereal s' + e = ereal T" using T1 Some s' e_def by simp
      obtain u where u: "e = ereal u" using T1' e0 by (cases e) auto
      have u0: "0 \<le> u" using e0 u by simp
      have Tu: "T = s' + u" using T1' u by simp
      have ea: "SHP_ends_in \<alpha> Z \<omega> k'"
        unfolding SHP_ends_in_def using ps s' Some by (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
      with a have k1: "k' = Z1" unfolding SHP_det_end_def by blast
      have "fst (dest_SHP_time \<beta> k' \<omega>) u = Some Z''"
        using T2 ps s' Some Tu u0 by (simp add: SHP_seq_time.rep_eq Let_def)
      then have "SHP_ends_in \<beta> Z1 \<omega> Z''"
        unfolding SHP_ends_in_def using u e_def k1 by (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
      with b show ?thesis unfolding SHP_det_end_def by blast
    qed
  qed
qed

text \<open> The diamond of a sequential composition splits at the end of the first program,
  for any formula and without assumptions on either program. \<close>

lemma fdia_seq_ends:
  "(\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f) Z \<omega> \<le> sup ((\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>) (\<Squnion>{(\<langle>\<beta>\<rangle>\<^sub>T f) Z' \<omega> | Z'. SHP_ends_in \<alpha> Z \<omega> Z'})"
  \<comment> \<open>Sketch. As in the proof of seq: times t < s are values of \<alpha>; if \<alpha>'s state at s is
    None, later values are 0, which is \<le> the \<alpha>-value at s (also 0); if it is Some Z', then
    SHP_ends_in \<alpha> Z \<omega> Z' and later values are \<beta>-values from Z' at t - s \<le> \<beta>'s stop.\<close>
proof -
  obtain p s where ps: "dest_SHP_time \<alpha> Z \<omega> = (p, s)" by (cases "dest_SHP_time \<alpha> Z \<omega>")
  have s0: "0 \<le> s" using SHP_time_nonneg[of \<alpha> Z \<omega>] ps by (simp add: SHP_time.rep_eq)
  define B where "B = \<Squnion>{(\<langle>\<beta>\<rangle>\<^sub>T f) Z' \<omega> | Z'. SHP_ends_in \<alpha> Z \<omega> Z'}"
  have Aup: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> s \<Longrightarrow>
      (case p t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> (\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>"
    unfolding fdia_app[of \<alpha> f Z \<omega>] ps by (intro Sup_upper) auto
  show ?thesis
    unfolding fdia_app[of "\<alpha> ;\<^sub>T \<beta>" f Z \<omega>] SHP_seq_time.rep_eq ps B_def[symmetric]
  proof (rule Sup_least, clarsimp simp: Let_def)
    fix t assume t0: "0 \<le> t"
      and tle: "ereal t \<le> s + (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP_time \<beta> k' \<omega>))"
    show "(ereal t < s \<longrightarrow> (case p t of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>) \<le> max ((\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>) B) \<and>
      (\<not> ereal t < s \<longrightarrow> (case case p (real_of_ereal s) of None \<Rightarrow> None
          | Some k' \<Rightarrow> fst (dest_SHP_time \<beta> k' \<omega>) (t - real_of_ereal s) of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>)
        \<le> max ((\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>) B)"
    proof (intro conjI impI)
      assume True: "ereal t < s"
      show "(case p t of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>) \<le> max ((\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>) B"
        using Aup[OF t0 less_imp_le[OF True]] by (auto split: option.splits intro: max.coboundedI1)
    next
      assume ns: "\<not> ereal t < s"
      define s' where "s' = real_of_ereal s"
      have se: "s = ereal s'" using ns s0 unfolding s'_def by (cases s) auto
      have s't: "s' \<le> t" using ns se by simp
      have s'0: "0 \<le> s'" using s0 se by simp
      have Au: "(case p s' of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> (\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>"
        by (rule Aup[OF s'0]) (simp add: se)
      show "(case case p (real_of_ereal s) of None \<Rightarrow> None
          | Some k' \<Rightarrow> fst (dest_SHP_time \<beta> k' \<omega>) (t - real_of_ereal s) of None \<Rightarrow> 0 | Some v \<Rightarrow> app_sdl f v \<omega>)
        \<le> max ((\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>) B"
      proof (cases "p s'")
        case None
        then show ?thesis unfolding s'_def[symmetric] using Au None by (simp add: max.coboundedI1)
      next
        case (Some k')
        have T0: "0 \<le> snd (dest_SHP_time \<beta> k' \<omega>)"
          using SHP_time_nonneg[of \<beta> k' \<omega>] by (simp add: SHP_time.rep_eq)
        have "ereal (t - s') \<le> snd (dest_SHP_time \<beta> k' \<omega>)"
        proof -
          have tle': "ereal t \<le> ereal s' + snd (dest_SHP_time \<beta> k' \<omega>)"
            using tle Some se unfolding s'_def[symmetric] by simp
          show ?thesis
            using tle' T0 by (cases "snd (dest_SHP_time \<beta> k' \<omega>)") (auto simp: field_simps)
        qed
        with s't have "(case fst (dest_SHP_time \<beta> k' \<omega>) (t - s') of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> (\<langle>\<beta>\<rangle>\<^sub>T f) k' \<omega>"
          unfolding fdia_app[of \<beta> f k' \<omega>] by (intro Sup_upper) auto
        also have "\<dots> \<le> B"
          unfolding B_def
        proof (rule Sup_upper, clarsimp, rule exI[of _ k'])
          show "(\<langle>\<beta>\<rangle>\<^sub>T f) k' \<omega> = (\<langle>\<beta>\<rangle>\<^sub>T f) k' \<omega> \<and> SHP_ends_in \<alpha> Z \<omega> k'"
            unfolding SHP_ends_in_def using ps se Some
            by (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
        qed
        finally show ?thesis unfolding s'_def[symmetric] using Some by (simp add: max.coboundedI2)
      qed
    qed
  qed
qed

lemma fdia_ends_in: "SHP_ends_in \<alpha> Z \<omega> Z' \<Longrightarrow> app_sdl f Z' \<omega> \<le> (\<langle>\<alpha>\<rangle>\<^sub>T f) Z \<omega>"
proof -
  assume "SHP_ends_in \<alpha> Z \<omega> Z'"
  then obtain t where t: "SHP_time \<alpha> Z \<omega> = ereal t" "SHP_process \<alpha> Z t \<omega> = Some Z'"
    unfolding SHP_ends_in_def by blast
  have t0: "0 \<le> t" using SHP_time_nonneg[of \<alpha> Z \<omega>] t(1) by simp
  show ?thesis
    unfolding fdia_app[of \<alpha> f Z \<omega>]
    using t t0 by (intro Sup_upper) (auto simp: SHP_time.rep_eq SHP_process.rep_eq intro!: exI[of _ t])
qed

subsection \<open> Ville's inequality for SDE_sc programs \<close>

context sdl_brownian
begin

text \<open> From a fixed admissible initial state, the probability that a non-negative
  @{text "C\<^sup>2"} formula with non-positive generator reaches @{term c} along the SDE_sc is at
  most its initial value divided by @{term c}. \<close>

text \<open> Pointwise approximation of the diamond value: if the diamond from an admissible
  state reaches @{term c} and the run does not stop at once, then for every @{term "c' < c"}
  the path, strictly before its exit time, has formula value above @{term "c'"}. \<close>

lemma SDE_reach_approx:
  assumes ok: "sde_ok x b \<sigma> H k" and c2: "sde_c2 x H \<phi>" and nn: "\<And>k. 0 \<le> \<phi> k" and c': "c' < c"
    and le: "ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) k \<omega>" and pos: "0 < sde_T x b \<sigma> H k \<omega>"
  shows "\<exists>t\<ge>0. ennreal t < sde_T x b \<sigma> H k \<omega> \<and> c' < \<phi> (put\<^bsub>x\<^esub> k (sde_Y x b \<sigma> H k t \<omega>))"
proof -
  have vwb: "vwb_lens x" using ok by (simp add: sde_ok_def)
  define G where "G = {v. H (put\<^bsub>x\<^esub> k v)}"
  define g where "g = (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
  define Y where "Y = sde_Y x b \<sigma> H k"
  define \<zeta> where "\<zeta> = sde_T x b \<sigma> H k"
  have cl: "continuous_on (closure G) g"
    using c2 ok unfolding sde_c2_def g_def G_def sde_ok_def by blast
  have YG: "\<And>s. 0 \<le> s \<Longrightarrow> ennreal s < \<zeta> \<omega> \<Longrightarrow> Y s \<omega> \<in> G"
    using sde_Y_dom[OF ok] unfolding Y_def \<zeta>_def G_def by blast
  have Ycl: "\<And>s. sde_reach Y \<zeta> s \<omega> \<Longrightarrow> Y s \<omega> \<in> closure G"
    using sde_Y_closure[OF ok] unfolding Y_def \<zeta>_def G_def by blast
  have zpos: "0 < \<zeta> \<omega>" using pos unfolding \<zeta>_def .
  have "\<exists>t\<ge>0. ennreal t < \<zeta> \<omega> \<and> c' < g (Y t \<omega>)"
  proof (cases "c' < 0")
    case True
    then show ?thesis using zpos nn[of "put\<^bsub>x\<^esub> k (Y 0 \<omega>)"] by (intro exI[of _ 0]) (simp add: g_def)
  next
    case False
    have "ereal c' < (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) k \<omega>" by (rule less_le_trans[OF _ le]) (simp add: c')
    then obtain e where e: "e \<in> {(case fst (dest_SHP_time (SDE_sc x b \<sigma> H) k \<omega>) t of Some v \<Rightarrow> app_sdl (SdL_fun \<phi>) v \<omega> | None \<Rightarrow> 0)
               | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP_time (SDE_sc x b \<sigma> H) k \<omega>)}" "ereal c' < e"
      unfolding fdia_app[of "SDE_sc x b \<sigma> H" _ k \<omega>] by (auto simp: less_Sup_iff)
    then obtain t where t0: "0 \<le> t"
      and eq: "e = (case SHP_process (SDE_sc x b \<sigma> H) k t \<omega> of Some v \<Rightarrow> app_sdl (SdL_fun \<phi>) v \<omega> | None \<Rightarrow> 0)"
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
      have Yt: "Y t \<omega> \<in> closure G" by (rule Ycl[OF reach])
      have evI: "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
        using tpos by (auto simp: eventually_at_left intro!: exI[of _ 0])
      have evG: "eventually (\<lambda>s. Y s \<omega> \<in> closure G) (at_left t)"
      proof (rule eventually_mono[OF evI])
        fix s assume s: "0 < s \<and> s < t"
        then have "ennreal s < \<zeta> \<omega>" using et[symmetric] by (simp add: ennreal_lessI)
        then show "Y s \<omega> \<in> closure G" using s by (intro closure_subset[THEN subsetD] YG) auto
      qed
      have tend: "((\<lambda>s. g (Y s \<omega>)) \<longlongrightarrow> g (Y t \<omega>)) (at_left t)"
        by (rule continuous_on_tendsto_compose[OF cl lim Yt evG])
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


lemma SDE_ville_aux:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B \<and> c * measure M B \<le> \<phi> Z"
proof -
  have vwb: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and Hop: "sde_open x H" and HZ: "H Z"
    using ok by (simp_all add: sde_ok_def)
  define G where "G = {v. H (put\<^bsub>x\<^esub> Z v)}"
  define g where "g = (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> Z v))"
  obtain \<Phi> \<zeta>' where flow: "ito_lsde_flow G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) \<Phi> \<zeta>'"
    and ae: "AE \<omega> in M. \<forall>v. H (put\<^bsub>x\<^esub> Z v) \<longrightarrow> 0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> \<and>
      sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> = \<zeta>' v \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta>' v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> Z v) t \<omega> = \<Phi> v t \<omega>)"
    unfolding G_def by (rule sde_run_flow[OF vwb co Hop])
  define Y where "Y = \<Phi> (get\<^bsub>x\<^esub> Z)"
  define \<zeta> where "\<zeta> = \<zeta>' (get\<^bsub>x\<^esub> Z)"
  have x0G: "get\<^bsub>x\<^esub> Z \<in> G" using HZ vwb unfolding G_def by simp
  have props: "ito_lsde_props G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) (\<lambda>_. get\<^bsub>x\<^esub> Z) Y \<zeta>"
    using flow x0G unfolding ito_lsde_flow_def Y_def \<zeta>_def by blast
  have Gopen: "open G" using Hop unfolding sde_open_def G_def by blast
  have coef: "ito_lsde_coeffs G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v))"
    using co unfolding G_def by (rule sde_coeffs_ito_lsde)
  interpret lp: ito_lsde_process W F G "\<lambda>v. b (put\<^bsub>x\<^esub> Z v)" "\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)"
      "\<lambda>_. get\<^bsub>x\<^esub> Z" Y \<zeta>
    by (rule ito_lsde_props_process[OF props Gopen coef]) (rule x0G)
  obtain f' f'' where c2g: "ito_c2_on G g f' f''"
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
  define B0 where "B0 = {w\<in>space M. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> w \<and> c' < g (Y t w)}"
  have ville: "c * measure M B0 \<le> \<phi> Z"
  proof -
    have "c * measure M B0 \<le> (\<integral>w. g (get\<^bsub>x\<^esub> Z) \<partial>M)"
      unfolding B0_def by (rule lp.ville_lsde(4)[OF Gopen subset_refl c2g nnG genG intg c])
    also have "\<dots> = \<phi> Z" proof -
      have "measure M (space M) = 1"
        using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
      then show ?thesis using gZ by simp
    qed
    finally show ?thesis .
  qed
  have B0: "B0 \<in> sets M"
    unfolding B0_def by (rule lp.ville_lsde(3)[OF Gopen subset_refl c2g nnG genG intg c])
  have ae0: "AE \<omega> in M. 0 < sde_T x b \<sigma> H Z \<omega> \<and> sde_T x b \<sigma> H Z \<omega> = \<zeta> \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta> \<omega> \<longrightarrow> sde_Y x b \<sigma> H Z t \<omega> = Y t \<omega>)"
    using ae by eventually_elim (use HZ vwb in \<open>auto simp: \<zeta>_def Y_def dest: spec[of _ "get\<^bsub>x\<^esub> Z"]\<close>)
  obtain N where N: "N \<in> null_sets M" and good: "\<And>\<omega>. \<omega> \<in> space M - N \<Longrightarrow> 0 < sde_T x b \<sigma> H Z \<omega> \<and>
      sde_T x b \<sigma> H Z \<omega> = \<zeta> \<omega> \<and> (\<forall>t\<ge>0. ennreal t < \<zeta> \<omega> \<longrightarrow> sde_Y x b \<sigma> H Z t \<omega> = Y t \<omega>)"
    using AE_E3[OF ae0] by blast
  have sub: "{\<omega>\<in>space M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B0 \<union> N"
  proof (rule subsetI)
    fix \<omega> assume \<omega>: "\<omega> \<in> {\<omega>\<in>space M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>}"
    show "\<omega> \<in> B0 \<union> N"
    proof (cases "\<omega> \<in> N")
      case False
      then have gd: "0 < sde_T x b \<sigma> H Z \<omega>" "sde_T x b \<sigma> H Z \<omega> = \<zeta> \<omega>"
        "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < \<zeta> \<omega> \<Longrightarrow> sde_Y x b \<sigma> H Z t \<omega> = Y t \<omega>"
        using good[of \<omega>] \<omega> by auto
      have "\<exists>t\<ge>0. ennreal t < \<zeta> \<omega> \<and> c' < g (Y t \<omega>)" if c': "c' < c" for c'
      proof -
        obtain t where t: "0 \<le> t" "ennreal t < sde_T x b \<sigma> H Z \<omega>"
          "c' < \<phi> (put\<^bsub>x\<^esub> Z (sde_Y x b \<sigma> H Z t \<omega>))"
          using SDE_reach_approx[OF ok c2 nn c' _ gd(1)] \<omega> by auto
        then show ?thesis using gd by (intro exI[of _ t]) (simp add: g_def)
      qed
      then show ?thesis using \<omega> unfolding B0_def by blast
    qed simp
  qed
  have "measure M (B0 \<union> N) = measure M B0" by (rule measure_Un_null_set[OF B0 N])
  then show ?thesis using sub ville B0 N by (intro bexI[of _ "B0 \<union> N"]) auto
qed

lemma SDE_ville:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "c * \<P>(\<omega> in M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> \<phi> Z"
proof -
  obtain B where B: "B \<in> sets M" "{\<omega>\<in>space M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B"
    "c * measure M B \<le> \<phi> Z" using SDE_ville_aux[OF ok c2 c nn gen] by blast
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have "c * \<P>(\<omega> in M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> c * measure M B"
    using c B by (intro mult_left_mono finite_measure.finite_measure_mono[OF fm _ B(1)]) auto
  then show ?thesis using B(3) by linarith
qed


end

context sdl_filtered
begin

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

subsection \<open> Ville's property of a program, and the generic differential rule \<close>

text \<open> The property of the program after the prefix that the differential rule needs:
  Ville's inequality at a start state @{term Z}, in superset form (the event of the diamond
  need not be measurable), and its version at a random start @{term "put\<^bsub>x\<^esub> Z (R \<omega>)"}
  with @{term R} measurable at time 0, on an initial event @{term A} where @{term "\<phi>"} is
  bounded by @{term B}. Neither mentions the domain or the coefficients. The rules
  @{text diff_gen} and @{text diff_random_gen} are generic in the program. \<close>

definition ville_at :: "('a, 's) shp_time \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> bool" where
  "ville_at \<beta> \<phi> Z \<longleftrightarrow> (\<forall>c>0. \<exists>B\<in>sets M.
     {\<omega>\<in>space M. ereal c \<le> (\<langle>\<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B \<and> c * measure M B \<le> \<phi> Z)"

abbreviation ville_all :: "('a, 's) shp_time \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> bool" where
  "ville_all \<beta> \<phi> \<equiv> \<forall>Z. ville_at \<beta> \<phi> Z"

definition ville_random :: "('a, 's) shp_time \<Rightarrow> ('v::topological_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> bool" where
  "ville_random \<beta> x \<phi> Z \<longleftrightarrow> (\<forall>c B A R. 0 < c \<longrightarrow> 0 \<le> B \<longrightarrow> B < c \<longrightarrow>
     R \<in> borel_measurable (ito_augment M F 0) \<longrightarrow> A \<in> sets (ito_augment M F 0) \<longrightarrow>
     (\<forall>\<omega>\<in>A. \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<le> B) \<longrightarrow>
     (\<exists>E\<in>sets M. {\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>\<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> E \<and>
        c * measure M E \<le> B * measure M A))"

end

context sdl_brownian
begin

text \<open> Scalar SDE: Ville's property at every state. In a state that is not admissible the
  program stops at once, and the diamond is the value of @{term \<phi>} there. \<close>

lemma SDE_ville_at:
  assumes c2: "sde_c2 x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s \<omega>. H s \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) s \<omega> \<le> 0"
  shows "ville_at (SDE_sc x b \<sigma> H) \<phi> Z"
  unfolding ville_at_def
proof (intro allI impI)
  fix c :: real assume c: "0 < c"
  show "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B \<and> c * measure M B \<le> \<phi> Z"
  proof (cases "sde_ok x b \<sigma> H Z")
    case True
    show ?thesis by (rule SDE_ville_aux[OF True c2 c nn]) (use gen in blast)
  next
    case nok: False
    have le: "(\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (\<phi> Z)" for \<omega>
      unfolding fdia_app[of "SDE_sc x b \<sigma> H" "SdL_fun \<phi>" Z \<omega>] using nok
      by (intro Sup_least) (auto simp: SDE_rep SdL_fun.rep_eq split: if_splits)
    have m1: "measure M (space M) = 1"
      using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
    show ?thesis
    proof (cases "c \<le> \<phi> Z")
      case True
      then show ?thesis using m1 by (intro bexI[of _ "space M"]) auto
    next
      case False
      have "{\<omega>\<in>space M. ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} = {}"
      proof (intro equals0I, elim CollectE conjE)
        fix \<omega> assume "ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>"
        then have "ereal c \<le> ereal (\<phi> Z)" using le[of \<omega>] by (rule order_trans)
        then show False using False by simp
      qed
      then show ?thesis using c nn[of Z] by (intro bexI[of _ "{}"]) auto
    qed
  qed
qed

end

context sdl_filtered
begin

theorem diff_gen:
  assumes va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using fnn0 by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have fnn: "\<And>s \<omega>. 0 \<le> app_sdl ?f s \<omega>" using nn' by (simp add: SdL_fun.rep_eq)
  have dia0: "0 \<le> (\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z w0"
  proof -
    have t0: "0 \<le> snd (dest_SHP_time \<alpha> Z w0)"
      using SHP_time_nonneg[of \<alpha> Z w0] by (simp add: SHP_time.rep_eq)
    have "(case fst (dest_SHP_time \<alpha> Z w0) 0 of Some v \<Rightarrow> app_sdl ?f v w0 | None \<Rightarrow> 0)
        \<le> (\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z w0"
      unfolding fdia_app[of \<alpha> ?f Z w0] using t0 by (intro Sup_upper) (auto intro!: exI[of _ 0] simp: zero_ereal_def)
    then show ?thesis using fnn by (auto split: option.splits intro: order_trans)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 bd[of w0] by (rule order_trans)
    then show ?thesis using k0 by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 k0 by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>}"
    have inE: "SHP_ends_in \<alpha> Z \<omega> Z' \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>" by simp
      note sp = fdia_seq_ends[of \<alpha> "\<beta>" ?f Z \<omega>]
      have a1: "(\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF bd]) (simp add: kp)
      show ?thesis
      proof (cases "SHP_ends_in \<alpha> Z \<omega> Z'")
        case True
        have eq: "{(\<langle>\<beta>\<rangle>\<^sub>T ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''} = {(\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>}"
          using True de unfolding SHP_det_end_def by blast
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega>) ((\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 True unfolding le_sup_iff by (auto dest: leD)
      next
        case False
        have eq: "{(\<langle>\<beta>\<rangle>\<^sub>T ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''} = {}"
          using False de unfolding SHP_det_end_def by blast
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega>) (-\<infinity>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 by simp
      qed
    qed
    show ?thesis
    proof (cases "?E = {}")
      case True
      have e: "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>} = {}" using True by blast
      show ?thesis by (simp only: e) (simp add: p0)
    next
      case False
      then obtain w1 where w1: "w1 \<in> ?E" by blast
      have e1: "SHP_ends_in \<alpha> Z w1 Z'" using inE[OF w1] by blast
      have fZ': "\<phi> Z' \<le> k * p"
      proof -
        have "ereal (\<phi> Z') \<le> (\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z w1"
          using fdia_ends_in[OF e1, of ?f] by (simp add: SdL_fun.rep_eq)
        also have "\<dots> \<le> ereal (k * p)" by (rule bd)
        finally show ?thesis by simp
      qed
      obtain B where B: "B \<in> sets M"
        "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>} \<subseteq> B" "k * measure M B \<le> \<phi> Z'"
        using va[unfolded ville_at_def, rule_format, OF k0] by blast
      have "?E \<subseteq> B" using inE B(2) by auto
      then have "measure M ?E \<le> measure M B" by (rule finite_measure.finite_measure_mono[OF fm _ B(1)])
      moreover have "k * measure M B \<le> k * p" using B(3) fZ' by linarith
      ultimately show ?thesis using k0 by (simp add: mult_le_cancel_left_pos)
    qed
  qed
qed

end

context sdl_brownian
begin


subsection \<open> The differential rule \<close>

text \<open> The differential rule (Platzer Thm 4), for an SDE run after a program with a
  deterministic end state. A random end state on one slice is @{text diff_random_sc} below. \<close>

theorem diff_sc:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
  \<comment> \<open>Sketch. 0 \<le> p (pos: 0 \<le> \<langle>\<alpha>\<rangle> f \<le> k p). If 1 \<le> p: prob_space.prob_le_1 (or measure 0 if
    not measurable). Otherwise k p < k, so by fdia_seq_ends the event is contained in
    E = {\<omega>. \<exists>Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<and> k \<le> \<langle>SDE_sc\<rangle> f Z'' \<omega>} = {SHP_ends_in \<alpha> Z \<omega> Z' \<and>
    k \<le> \<langle>SDE_sc\<rangle> f Z' \<omega>} (SHP_det_end). If no \<omega> ends in Z', E is empty. Otherwise
    F Z' \<le> k p (fdia_ends_in). If sde_ok x b \<sigma> H Z': SDE_ville with c = k (the generator
    premise from H \<longrightarrow>_S \<dots> \<le> 0 at the states put x Z' v with H; SdL_imp_def, iverson) gives
    k \<cdot> P(k \<le> \<langle>SDE_sc\<rangle> f Z') \<le> F Z' \<le> k p; transfer to the event by monotonicity (measure 0 if the
    event is not measurable). If not sde_ok: \<langle>SDE_sc\<rangle> f Z' \<omega> = F Z' \<le> k p < k, so E is empty.\<close>
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_gen[OF SDE_ville_at[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7,9)])
qed

subsection \<open> The differential rule for a random end state on the slice \<close>

text \<open> Ville's bound for the SDE started at a random point of one slice, on an initial
  event @{term A} where that point is in the domain. \<close>


lemma SDE_ville_random_aux:
  assumes x: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H"
    and c2: "sde_c2 x H \<phi>" and c: "0 < c" and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)"
    and A: "A \<in> sets (ito_augment M F 0)" and AH: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R \<omega>))"
    and bnd: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<le> B"
  shows "\<exists>E\<in>sets M. {\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<partial>M)"
  \<comment> \<open>Sketch. Slice G through Z, flow (\<Phi>, \<zeta>) = sde_slice_flow (sde_slice_flow_ok); by
    sde_path_put / sde_exit_put, the SDE_sc from put x Z v runs along \<Phi> v, \<zeta> v. Exhaust G by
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
  obtain \<Phi> \<zeta> where flow0: "ito_lsde_flow {v. H (put\<^bsub>x\<^esub> Z v)} (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) \<Phi> \<zeta>"
    and ae: "AE \<omega> in M. \<forall>v. H (put\<^bsub>x\<^esub> Z v) \<longrightarrow> 0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> \<and>
      sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> = \<zeta> v \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta> v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> Z v) t \<omega> = \<Phi> v t \<omega>)"
    by (rule sde_run_flow[OF x co op])
  obtain N where N: "N \<in> null_sets M" and good: "\<And>\<omega> v. \<omega> \<in> space M - N \<Longrightarrow> H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
      0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> \<and> sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> = \<zeta> v \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta> v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> Z v) t \<omega> = \<Phi> v t \<omega>)"
  proof -
    obtain N where "\<And>\<omega>. \<omega> \<in> space M - N \<Longrightarrow> \<forall>v. H (put\<^bsub>x\<^esub> Z v) \<longrightarrow> 0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> \<and>
      sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z v) \<omega> = \<zeta> v \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta> v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> Z v) t \<omega> = \<Phi> v t \<omega>)" "N \<in> null_sets M"
      by (rule AE_E3[OF ae]) blast
    then show thesis by (intro that[of N]) blast+
  qed
  have pp: "put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> Z v) u = put\<^bsub>x\<^esub> Z u" for u v using x by simp
  have Gopen: "open G" using op unfolding sde_open_def G_def by blast
  have coef: "ito_lsde_coeffs G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v))"
    using co unfolding G_def by (rule sde_coeffs_ito_lsde)
  have flow: "ito_lsde_flow G (\<lambda>v. b (put\<^bsub>x\<^esub> Z v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> Z v)) \<Phi> \<zeta>"
    using flow0 unfolding G_def .
  have okA: "sde_ok x b \<sigma> H (put\<^bsub>x\<^esub> Z (R \<omega>))" if "\<omega> \<in> A" for \<omega>
    using x co op AH[OF that] unfolding sde_ok_def by blast
  have RG: "R \<omega> \<in> G" if "\<omega> \<in> A" for \<omega> using AH[OF that] unfolding G_def by simp
  define P where "P = (\<lambda>\<omega>. \<forall>c'<c. \<exists>t\<ge>0. ennreal t < \<zeta> (R \<omega>) \<omega> \<and> c' < g (\<Phi> (R \<omega>) t \<omega>))"
  have reachP: "P \<omega>" if wA: "\<omega> \<in> A" and wN: "\<omega> \<in> space M - N"
    and wle: "ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>" for \<omega>
  proof -
    note gd = good[OF wN AH[OF wA]]
    have "\<exists>t\<ge>0. ennreal t < \<zeta> (R \<omega>) \<omega> \<and> c' < g (\<Phi> (R \<omega>) t \<omega>)" if c': "c' < c" for c'
    proof -
      obtain t where t: "0 \<le> t" "ennreal t < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>"
          "c' < \<phi> (put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> Z (R \<omega>)) (sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> Z (R \<omega>)) t \<omega>))"
        using SDE_reach_approx[OF okA[OF wA] c2 nn c' wle] gd by blast
      then show ?thesis using gd by (intro exI[of _ t]) (simp add: pp g_def)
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
    moreover have "{\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> (\<Union>n. E n) \<union> N"
    proof (rule subsetI, clarify)
      fix \<omega> assume \<omega>: "\<omega> \<in> space M" "\<omega> \<in> A" "ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>"
        and nN: "\<omega> \<notin> N"
      obtain n where "\<omega> \<in> An n" using AnU \<omega>(2) by blast
      then show "\<omega> \<in> (\<Union>n. E n)" using \<omega> nN reachP unfolding E_def by blast
    qed
    moreover have "measure M ((\<Union>n. E n) \<union> N) = measure M (\<Union>n. E n)"
      using Em N by (intro measure_Un_null_set) auto
    ultimately show ?thesis unfolding h_def using N by (intro bexI[of _ "(\<Union>n. E n) \<union> N"]) auto
  qed
qed



lemma SDE_ville_random:
  assumes c2: "sde_c2 x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s \<omega>. H s \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) s \<omega> \<le> 0"
  shows "ville_random (SDE_sc x b \<sigma> H) x \<phi> Z'"
  unfolding ville_random_def
proof (intro allI impI)
  fix c B :: real and A R
  assume c: "0 < c" and B0: "0 \<le> B" and Bc: "B < c"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and bd: "\<forall>\<omega>\<in>A. \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> B"
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have AM: "A \<in> sets M" using A Aug.subalgebra_F unfolding subalgebra_def by blast
  have mAnn: "0 \<le> measure M A" by simp
  let ?S = "{\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>}"
  have nokS: "False" if "\<omega> \<in> A" and nok: "\<not> sde_ok x b \<sigma> H (put\<^bsub>x\<^esub> Z' (R \<omega>))"
    and le: "ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" for \<omega>
  proof -
    have "ereal c \<le> \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>))"
      using le SDE_not_ok_fdia[OF nok] by (simp add: SdL_fun.rep_eq)
    then show False using bd that(1) Bc by (force dest: bspec)
  qed
  show "\<exists>E\<in>sets M. ?S \<subseteq> E \<and> c * measure M E \<le> B * measure M A"
  proof (cases "vwb_lens x \<and> sde_coeffs x b \<sigma> H \<and> sde_open x H")
    case False
    have "?S = {}"
      using False nokS by (auto simp: sde_ok_def)
    then show ?thesis using B0 by (intro bexI[of _ "{}"]) auto
  next
    case True
    then have vwb: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H" by blast+
    define AH where "AH = {\<omega>\<in>A. H (put\<^bsub>x\<^esub> Z' (R \<omega>))}"
    have AHm: "AH \<in> sets (ito_augment M F 0)"
    proof -
      have "R -` {v. H (put\<^bsub>x\<^esub> Z' v)} \<inter> space (ito_augment M F 0) \<in> sets (ito_augment M F 0)"
        by (rule measurable_sets[OF R]) (use op in \<open>auto simp: sde_open_def intro: borel_open\<close>)
      then have "A \<inter> (R -` {v. H (put\<^bsub>x\<^esub> Z' v)} \<inter> space (ito_augment M F 0)) \<in> sets (ito_augment M F 0)"
        using A by blast
      moreover have "A \<inter> (R -` {v. H (put\<^bsub>x\<^esub> Z' v)} \<inter> space (ito_augment M F 0)) = AH"
        using sets.sets_into_space[OF A] unfolding AH_def by auto
      ultimately show ?thesis by simp
    qed
    have AHM: "AH \<in> sets M" using AHm Aug.subalgebra_F unfolding subalgebra_def by blast
    have inAH: "\<omega> \<in> AH \<and> ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" if "\<omega> \<in> ?S" for \<omega>
    proof -
      from that have wA: "\<omega> \<in> A" and le: "ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" by blast+
      have "H (put\<^bsub>x\<^esub> Z' (R \<omega>))"
      proof (rule ccontr)
        assume nH: "\<not> H (put\<^bsub>x\<^esub> Z' (R \<omega>))"
        then have "\<not> sde_ok x b \<sigma> H (put\<^bsub>x\<^esub> Z' (R \<omega>))" unfolding sde_ok_def by blast
        then show False using nokS wA le by blast
      qed
      then show ?thesis using wA le unfolding AH_def by blast
    qed
    have AHH: "\<And>\<omega>. \<omega> \<in> AH \<Longrightarrow> H (put\<^bsub>x\<^esub> Z' (R \<omega>))" unfolding AH_def by simp
    have AHb: "\<And>\<omega>. \<omega> \<in> AH \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> B" using bd unfolding AH_def by blast
    obtain E' where E': "E' \<in> sets M"
      "{\<omega>\<in>space M. \<omega> \<in> AH \<and> ereal c \<le> (\<langle>SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>} \<subseteq> E'"
      "c * measure M E' \<le> (\<integral>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<partial>M)"
      using SDE_ville_random_aux[OF vwb co op c2 c nn gen R AHm AHH AHb] by blast
    have AHA: "measure M AH \<le> measure M A"
      by (rule finite_measure.finite_measure_mono[OF fm _ AM]) (auto simp: AH_def)
    have ibound: "(\<integral>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<partial>M) \<le> B * measure M A"
    proof (cases "integrable M (\<lambda>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)))")
      case True
      have ib: "integrable M (\<lambda>\<omega>. B * indicator AH \<omega>)"
        by (rule integrable_real_mult_indicator[OF AHM finite_measure.integrable_const[OF fm, of B]])
      have "(\<integral>\<omega>. indicator AH \<omega> * \<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<partial>M) \<le> (\<integral>\<omega>. B * indicator AH \<omega> \<partial>M)"
        by (rule integral_mono[OF True ib]) (use B0 in \<open>auto simp: indicator_def AH_def bd\<close>)
      also have "\<dots> = B * measure M AH" using AHM by simp
      also have "\<dots> \<le> B * measure M A" using AHA B0 by (rule mult_left_mono)
      finally show ?thesis .
    next
      case False
      then show ?thesis using B0 mAnn by (simp add: not_integrable_integral_eq)
    qed
    have "?S \<subseteq> E'" using inAH E'(2) by auto
    then show ?thesis using E'(1,3) ibound by (intro bexI[of _ E']) auto
  qed
qed

end

context sdl_filtered
begin

theorem diff_random_gen:
  assumes vr: "ville_random \<beta> x \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using fnn0 by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have fnn: "\<And>s \<omega>. 0 \<le> app_sdl ?f s \<omega>" using nn' by (simp add: SdL_fun.rep_eq)
  have dia0: "0 \<le> (\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z w0"
  proof -
    have t0: "0 \<le> snd (dest_SHP_time \<alpha> Z w0)"
      using SHP_time_nonneg[of \<alpha> Z w0] by (simp add: SHP_time.rep_eq)
    have "(case fst (dest_SHP_time \<alpha> Z w0) 0 of Some v \<Rightarrow> app_sdl ?f v w0 | None \<Rightarrow> 0)
        \<le> (\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z w0"
      unfolding fdia_app[of \<alpha> ?f Z w0] using t0 by (intro Sup_upper) (auto intro!: exI[of _ 0] simp: zero_ereal_def)
    then show ?thesis using fnn by (auto split: option.splits intro: order_trans)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 bd[of w0] by (rule order_trans)
    then show ?thesis using k0 by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 k0 by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>}"
    have inE: "\<omega> \<in> A \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> (\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T ?f) Z \<omega>" by simp
      note sp = fdia_seq_ends[of \<alpha> "\<beta>" ?f Z \<omega>]
      have a1: "(\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF bd]) (simp add: kp)
      show ?thesis
      proof (cases "\<omega> \<in> A")
        case True
        have eq: "{(\<langle>\<beta>\<rangle>\<^sub>T ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''}
            = {(\<langle>\<beta>\<rangle>\<^sub>T ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>}"
          using True ends by auto
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega>) ((\<langle>\<beta>\<rangle>\<^sub>T ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 True unfolding le_sup_iff by (auto dest: leD)
      next
        case False
        have eq: "{(\<langle>\<beta>\<rangle>\<^sub>T ?f) Z'' \<omega> | Z''. SHP_ends_in \<alpha> Z \<omega> Z''} = {}"
          using False ends by auto
        then have "ereal k \<le> sup ((\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega>) (-\<infinity>)"
          using order_trans[OF le sp] by (simp add: eq)
        then show ?thesis using a1 by simp
      qed
    qed
    have fA: "\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> k * p" if "\<omega> \<in> A" for \<omega>
    proof -
      have "ereal (\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>))) \<le> (\<langle>\<alpha>\<rangle>\<^sub>T ?f) Z \<omega>"
        using fdia_ends_in[of \<alpha> Z \<omega> "put\<^bsub>x\<^esub> Z' (R \<omega>)" ?f] ends that by (simp add: SdL_fun.rep_eq)
      also have "\<dots> \<le> ereal (k * p)" by (rule bd)
      finally show ?thesis by simp
    qed
    have kp0: "0 \<le> k * p" using p0 k0 by simp
    obtain E where E: "E \<in> sets M"
      "{\<omega>\<in>space M. \<omega> \<in> A \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>} \<subseteq> E"
      "k * measure M E \<le> (k * p) * measure M A"
      using vr[unfolded ville_random_def, rule_format, OF k0 kp0 kp R A fA] by blast
    have sub: "?E \<subseteq> E" using inE E(2) by auto
    have mle: "measure M ?E \<le> measure M E" by (rule finite_measure.finite_measure_mono[OF fm sub E(1)])
    have mA: "measure M A \<le> 1" by (rule prob_space.prob_le_1[OF sdl_prob_space])
    have "(k * p) * measure M A \<le> (k * p) * 1" by (rule mult_left_mono[OF mA kp0])
    then have "k * measure M ?E \<le> k * p"
      using E(3) mult_left_mono[OF mle k0[THEN less_imp_le]] by linarith
    then show ?thesis using k0 by (simp add: mult_le_cancel_left_pos)
  qed
qed

end

context sdl_brownian
begin

text \<open> The differential rule when the prefix ends, on an initial event @{term A}, at a
  random point @{term "put\<^bsub>x\<^esub> Z' (R \<omega>)"} of one slice, and does not end otherwise. This
  covers random assignments to the moving coordinate followed by tests. \<close>

theorem diff_random_sc:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE_sc x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
  \<comment> \<open>Sketch. As diff: if 1 \<le> p trivial; else k p < k and, by fdia_seq_ends, the event is
    inside {\<omega> \<in> A. k \<le> \<langle>SDE_sc\<rangle> \<phi> (put x Z' (R \<omega>)) \<omega>}. On A, \<phi> (put x Z' (R \<omega>)) \<le> k p
    (fdia_ends_in). Split A by A_H = A \<inter> {H (put x Z' (R \<omega>))} (in ito_augment M F 0:
    the slice is open, R measurable): off A_H the SDE_sc is not ok and the diamond is
    \<phi> \<le> k p < k (SDE_not_ok_fdia). On A_H apply SDE_ville_random_aux with B = k p:
    k \<cdot> measure \<le> \<integral> indicator A_H \<cdot> \<phi> \<le> k p.\<close>
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_random_gen[OF SDE_ville_random[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7) R A ends])
qed

subsection \<open> Agreement with the reference run \<close>

text \<open> For an admissible state, the run used here agrees almost surely with the reference run
  @{const sde_path}, @{const sde_exit}: same exit time and same path before it. \<close>

lemma sde_run_ae_ref:
  assumes ok: "sde_ok x b \<sigma> H k"
  shows "AE \<omega> in M. sde_T x b \<sigma> H k \<omega> = sde_exit x b \<sigma> H k \<omega> \<and>
    (\<forall>t\<ge>0. ennreal t < sde_exit x b \<sigma> H k \<omega> \<longrightarrow> sde_Y x b \<sigma> H k t \<omega> = sde_path x b \<sigma> H k t \<omega>)"
proof -
  have vwb: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H" and Hk: "H k"
    using ok by (simp_all add: sde_ok_def)
  define G where "G = {v. H (put\<^bsub>x\<^esub> k v)}"
  obtain \<Phi> \<zeta> where flow: "ito_lsde_flow G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) \<Phi> \<zeta>"
    and ae: "AE \<omega> in M. \<forall>v. H (put\<^bsub>x\<^esub> k v) \<longrightarrow> 0 < sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> \<and>
      sde_T x b \<sigma> H (put\<^bsub>x\<^esub> k v) \<omega> = \<zeta> v \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta> v \<omega> \<longrightarrow> sde_Y x b \<sigma> H (put\<^bsub>x\<^esub> k v) t \<omega> = \<Phi> v t \<omega>)"
    unfolding G_def by (rule sde_run_flow[OF vwb co op])
  have x0G: "get\<^bsub>x\<^esub> k \<in> G" using Hk vwb unfolding G_def by simp
  have p1: "ito_lsde_props G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (\<lambda>_. get\<^bsub>x\<^esub> k)
      (\<Phi> (get\<^bsub>x\<^esub> k)) (\<zeta> (get\<^bsub>x\<^esub> k))"
    using flow x0G unfolding ito_lsde_flow_def by blast
  have p2: "ito_lsde_props G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (\<lambda>_. get\<^bsub>x\<^esub> k)
      (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)"
    using sde_ok_props[OF ok] unfolding sde_sol_props_iff G_def .
  have Gopen: "open G" using op unfolding sde_open_def G_def by blast
  have coef: "ito_lsde_coeffs G (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"
    using co unfolding G_def by (rule sde_coeffs_ito_lsde)
  have L2: "(\<lambda>_. get\<^bsub>x\<^esub> k) \<in> ito_L2_space M" by (simp add: ito_L2_space_iff)
  have u: "AE \<omega> in M. \<zeta> (get\<^bsub>x\<^esub> k) \<omega> = sde_exit x b \<sigma> H k \<omega> \<and>
      (\<forall>t\<ge>0. ennreal t < \<zeta> (get\<^bsub>x\<^esub> k) \<omega> \<longrightarrow> \<Phi> (get\<^bsub>x\<^esub> k) t \<omega> = sde_path x b \<sigma> H k t \<omega>)"
  proof (rule relative_brownian_motion.ito_lsde_unique[OF relative_brownian_motion_ito_augment Gopen coef L2])
    show "ito_lsde_solution M (ito_augment M F) X G (\<lambda>_. get\<^bsub>x\<^esub> k) (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (\<Phi> (get\<^bsub>x\<^esub> k)) (\<zeta> (get\<^bsub>x\<^esub> k))" using p1 unfolding ito_lsde_props_def by (elim conjE)
    show "ito_lsde_solution M (ito_augment M F) X G (\<lambda>_. get\<^bsub>x\<^esub> k) (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)" using p2 unfolding ito_lsde_props_def by (elim conjE)
  qed
  show ?thesis
    using ae u
  proof eventually_elim
    case (elim \<omega>)
    then show ?case using Hk vwb by (auto dest: spec[of _ "get\<^bsub>x\<^esub> k"])
  qed
qed


text \<open> At its stop time, the run is frozen at its left limit when that exists. \<close>

lemma sde_Y_left:
  assumes ok: "sde_ok x b \<sigma> H k" and fin: "sde_T x b \<sigma> H k \<omega> < \<infinity>" and pos: "0 < sde_T x b \<sigma> H k \<omega>"
    and lim: "((\<lambda>s. sde_Y x b \<sigma> H k s \<omega>) \<longlongrightarrow> l) (at_left (enn2real (sde_T x b \<sigma> H k \<omega>)))"
  shows "sde_Y x b \<sigma> H k (enn2real (sde_T x b \<sigma> H k \<omega>)) \<omega> = l"
proof (cases "sde_regb x b \<sigma> H k")
  case False
  have props: "sde_sol_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (get\<^bsub>x\<^esub> k) (sde_path x b \<sigma> H k) (sde_exit x b \<sigma> H k)" by (rule sde_ok_props[OF ok])
  have "\<forall>w l. sde_exit x b \<sigma> H k w < \<infinity> \<longrightarrow>
      ((\<lambda>t. sde_path x b \<sigma> H k t w) \<longlongrightarrow> l) (at_left (enn2real (sde_exit x b \<sigma> H k w))) \<longrightarrow>
      sde_path x b \<sigma> H k (enn2real (sde_exit x b \<sigma> H k w)) w = l"
    using props unfolding sde_sol_props_def by blast
  then show ?thesis using fin lim by (simp add: sde_not_regb[OF False])
next
  case r: True
  let ?\<Phi> = "fst (sde_pflow x b \<sigma> H)" and ?\<zeta> = "snd (sde_pflow x b \<sigma> H)" and ?p = "put\<^bsub>x\<^esub> k 0" and ?v = "get\<^bsub>x\<^esub> k"
  have g: "sde_good x b \<sigma> H k \<omega>"
    using pos r by (auto simp: sde_T_def split: if_splits)
  have T: "sde_T x b \<sigma> H k \<omega> = ?\<zeta> ?p ?v \<omega>" using r g by (simp add: sde_T_def)
  define z where "z = enn2real (?\<zeta> ?p ?v \<omega>)"
  have zfin: "?\<zeta> ?p ?v \<omega> < \<infinity>" and zpos: "0 < ?\<zeta> ?p ?v \<omega>" using fin pos T by simp_all
  have ez: "ennreal z = ?\<zeta> ?p ?v \<omega>" unfolding z_def using zfin by simp
  have z0: "0 < z" unfolding z_def using zfin zpos by (simp add: enn2real_positive_iff)
  have Yz: "sde_Y x b \<sigma> H k z \<omega> = pflow_left ?\<Phi> ?\<zeta> ?p ?v \<omega>"
    using r g ez by (simp add: sde_Y_def)
  have ev: "eventually (\<lambda>s. sde_Y x b \<sigma> H k s \<omega> = pflow_reg ?\<Phi> ?p ?v s \<omega>) (at_left z)"
  proof -
    have "eventually (\<lambda>s. 0 < s \<and> s < z) (at_left z)"
      using z0 by (auto simp: eventually_at_left intro!: exI[of _ 0])
    then show ?thesis
    proof (rule eventually_mono)
      fix s assume "0 < s \<and> s < z"
      then have "ennreal s < ?\<zeta> ?p ?v \<omega>" using ez by (simp flip: ez add: ennreal_lessI)
      then show "sde_Y x b \<sigma> H k s \<omega> = pflow_reg ?\<Phi> ?p ?v s \<omega>" using r g by (simp add: sde_Y_def)
    qed
  qed
  have lim': "((\<lambda>s. sde_Y x b \<sigma> H k s \<omega>) \<longlongrightarrow> l) (at_left z)" using lim T unfolding z_def by simp
  have "((\<lambda>s. pflow_reg ?\<Phi> ?p ?v s \<omega>) \<longlongrightarrow> l) (at_left z)"
    using tendsto_cong[OF ev] lim' by blast
  then have "pflow_left ?\<Phi> ?\<zeta> ?p ?v \<omega> = l" unfolding z_def by (rule pflow_left_eq[where \<zeta> = ?\<zeta> and p = ?p and x = ?v, OF zpos zfin])
  then show ?thesis using Yz T by (simp add: z_def)
qed

text \<open> For each initial state, the program agrees almost surely with the reference program:
  same stop time and same trajectory. At the stop time both are frozen at the left limit
  when it exists. \<close>

lemma SDE_ae_ref:
  "AE \<omega> in M. SHP_time (SDE_sc x b \<sigma> H) k \<omega> = SHP_time (SDE_ref x b \<sigma> H) k \<omega> \<and>
     (\<forall>t. SHP_process (SDE_sc x b \<sigma> H) k t \<omega> = SHP_process (SDE_ref x b \<sigma> H) k t \<omega>)"
proof (cases "sde_ok x b \<sigma> H k")
  case False
  then show ?thesis by (simp add: SHP_time_SDE SHP_time_SDE_ref SHP_process_SDE SHP_process_SDE_ref)
next
  case ok: True
  let ?Y = "sde_Y x b \<sigma> H k" and ?T = "sde_T x b \<sigma> H k" and ?P = "sde_path x b \<sigma> H k" and ?E = "sde_exit x b \<sigma> H k"
  have props: "sde_sol_props {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))
      (get\<^bsub>x\<^esub> k) ?P ?E" by (rule sde_ok_props[OF ok])
  have pos: "\<And>w. 0 < ?E w" using props unfolding sde_sol_props_def by blast
  have frz: "\<forall>w l. ?E w < \<infinity> \<longrightarrow> ((\<lambda>t. ?P t w) \<longlongrightarrow> l) (at_left (enn2real (?E w))) \<longrightarrow>
      ?P (enn2real (?E w)) w = l"
    using props unfolding sde_sol_props_def by blast
  show ?thesis
    using sde_run_ae_ref[OF ok]
  proof eventually_elim
    case (elim \<omega>)
    then have T: "?T \<omega> = ?E \<omega>" and YP: "\<And>t. 0 \<le> t \<Longrightarrow> ennreal t < ?E \<omega> \<Longrightarrow> ?Y t \<omega> = ?P t \<omega>" by blast+
    have eq: "(if sde_reach ?Y ?T t \<omega> then Some (put\<^bsub>x\<^esub> k (?Y t \<omega>)) else None) =
        (if sde_reach ?P ?E t \<omega> then Some (put\<^bsub>x\<^esub> k (?P t \<omega>)) else None)" for t
    proof (cases "0 \<le> t \<and> ennreal t = ?E \<omega>")
      case False
      then have "sde_reach ?Y ?T t \<omega> \<longleftrightarrow> 0 \<le> t \<and> ennreal t < ?E \<omega>"
        "sde_reach ?P ?E t \<omega> \<longleftrightarrow> 0 \<le> t \<and> ennreal t < ?E \<omega>"
        using T by (auto simp: sde_reach_def)
      then show ?thesis using YP by auto
    next
      case True
      then have t0: "0 \<le> t" and et: "ennreal t = ?E \<omega>" by blast+
      have fin: "?E \<omega> < \<infinity>" using et[symmetric] by simp
      have tz: "enn2real (?E \<omega>) = t" using et[symmetric] t0 by simp
      have tpos: "0 < t" using pos[of \<omega>] et t0 by (cases "t = 0") auto
      have ev: "eventually (\<lambda>s. ?Y s \<omega> = ?P s \<omega>) (at_left t)"
      proof -
        have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
          using tpos by (auto simp: eventually_at_left intro!: exI[of _ 0])
        then show ?thesis
        proof (rule eventually_mono)
          fix s assume "0 < s \<and> s < t"
          then have "ennreal s < ?E \<omega>" using et[symmetric] by (simp add: ennreal_lessI)
          then show "?Y s \<omega> = ?P s \<omega>" using YP \<open>0 < s \<and> s < t\<close> by simp
        qed
      qed
      have cong: "((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> a) (at_left t) \<longleftrightarrow> ((\<lambda>s. ?P s \<omega>) \<longlongrightarrow> a) (at_left t)" for a
        by (rule tendsto_cong[OF ev])
      have rY: "sde_reach ?Y ?T t \<omega> \<longleftrightarrow> ((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> ?Y t \<omega>) (at_left t)"
        using t0 et T by (auto simp: sde_reach_def)
      have rP: "sde_reach ?P ?E t \<omega> \<longleftrightarrow> ((\<lambda>s. ?P s \<omega>) \<longlongrightarrow> ?P t \<omega>) (at_left t)"
        using t0 et by (auto simp: sde_reach_def)
      have Yl: "?Y t \<omega> = l" if "((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> l) (at_left t)" for l
        using sde_Y_left[OF ok, of \<omega> l] that fin pos[of \<omega>] T tz by simp
      have Pl: "?P t \<omega> = l" if "((\<lambda>s. ?P s \<omega>) \<longlongrightarrow> l) (at_left t)" for l
        using frz that fin tz by metis
      show ?thesis
      proof (cases "((\<lambda>s. ?P s \<omega>) \<longlongrightarrow> ?P t \<omega>) (at_left t)")
        case True
        then have "?Y t \<omega> = ?P t \<omega>" using Yl cong by blast
        then show ?thesis using True rY rP cong by simp
      next
        case False
        have "\<not> ((\<lambda>s. ?Y s \<omega>) \<longlongrightarrow> ?Y t \<omega>) (at_left t)"
          using False cong Pl by metis
        then show ?thesis using False rY rP by simp
      qed
    qed
    show ?case using T ok eq by (simp add: SHP_time_SDE SHP_time_SDE_ref SHP_process_SDE SHP_process_SDE_ref)
  qed
qed

end

end

theory SdL_Dense_Fresh_example
  imports SdL_Dense_example SdL_Dense_Fresh_SDE SdL_prob
begin

section \<open> The example on fresh programs \<close>

text \<open> PLAN.md, step 6F.6. The example of @{text SdL_Dense_example} as a fresh program, in the
  skew product of Decision 9: the state is the pair of the program state and the remaining
  outcome, the test and the assignment act on the first component and leave the outcome alone
  (@{const dftest}, @{const dfassign}), and the SDE is the fresh SDE @{text dSDE_fresh}, driven
  by the noise that remains after the prefix. In the old program the SDE reused the noise
  from time 0 (SOUNDNESS.md, entry 17); now the Ville bound is applied to the increments after
  the end of the prefix (@{text dfresh_diff}, SdL_Dense_Fresh_SDE, SOUNDNESS.md, entry 29).

  Statement. It is that of @{text dexample}: the precondition @{text "x\<^sup>2 + y\<^sup>2 \<le> 1/3"} at the
  initial state @{text Z} is kept (Decision 14), and so is the bound @{text "1/3"}. Added:
  @{text "Z \<in> space S"}, which every fresh end implies (@{text dfresh_end_space}). The
  measurability of the SDE data in the state, which @{text dfresh_diff} needs
  (@{const sde_meas}), is derived from measurability of the coordinates @{text x} and
  @{text y} and of @{text "put x"} (the locale assumptions: the state space carries the
  product structure). \<close>

subsection \<open> @{text distr} for the fresh random assignment \<close>

text \<open> The old @{text distr} (SdL_prob) says that the probability of an event about the diamond of
  @{text "x := X \<omega>"} is the integral of its indicator at the assigned state. For the fresh
  random assignment (@{const dfrand_assign}: assign @{term "X (V \<omega>)"} and consume the draw) the
  statement is restated twice. The end modality has the old content, with the continuation
  read at the remaining outcome @{term "\<delta> \<omega>"} (@{text dfend_frand_assign}). The diamond has the extra term
  for the state before the draw (@{text dfdia_frand_assign}, SOUNDNESS.md, entry 25), which is
  why the old statement is false for it (witness there). Both reuse the measure-theoretic core
  @{text prob_indicator_eq} of @{text distr}. \<close>

lemma dfrand_distr_end:
  "\<P>(\<omega> in M. app_sdl (dfend (dfrand_assign V \<delta> l X) f) (Z, \<omega>) () \<in> B \<omega>) =
   \<integral>\<omega>. indicator (B \<omega>) (app_sdl f (put\<^bsub>l\<^esub> Z (X (V \<omega>)), \<delta> \<omega>) ()) \<partial>M"
  by (simp add: dfend_frand_assign prob_indicator_eq)

lemma dfrand_distr:
  "\<P>(\<omega> in M. app_sdl (dfdia (dfrand_assign V \<delta> l X) f) (Z, \<omega>) () \<in> B \<omega>) =
   \<integral>\<omega>. indicator (B \<omega>) (sup (app_sdl f (Z, \<omega>) ()) (app_sdl f (put\<^bsub>l\<^esub> Z (X (V \<omega>)), \<delta> \<omega>) ())) \<partial>M"
  by (simp add: dfdia_frand_assign prob_indicator_eq)

subsection \<open> Measurability of the example data \<close>

text \<open> The distance to the complement of the ball, in closed form: the domain of the example is
  @{text "{u. u\<^sup>2 + c < 10}"}, an interval of radius @{text "sqrt (10 - c)"}. \<close>

lemma example_infdist:
  fixes v c :: real
  shows "infdist v (- {u. u\<^sup>2 + c < 10}) = max 0 (sqrt (10 - c) - \<bar>v\<bar>)"
proof -
  define r where "r = sqrt (10 - c)"
  have S: "- {u. u\<^sup>2 + c < 10} = {u. r \<le> \<bar>u\<bar>}"
  proof (intro set_eqI)
    fix u :: real
    have "\<bar>u\<bar> < r \<longleftrightarrow> sqrt (u\<^sup>2) < sqrt (10 - c)" unfolding r_def by simp
    also have "\<dots> \<longleftrightarrow> u\<^sup>2 < 10 - c" by (rule real_sqrt_less_iff)
    finally have "u\<^sup>2 + c < 10 \<longleftrightarrow> \<bar>u\<bar> < r" by (simp add: less_diff_eq)
    then show "u \<in> - {u. u\<^sup>2 + c < 10} \<longleftrightarrow> u \<in> {u. r \<le> \<bar>u\<bar>}" by (auto simp: not_less)
  qed
  show ?thesis unfolding S r_def[symmetric]
  proof (cases "r \<le> \<bar>v\<bar>")
    case True
    then show "infdist v {u. r \<le> \<bar>u\<bar>} = max 0 (r - \<bar>v\<bar>)" by (simp add: infdist_zero)
  next
    case False
    have r0: "0 < r" using False by (smt (verit) abs_ge_zero)
    define a where "a = (if 0 \<le> v then r else - r)"
    have a: "a \<in> {u. r \<le> \<bar>u\<bar>}" using r0 by (simp add: a_def)
    have "infdist v {u. r \<le> \<bar>u\<bar>} \<le> dist v a"
      by (rule infdist_le[OF a])
    also have "dist v a = r - \<bar>v\<bar>" using False by (auto simp: a_def dist_real_def)
    finally have le: "infdist v {u. r \<le> \<bar>u\<bar>} \<le> r - \<bar>v\<bar>" .
    have ge: "r - \<bar>v\<bar> \<le> infdist v {u. r \<le> \<bar>u\<bar>}"
      unfolding infdist_def using a
      by (auto intro!: cINF_greatest simp: dist_real_def)
    show "infdist v {u. r \<le> \<bar>u\<bar>} = max 0 (r - \<bar>v\<bar>)" using le ge False by simp
  qed
qed

locale SdL_example_fresh = SdL_example_sde + sdl_fresh +
  assumes get_x_meas [measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S"
    and get_y_meas [measurable]: "get\<^bsub>y\<^esub> \<in> borel_measurable S"
    and put_x_meas: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
begin

lemma example_sde_meas: "sde_meas S x (- $x / 2)\<^sub>e ($x)\<^sub>e H"
  unfolding sde_meas_def
proof (intro conjI)
  show "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule put_x_meas)
  show "(- $x / 2)\<^sub>e \<in> borel_measurable S" by (simp add: expr_defs; measurable)
  show "($x)\<^sub>e \<in> borel_measurable S" by (simp add: expr_defs; measurable)
  show "{k \<in> space S. H k} \<in> sets S" by (simp add: expr_defs; measurable)
  show "get\<^bsub>x\<^esub> \<in> borel_measurable S" by (rule get_x_meas)
  have "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) =
      (\<lambda>(k, v). max 0 (sqrt (10 - (get\<^bsub>y\<^esub> k)\<^sup>2) - \<bar>v\<bar>))"
    by (auto simp: fun_eq_iff example_infdist[symmetric])
  then show "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    by (simp add: split_beta'; measurable)
qed

lemma example_phi_meas: "(x\<^sup>2 + y\<^sup>2)\<^sub>e \<in> borel_measurable S"
  by (simp add: expr_defs; measurable)

lemma example_assign_meas: "(\<lambda>k. [x \<leadsto> x/2] k) \<in> S \<rightarrow>\<^sub>M S"
proof -
  have "(\<lambda>k. (k, get\<^bsub>x\<^esub> k / 2)) \<in> S \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel" by measurable
  from measurable_compose[OF this put_x_meas]
  have m: "(\<lambda>k. put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k / 2)) \<in> S \<rightarrow>\<^sub>M S" by (simp add: comp_def split_beta')
  have e: "(\<lambda>k. [x \<leadsto> x/2] k) = (\<lambda>k. put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k / 2))"
    by (rule ext) (simp add: subst_upd_def expr_defs)
  show ?thesis unfolding e by (rule m)
qed

subsection \<open> The program and its bound \<close>

definition "dfSHP_example \<equiv>
  ((dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) ;\<^sub>D dSDE_fresh1 x (- $x / 2)\<^sub>e ($x)\<^sub>e H)"

definition "dfSdL_system \<equiv> dfdia dfSHP_example (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e))"

text \<open> The discrete prefix, as @{text dexample_step}. \<close>

lemma dfexample_step:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3"
  shows "app_sdl (dfdia (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2])
            (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e))) (Z, \<omega>) () \<le> ereal (1 * (1/3))"
proof -
  have H: "(x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e Z" using pre by simp
  show ?thesis
    using H pre zero_le_power2[of "get\<^bsub>x\<^esub> Z"]
    by (simp add: dftest_def dfassign_def dtest_seq dassign SdL_fun.rep_eq subst_app_def usubst_eval
        power_divide)
qed

text \<open> The prefix has a fresh end: it is deterministic and consumes no noise. \<close>

lemma dfexample_fresh_end:
  assumes Z: "Z \<in> space S"
  shows "\<exists>P. dfresh_end P (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) Z"
proof -
  have sp: "k \<in> space S \<Longrightarrow> [x \<leadsto> x/2] k \<in> space S" for k
    using measurable_space[OF example_assign_meas] by blast
  have fa: "dfresh_end (sigma (space M) {}) (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e) Z"
    unfolding dftest_def by (rule dfresh_end_test[OF Z])
  have fb: "\<And>k'. k' \<in> space S \<Longrightarrow> dfresh_end (sigma (space M) {}) (dfassign [x \<leadsto> x/2]) k'"
    by (rule dfresh_end_assign) (simp_all add: sp)
  show ?thesis
    using dfresh_end_seq[OF fa fb dfresh_meas_pos[OF dfresh_meas_assign[OF example_assign_meas]]] by blast
qed

text \<open> The theorem. The precondition and the bound are those of @{text dexample}. \<close>

theorem dfexample:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3" and Z: "Z \<in> space S"
  shows "\<P>(\<omega> in M. app_sdl dfSdL_system (Z, \<omega>) () \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  obtain P where fe: "dfresh_end P (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) Z"
    using dfexample_fresh_end[OF Z] by blast
  have "\<P>(\<omega> in M. ereal 1 \<le> app_sdl (dfdia dfSHP_example (lift_sdl ?f)) (Z, \<omega>) ()) \<le> 1/3"
    unfolding dfSHP_example_def
  proof (rule dfresh_diff[OF _ example_c2 example_sde_meas example_phi_meas _ dexample_generator _ fe])
    show "vwb_lens x" by simp
    show "\<And>s. 0 \<le> (x\<^sup>2 + y\<^sup>2)\<^sub>e s" by simp
    show "0 < (1::real)" by simp
    fix \<omega> assume "\<omega> \<in> space M"
    show "app_sdl (dfdia (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) (lift_sdl ?f)) (Z, \<omega>) ()
        \<le> ereal (1 * (1/3))"
      by (rule dfexample_step[OF pre])
  qed
  then show ?thesis
    unfolding dfSdL_system_def by (simp only: one_ereal_def[symmetric])
qed

text \<open> As for @{text dexample}, the precondition cannot be dropped: from @{text "x = y = 1"} the
  diamond is at least @{text 2} for every outcome. \<close>

lemma dfexample_fails:
  assumes "1 \<le> get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2"
  shows "\<P>(\<omega> in M. app_sdl dfSdL_system (Z, \<omega>) () \<ge> 1) = 1"
proof -
  have "{\<omega> \<in> space M. 1 \<le> app_sdl dfSdL_system (Z, \<omega>) ()} = space M"
  proof (intro equalityI subsetI)
    fix \<omega> assume "\<omega> \<in> space M"
    have "app_sdl (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (Z, \<omega>) () \<le> app_sdl dfSdL_system (Z, \<omega>) ()"
      unfolding dfSdL_system_def by (rule sdl_le_app[OF dfdia_ge])
    moreover have "(1::ereal) \<le> app_sdl (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (Z, \<omega>) ()"
      using assms by (simp add: SdL_fun.rep_eq one_ereal_def)
    ultimately show "\<omega> \<in> {\<omega> \<in> space M. 1 \<le> app_sdl dfSdL_system (Z, \<omega>) ()}"
      using \<open>\<omega> \<in> space M\<close> by (auto dest: order_trans)
  qed auto
  then show ?thesis
    by (simp add: prob_space.prob_space[OF sdl_prob_space])
qed

end

end

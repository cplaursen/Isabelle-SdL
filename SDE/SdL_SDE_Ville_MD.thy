theory SdL_SDE_Ville_MD
  imports SdL_SDE_Measurable_MD
begin

context sdl_multi_brownian
begin

section \<open>Test function, slice continuity and the hit event\<close>

definition sde_test_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> 'v \<Rightarrow> real" where
  "sde_test_md x H \<phi> k v = (if v \<in> closure {u. H (put\<^bsub>x\<^esub> k u)} then \<phi> (put\<^bsub>x\<^esub> k v) else 0)"

lemma sde_c2_md_slice:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>"
  shows "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    and "{u. H (put\<^bsub>x\<^esub> k u)} \<noteq> {} \<Longrightarrow>
      \<exists>D D2. ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v)) D D2"
proof -
  have pp: "put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> k u) v = put\<^bsub>x\<^esub> k v" for u v using x by simp
  have main: "(\<exists>D D2. ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v)) D D2) \<and>
      continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    if ne: "{u. H (put\<^bsub>x\<^esub> k u)} \<noteq> {}"
  proof -
    obtain u where u: "H (put\<^bsub>x\<^esub> k u)" using ne by blast
    show ?thesis using c2[unfolded sde_c2_md_def, rule_format, OF u] by (simp add: pp)
  qed
  show "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    using main by (cases "{u. H (put\<^bsub>x\<^esub> k u)} = {}") auto
  show "{u. H (put\<^bsub>x\<^esub> k u)} \<noteq> {} \<Longrightarrow>
      \<exists>D D2. ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v)) D D2"
    using main by blast
qed

lemma sde_test_md_measurable:
  assumes "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
  shows "sde_test_md x H \<phi> k \<in> borel_measurable borel"
  unfolding sde_test_md_def
  by (rule borel_measurable_continuous_on_if[OF _ assms]) (auto intro: continuous_on_const)

definition sde_hit_md where
  "sde_hit_md x b \<sigma> H \<phi> k c v w \<longleftrightarrow> c \<le> sde_test_md x H \<phi> k v \<or>
     (\<forall>n::nat. sde_cross_md x b \<sigma> H k (sde_test_md x H \<phi> k) (c - 1 / real (Suc n)) v w)"

lemma sde_hit_md_measurable:
  assumes "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M rmb.multi_natural_future)
    (\<lambda>(v, w). sde_hit_md x b \<sigma> H \<phi> k c v w)"
proof -
  note tm = sde_test_md_measurable[OF assms]
  have c: "\<And>n. Measurable.pred (borel \<Otimes>\<^sub>M rmb.multi_natural_future)
      (\<lambda>(v, w). sde_cross_md x b \<sigma> H k (sde_test_md x H \<phi> k) (c - 1 / real (Suc n)) v w)"
    by (rule sde_cross_md_measurable[OF tm])
  have t: "Measurable.pred (borel \<Otimes>\<^sub>M rmb.multi_natural_future) (\<lambda>z. c \<le> sde_test_md x H \<phi> k (fst z))"
    using tm by measurable
  have "Measurable.pred (borel \<Otimes>\<^sub>M rmb.multi_natural_future) (\<lambda>z. c \<le> sde_test_md x H \<phi> k (fst z) \<or>
      (\<forall>n::nat. sde_cross_md x b \<sigma> H k (sde_test_md x H \<phi> k) (c - 1 / real (Suc n)) (fst z) (snd z)))"
    using c by (intro pred_intros_logic t pred_intros_countable(1)) (simp add: case_prod_unfold)
  then show ?thesis unfolding sde_hit_md_def case_prod_unfold .
qed

section \<open>Approximation by rational interior times\<close>

lemma ennreal_between_real:
  assumes "0 \<le> t" "ennreal t < T"
  obtains r where "t < r" "ennreal r < T"
proof -
  obtain m where m: "ennreal t < m" "m < T" using dense[OF assms(2)] by blast
  then have "m < top" using less_le_trans top_greatest by blast
  then have "m \<noteq> \<infinity>" by simp
  then obtain r where r: "m = ennreal r" "0 \<le> r" by (cases m rule: ennreal_cases) auto
  with m show thesis using assms(1) by (intro that[of r]) (auto simp: ennreal_less_iff)
qed

lemma sde_interior_md_cross_approx:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and v :: 'v and w and b and \<sigma> and H and k and c
  assumes x: "vwb_lens x"
    and f: "continuous_on (closure {z. H (put\<^bsub>x\<^esub> k z)}) f"
  defines "u \<equiv> put\<^bsub>x\<^esub> k v"
  assumes t: "0 \<le> t" "ennreal t < sde_T_md x b \<sigma> H u w"
    and gt: "c < f (sde_Y_md x b \<sigma> H u t w)"
  obtains q where "q \<in> \<rat>" "max 0 t < q"
    "ennreal q < sde_T_md x b \<sigma> H u w" "c < f (sde_Y_md x b \<sigma> H u q w)"
proof -
  let ?T = "sde_T_md x b \<sigma> H u w"
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H u s w"
  let ?G = "{z. H (put\<^bsub>x\<^esub> k z)}"
  obtain r where r: "t < r" "ennreal r < ?T" using ennreal_between_real[OF t] .
  have lt: "ennreal s < ?T" if s: "0 \<le> s" "s < r" for s
  proof -
    have "ennreal s < ennreal r" using s t(1) r(1) by (intro ennreal_lessI) auto
    then show ?thesis using r(2) by (rule less_trans)
  qed
  have Yd: "?Y s \<in> ?G" if s: "0 \<le> s" "s < r" for s
    using sde_Y_md_domain[OF s(1) lt[OF s]] x by (simp add: u_def)
  have cY: "continuous_on {0..<r} ?Y"
    by (rule continuous_on_subset[OF sde_Y_md_continuous]) (use lt in auto)
  have "continuous_on {0..<r} (\<lambda>s. f (?Y s))"
  proof (rule continuous_on_compose2[OF f cY])
    show "?Y ` {0..<r} \<subseteq> closure ?G"
    proof
      fix y assume "y \<in> ?Y ` {0..<r}"
      then obtain s where "s \<in> {0..<r}" "y = ?Y s" by blast
      then show "y \<in> closure ?G" using Yd closure_subset[of ?G] by auto
    qed
  qed
  then have "((\<lambda>s. f (?Y s)) \<longlongrightarrow> f (?Y t)) (at t within {0..<r})"
    using t(1) r(1) by (simp add: continuous_on_def)
  from order_tendstoD(1)[OF this gt] have "eventually (\<lambda>s. c < f (?Y s)) (at t within {0..<r})" .
  then obtain d where d: "0 < d" "\<And>s. s \<in> {0..<r} \<Longrightarrow> s \<noteq> t \<Longrightarrow> dist s t < d \<Longrightarrow> c < f (?Y s)"
    by (auto simp: eventually_at)
  have "max 0 t < min r (t + d)" using t(1) r(1) d(1) by simp
  then obtain q where q: "q \<in> \<rat>" "max 0 t < q" "q < min r (t + d)" by (rule Rats_between)
  have "c < f (?Y q)" using d(2)[of q] q t(1) by (simp add: dist_real_def)
  moreover have "ennreal q < ?T" using lt[of q] q t(1) by simp
  ultimately show thesis using that[OF q(1) q(2)] by blast
qed

section \<open>Pathwise inclusion of the diamond event into the hit event\<close>

text \<open>This holds for every outcome: no null set and no good-path hypothesis. It is used
  with a random starting coordinate, which must stay outside every almost-sure statement.\<close>

lemma SDE_md_dia_hit:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and Hv: "H (put\<^bsub>x\<^esub> k v)"
    and le: "ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> k v) w"
  shows "sde_hit_md x b \<sigma> H \<phi> k c v w"
proof -
  define u where "u = put\<^bsub>x\<^esub> k v"
  let ?G = "{z. H (put\<^bsub>x\<^esub> k z)}"
  let ?f = "sde_test_md x H \<phi> k"
  have vG: "v \<in> ?G" using Hv by simp
  have vcl: "v \<in> closure ?G" by (rule closure_subset[THEN subsetD, OF vG])
  have tv: "?f v = \<phi> u" using vcl by (simp add: sde_test_md_def u_def)
  have cl: "continuous_on (closure ?G) ?f"
    by (rule continuous_on_cong[THEN iffD2, OF refl _ sde_c2_md_slice(1)[OF x c2]]) (simp add: sde_test_md_def)
  have f_nn: "\<And>z. 0 \<le> ?f z" using nn by (simp add: sde_test_md_def)
  have pp: "put\<^bsub>x\<^esub> u z = put\<^bsub>x\<^esub> k z" for z using x by (simp add: u_def)
  show ?thesis
  proof (cases "sde_good_md x b \<sigma> H u w")
    case False
    have "{fdia_val (SDE_time x b \<sigma> H) (SdL_fun \<phi>) u t w | t. 0 \<le> t \<and> ereal t \<le> SHP_time (SDE_time x b \<sigma> H) u w}
        = {ereal (\<phi> u)}"
      using SDE_md_stop_zero[OF False] by (auto simp: fdia_val_def SdL_fun.rep_eq)
    then have "(\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) u w = ereal (\<phi> u)"
      by (simp add: fdia_eq_Sup_val)
    with le have "c \<le> \<phi> u" by (simp add: u_def)
    then show ?thesis using tv by (simp add: sde_hit_md_def)
  next
    case good: True
    let ?T = "sde_T_md x b \<sigma> H u w"
    let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H u s w"
    have pos: "0 < ?T" using good by (simp add: sde_T_md_pos)
    have cross: "sde_cross_md x b \<sigma> H k ?f c' v w" if c': "c' < c" for c'
    proof -
      have "ereal c' < (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) u w"
        unfolding u_def by (rule less_le_trans[OF _ le]) (simp add: c')
      then obtain t where t: "0 \<le> t" "ereal t \<le> SHP_time (SDE_time x b \<sigma> H) u w"
        and gt: "ereal c' < fdia_val (SDE_time x b \<sigma> H) (SdL_fun \<phi>) u t w"
        unfolding fdia_eq_Sup_val less_Sup_iff by blast
      show ?thesis
      proof (cases "SHP_process (SDE_time x b \<sigma> H) u t w")
        case None
        then have neg: "c' < 0" using gt by (simp add: fdia_val_def)
        obtain r where r: "0 < r" "ennreal r < ?T" using ennreal_between_real[of 0 ?T] pos by auto
        obtain q where q: "q \<in> \<rat>" "0 < q" "q < r" using Rats_between[of 0 r] r(1) by auto
        have "ennreal q < ?T" using q r by (intro less_trans[OF _ r(2)]) (simp add: ennreal_less_iff)
        moreover have "c' < ?f (?Y q)" using neg f_nn[of "?Y q"] by linarith
        ultimately show ?thesis using q(1,2) by (auto simp: sde_cross_md_def u_def)
      next
        case (Some z)
        then have reach: "sde_reach_md (sde_Y_md x b \<sigma> H u) (sde_T_md x b \<sigma> H u) t w"
          and z: "z = put\<^bsub>x\<^esub> u (?Y t)"
          using good by (auto simp: SHP_process_SDE_md split: if_splits)
        have Ycl: "?Y t \<in> closure ?G" using sde_Y_md_closure[OF good reach] x by (simp add: u_def)
        have gtf: "c' < ?f (?Y t)"
          using gt Some z Ycl by (simp add: fdia_val_def SdL_fun.rep_eq pp sde_test_md_def)
        from reach have "t = 0 \<or> ennreal t < ?T \<or> (ennreal t = ?T \<and> sde_endpoint_md x b \<sigma> H u w)"
          unfolding sde_reach_md_iff by blast
        then show ?thesis
        proof (elim disjE conjE)
          assume "t = 0"
          then have lt: "ennreal t < ?T" using pos by simp
          show ?thesis
            by (rule sde_interior_md_cross_approx[OF x cl t(1) lt[unfolded u_def] gtf[unfolded u_def]])
              (auto simp: sde_cross_md_def u_def)
        next
          assume lt: "ennreal t < ?T"
          show ?thesis
            by (rule sde_interior_md_cross_approx[OF x cl t(1) lt[unfolded u_def] gtf[unfolded u_def]])
              (auto simp: sde_cross_md_def u_def)
        next
          assume et: "ennreal t = ?T" and ep: "sde_endpoint_md x b \<sigma> H u w"
          have tt: "t = enn2real ?T" using t(1) by (simp add: et[symmetric])
          have tp: "0 < t" using pos et t(1) by (cases "t = 0") auto
          have gte: "c' < ?f (sde_Y_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) (enn2real ?T) w)"
            using gtf by (subst (asm) tt) (simp add: u_def)
          have tpe: "0 < enn2real ?T" using tp tt by simp
          show ?thesis
            by (rule sde_endpoint_md_cross_approx[OF x cl ep[unfolded u_def] gte[unfolded u_def] tpe[unfolded u_def]])
              (auto simp: sde_cross_md_def u_def)
        qed
      qed
    qed
    have "\<forall>n::nat. sde_cross_md x b \<sigma> H k ?f (c - 1 / real (Suc n)) v w"
      by (intro allI cross) simp
    then show ?thesis by (simp add: sde_hit_md_def)
  qed
qed

section \<open>Per-start measurability without joint state measurability\<close>

lemma sde_kernel_md_natural_slice:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set" and v0 :: 'v
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)" and p: "p \<in> space P"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "(\<lambda>w. snd K p v0 w) \<in> borel_measurable rmb.multi_natural_future"
    and "Measurable.pred rmb.multi_natural_future (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w)"
    and "Measurable.pred rmb.multi_natural_future
      (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w \<and> pflow_has_left (fst K) (snd K) p v0 w)"
    and "(\<lambda>(t, w). pflow_reg (fst K) p v0 (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M rmb.multi_natural_future)"
    and "(\<lambda>w. pflow_left (fst K) (snd K) p v0 w) \<in> borel_measurable rmb.multi_natural_future"
proof -
  note N = sde_kernel_md_natural_data[where P = P and G = G and b = b and \<sigma> = \<sigma>, OF co, folded K_def]
  let ?A = "rmb.multi_natural_future"
  have l1: "(\<lambda>w. ((p, v0), w)) \<in> ?A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ?A" using p by measurable
  have l2: "(\<lambda>(t, w). ((p, v0), t, w)) \<in> borel \<Otimes>\<^sub>M ?A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A"
    using p by measurable
  show "(\<lambda>w. snd K p v0 w) \<in> borel_measurable ?A" using measurable_compose[OF l1 N(1)] by simp
  show "Measurable.pred ?A (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w)"
    using measurable_compose[OF l1 N(2)] by simp
  show "Measurable.pred ?A (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w \<and> pflow_has_left (fst K) (snd K) p v0 w)"
    using measurable_compose[OF l1 N(3)] by simp
  show "(\<lambda>(t, w). pflow_reg (fst K) p v0 (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M ?A)"
    using measurable_compose[OF l2 N(4)] by (simp add: case_prod_unfold)
  show "(\<lambda>w. pflow_left (fst K) (snd K) p v0 w) \<in> borel_measurable ?A"
    using measurable_compose[OF l1 N(5)] by simp
qed

lemma sde_run_md_measurable_at:
  assumes x: "vwb_lens x" and kS: "k \<in> space S"
  shows good_at: "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w)"
    and time_at: "(\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M"
    and endpoint_at: "Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w)"
    and path_at: "(\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
proof -
  have "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w) \<and>
      (\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M \<and>
      Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w) \<and>
      (\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
  proof (cases "sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case False
    then have n: "\<And>w. \<not> sde_good_md x b \<sigma> H k w" by (auto simp: sde_good_md_def sde_ok_md_def)
    show ?thesis by (simp add: case_prod_unfold n sde_Y_md_def sde_T_md_def sde_endpoint_md_iff)
  next
    case True
    then have co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
    show ?thesis
    proof (cases "sde_meas_md S x b \<sigma> H")
      case m: True
      have sec: "(\<lambda>w. (k, w)) \<in> M \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M" using kS by measurable
      have sec2: "(\<lambda>(t, w). (t, k, w)) \<in> borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M" using kS by measurable
      note R = sde_md_run_measurable[OF m]
      show ?thesis
        using measurable_compose[OF sec R(1)] measurable_compose[OF sec R(2)]
          measurable_compose[OF sec R(3)] measurable_compose[OF sec2 R(4)]
        by (simp add: o_def case_prod_unfold)
    next
      case nm: False
      let ?G = "\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}"
      let ?KC = "sde_kernel_md (count_space UNIV) ?G (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ i v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
      let ?K = "sde_slice_kernel_md x b \<sigma> H k"
      let ?v = "get\<^bsub>x\<^esub> k"
      have ker: "?K = (fst ?KC (), snd ?KC ())"
        using nm by (simp add: sde_slice_kernel_md_def Let_def)
      have eqf: "(\<lambda>_::unit. fst ?K) = fst ?KC" and eqs: "(\<lambda>_::unit. snd ?K) = snd ?KC"
        by (auto simp: ker fun_eq_iff)
      have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs (count_space (UNIV :: unit set)) ?G
          (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
        by (rule sde_slice_param_coeffs_md[OF co op])
      note N = sde_kernel_md_natural_slice[of _ _ _ _ "()" ?v, OF pc _, simplified]
      have id: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M rmb.multi_natural_future"
        by (rule measurable_from_subalg[OF rmb.subalgebra_multi_natural_future]) simp
      have sm: "\<And>f. f \<in> borel_measurable rmb.multi_natural_future \<Longrightarrow> f \<in> borel_measurable M"
        by (rule measurable_from_subalg[OF rmb.subalgebra_multi_natural_future])
      have pm: "\<And>P. Measurable.pred rmb.multi_natural_future P \<Longrightarrow> Measurable.pred M P"
        unfolding pred_def using rmb.subalgebra_multi_natural_future
        by (auto simp: subalgebra_def subset_eq)
      let ?rg = "\<lambda>w. pflow_good ?G (fst ?KC) (snd ?KC) () ?v w"
      have gm: "Measurable.pred M ?rg" by (rule pm) (use N(2) in simp)
      have good: "sde_good_md x b \<sigma> H k w \<longleftrightarrow> H k \<and> ?rg w" for w
        using True x by (simp add: sde_good_md_def sde_ok_md_def eqf eqs)
      have gd[measurable]: "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w)"
        unfolding good using gm by (cases "H k") auto
      have eq: "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow>
          H k \<and> (?rg w \<and> pflow_has_left (fst ?KC) (snd ?KC) () ?v w)" for w
        using good[of w] by (simp add: sde_endpoint_md_iff eqf eqs)
      have gl: "Measurable.pred M (\<lambda>w. ?rg w \<and> pflow_has_left (fst ?KC) (snd ?KC) () ?v w)"
        by (rule pm) (use N(3) in simp)
      have em: "Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w)"
        unfolding eq using gl by (cases "H k") auto
      have zm[measurable]: "(\<lambda>w. snd ?KC () ?v w) \<in> borel_measurable M"
        by (rule sm) (use N(1) in simp)
      have tm: "(\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M"
      proof -
        have "(\<lambda>w. if sde_good_md x b \<sigma> H k w then snd ?KC () ?v w else 0) \<in> borel_measurable M"
          by measurable
        moreover have "(\<lambda>w. sde_T_md x b \<sigma> H k w) =
            (\<lambda>w. if sde_good_md x b \<sigma> H k w then snd ?KC () ?v w else 0)"
          by (auto simp: fun_eq_iff sde_T_md_def ker)
        ultimately show ?thesis by simp
      qed
      have idp: "(\<lambda>z. (fst z, snd z)) \<in> borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M rmb.multi_natural_future"
        by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd id])
      have rm[measurable]: "(\<lambda>z. pflow_reg (fst ?KC) () ?v (max 0 (fst z)) (snd z)) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        using measurable_compose[OF idp N(4)] by (simp add: case_prod_unfold)
      have lm[measurable]: "(\<lambda>w. pflow_left (fst ?KC) (snd ?KC) () ?v w) \<in> borel_measurable M"
        by (rule sm) (use N(5) in simp)
      have gd2[measurable]: "Measurable.pred (borel \<Otimes>\<^sub>M M) (\<lambda>z. sde_good_md x b \<sigma> H k (snd z))"
        by (rule measurable_compose[OF measurable_snd gd])
      have tm2[measurable]: "(\<lambda>z. sde_T_md x b \<sigma> H k (snd z)) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        by (rule measurable_compose[OF measurable_snd tm])
      have lm2[measurable]: "(\<lambda>z. pflow_left (fst ?KC) (snd ?KC) () ?v (snd z)) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        by (rule measurable_compose[OF measurable_snd lm])
      have "(\<lambda>z. if sde_good_md x b \<sigma> H k (snd z) then
          if ennreal (max 0 (fst z)) < sde_T_md x b \<sigma> H k (snd z)
          then pflow_reg (fst ?KC) () ?v (max 0 (fst z)) (snd z)
          else pflow_left (fst ?KC) (snd ?KC) () ?v (snd z)
          else ?v) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)" by measurable
      then have ym: "(\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        by (rule measurable_cong[THEN iffD1, rotated])
          (auto simp: sde_Y_md_def pflow_left_def eqf eqs space_pair_measure case_prod_unfold)
      from gd tm em ym show ?thesis by blast
    qed
  qed
  then show "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w)"
      "(\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M"
      "Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w)"
      "(\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)" by blast+
qed

lemma SDE_md_time_measurable_at:
  assumes x: "vwb_lens x" and kS: "k \<in> space S"
  shows "SHP_time (SDE_time x b \<sigma> H) k \<in> borel_measurable M"
proof -
  have "(\<lambda>w. enn2ereal (sde_T_md x b \<sigma> H k w)) \<in> borel_measurable M"
    using sde_run_md_measurable_at(2)[OF x kS] by measurable
  then show ?thesis by (simp add: SHP_time_SDE_md[abs_def])
qed

lemma SDE_md_process_measurable_at:
  assumes x: "vwb_lens x" and pm: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "(\<lambda>(t, \<omega>). SHP_process (SDE_time x b \<sigma> H) k t \<omega>) \<in> borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof -
  have kS: "k \<in> space S" using measurable_space[OF pm, of "get\<^bsub>x\<^esub> k"] x by simp
  note R = sde_run_md_measurable_at[OF x kS]
  let ?C = "borel \<Otimes>\<^sub>M M"
  let ?w = "snd :: real \<times> 'a \<Rightarrow> 'a"
  let ?Y = "\<lambda>z. sde_Y_md x b \<sigma> H k (max 0 (fst z)) (snd z)"
  let ?R = "\<lambda>z. sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) (fst z) (snd z)"
  let ?g = "\<lambda>z. sde_good_md x b \<sigma> H k (snd z)"
  have gd[measurable]: "Measurable.pred ?C ?g" by (rule measurable_compose[OF measurable_snd R(1)])
  have tm[measurable]: "(\<lambda>z. sde_T_md x b \<sigma> H k (snd z)) \<in> borel_measurable ?C"
    by (rule measurable_compose[OF measurable_snd R(2)])
  have em[measurable]: "Measurable.pred ?C (\<lambda>z. sde_endpoint_md x b \<sigma> H k (snd z))"
    by (rule measurable_compose[OF measurable_snd R(3)])
  have rm[measurable]: "Measurable.pred ?C ?R"
    unfolding sde_reach_md_iff by measurable
  have ym[measurable]: "?Y \<in> borel_measurable ?C" using R(4) by (simp add: case_prod_unfold)
  have putY[measurable]: "(\<lambda>z. put\<^bsub>x\<^esub> k (?Y z)) \<in> ?C \<rightarrow>\<^sub>M S"
    by (rule measurable_compose[OF ym pm])
  have kk: "(\<lambda>z. Some k) \<in> ?C \<rightarrow>\<^sub>M option_measure S" using kS by measurable
  have "(\<lambda>z. if ?g z then (if ?R z then Some (put\<^bsub>x\<^esub> k (?Y z)) else None)
      else if fst z = 0 then Some k else None) \<in> ?C \<rightarrow>\<^sub>M option_measure S"
    using kS by measurable
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated])
      (auto simp: SHP_process_SDE_md sde_reach_md_def case_prod_unfold)
qed

section \<open>Invalid data and the domain before the stop time\<close>

lemma SDE_md_not_ok_fdia:
  "\<not> sde_ok_md x b \<sigma> H k \<Longrightarrow> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> = app_sdl f k \<omega>"
proof -
  assume n: "\<not> sde_ok_md x b \<sigma> H k"
  then have ng: "\<not> sde_good_md x b \<sigma> H k \<omega>" by (simp add: sde_good_md_def)
  have "{fdia_val (SDE_time x b \<sigma> H) f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time (SDE_time x b \<sigma> H) k \<omega>}
      = {app_sdl f k \<omega>}"
    using SDE_md_stop_zero[OF ng] by (auto simp: fdia_val_def zero_ereal_def)
  then show ?thesis unfolding fdia_eq_Sup_val by simp
qed

lemma SDE_md_defined_before_stop:
  assumes "0 \<le> s" "ereal s < SHP_time (SDE_time x b \<sigma> H) k \<omega>"
  shows "SHP_process (SDE_time x b \<sigma> H) k s \<omega> \<noteq> None"
proof (cases "sde_good_md x b \<sigma> H k \<omega>")
  case True
  then show ?thesis using assms
    by (auto simp: SHP_time_SDE_md SHP_process_SDE_md sde_reach_md_def ereal_less_enn2ereal)
next
  case False
  then show ?thesis using assms by (simp add: SDE_md_stop_zero)
qed

section \<open>Ville bounds for vector SDEs\<close>

text \<open>On a fixed slice the measurable hit event bounds the diamond pointwise. For
  admissible coefficients the bound freezes the initial coordinate against the natural
  future algebra; for invalid coefficients or a non-open guard only time zero matters.\<close>

theorem SDE_md_ville_random_integral:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>v w. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) w \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and AH: "\<And>w. w \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R w))"
  shows "\<exists>E\<in>sets M. {w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R w)) w} \<subseteq> E
    \<and> ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (put\<^bsub>x\<^esub> Z (R w))) \<partial>M)"
proof (cases "A = {}")
  case True
  then show ?thesis by (intro bexI[of _ "{}"]) simp_all
next
  case ane: False
  let ?put = "put\<^bsub>x\<^esub> Z"
  let ?G = "{v. H (?put v)}"
  let ?g = "sde_test_md x H \<phi> Z"
  let ?P = "count_space (UNIV :: unit set)"
  define E where "E = {w\<in>space M. w \<in> A \<and> sde_hit_md x b \<sigma> H \<phi> Z c (R w) w}"
  have incl: "{w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (?put (R w)) w} \<subseteq> E"
    unfolding E_def by (auto intro: SDE_md_dia_hit[OF x c2 nn] AH)
  have gm: "?g \<in> borel_measurable borel" by (rule sde_test_md_measurable[OF sde_c2_md_slice(1)[OF x c2]])
  have g: "?g v = \<phi> (?put v)" if "v \<in> ?G" for v
    using closure_subset[THEN subsetD, OF that] by (simp add: sde_test_md_def)
  have gR: "?g (R w) = \<phi> (?put (R w))" if "w \<in> A" for w using AH[OF that] by (simp add: g)
  have eq: "indicator A w * ennreal (max 0 (?g (R w))) = indicator A w * ennreal (\<phi> (?put (R w)))" for w
    by (cases "w \<in> A") (simp_all add: indicator_def gR nn)
  have bound: "E \<in> sets M \<and> ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M)"
  proof (cases "sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case True
    then have co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
    have ne: "?G \<noteq> {}" using AH ane by blast
    have G: "open ?G" using op unfolding sde_open_def by blast
    obtain D D2 where d: "ito_c2_on_md ?G (\<lambda>v. \<phi> (?put v)) D D2"
      using sde_c2_md_slice(2)[OF x c2 ne] by blast
    have g2: "ito_c2_on_md ?G ?g D D2"
      by (rule ito_c2_on_md_cong_open[where f="?g" and g="\<lambda>v. \<phi> (?put v)", OF G, THEN iffD2, OF _ d]) (rule g)
    have gnn: "0 \<le> ?g v" if "v \<in> ?G" for v using that by (simp add: g nn)
    have gg: "ito_generator_md (\<lambda>v. b (?put v)) (\<lambda>i v. \<sigma> (?put v) i) D D2 v \<le> 0"
      if "v \<in> ?G" for v
    proof -
      from that have H: "H (?put v)" by simp
      have L: "app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) (?put v) undefined =
          ereal (ito_generator_md (\<lambda>u. b (?put u)) (\<lambda>i u. \<sigma> (?put u) i) D D2 v)"
        by (simp only: L_md_SdL_fun_slice[OF x op d H])
      show ?thesis using gen[OF H, of undefined, unfolded L] by (simp add: zero_ereal_def)
    qed
    have p: "() \<in> space ?P" by simp
    note V = rmb.ville_natural_kernel_multi_md_random[OF sde_slice_kernel_md_unit(1)[OF x co op] sde_slice_kernel_md_unit(2)[OF x co op] p g2 gm gnn gg c R A]
    show ?thesis using V unfolding E_def sde_hit_md_def sde_cross_md_pflow[OF x co op] eq by blast
  next
    case False
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have sub: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
    have AM: "A \<in> sets M" using A sub unfolding subalgebra_def by blast
    have Rm: "R \<in> borel_measurable M" by (rule measurable_from_subalg[OF sub R])
    have gmR: "(\<lambda>w. ?g (R w)) \<in> borel_measurable M" by (rule measurable_compose[OF Rm gm])
    have n: "\<And>u w. \<not> sde_good_md x b \<sigma> H u w" using False by (auto simp: sde_good_md_def sde_ok_md_def)
    have E: "E = {w\<in>space M. w \<in> A \<and> c \<le> ?g (R w)}"
      by (simp add: E_def sde_hit_md_def sde_cross_md_def sde_T_md_def n)
    have Em: "E \<in> sets M" unfolding E using AM gmR by measurable
    have "ennreal c * emeasure M E = (\<integral>\<^sup>+w. ennreal c * indicator E w \<partial>M)"
      by (rule nn_integral_cmult_indicator[OF Em, symmetric])
    also have "\<dots> \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M)"
      by (rule nn_integral_mono) (auto simp: E gR indicator_def intro: ennreal_leI)
    finally show ?thesis using Em by blast
  qed
  with incl show ?thesis by blast
qed

corollary SDE_md_ville_random_aux:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>v w. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) w \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and AH: "\<And>w. w \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R w))"
    and bnd: "\<And>w. w \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R w)) \<le> B"
  shows "\<exists>E\<in>sets M. {w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R w)) w} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>w. indicator A w * \<phi> (put\<^bsub>x\<^esub> Z (R w)) \<partial>M)"
proof -
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have sub: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
  have AM: "A \<in> sets M" using A sub unfolding subalgebra_def by blast
  have Rm: "R \<in> borel_measurable M" by (rule measurable_from_subalg[OF sub R])
  let ?put = "put\<^bsub>x\<^esub> Z"
  let ?g = "sde_test_md x H \<phi> Z"
  let ?h = "\<lambda>w. indicator A w * \<phi> (?put (R w))"
  have gm: "?g \<in> borel_measurable borel" by (rule sde_test_md_measurable[OF sde_c2_md_slice(1)[OF x c2]])
  have gR: "?g (R w) = \<phi> (?put (R w))" if w: "w \<in> A" for w
    using AH[OF w] closure_subset[of "{v. H (?put v)}"] by (auto simp: sde_test_md_def)
  have hm: "?h \<in> borel_measurable M"
  proof -
    have "(\<lambda>w. indicator A w * ?g (R w)) \<in> borel_measurable M"
      using AM measurable_compose[OF Rm gm] by measurable
    moreover have "(\<lambda>w. indicator A w * ?g (R w)) = ?h"
      by (auto simp: fun_eq_iff indicator_def gR)
    ultimately show ?thesis by simp
  qed
  have hn: "0 \<le> ?h w" for w by (simp add: indicator_def nn)
  have hi: "integrable M ?h"
    by (rule Bochner_Integration.integrable_bound[OF finite_measure.integrable_const[OF fm, of "max 0 B"] hm])
      (intro AE_I2, auto simp: indicator_def nn intro: order_trans[OF bnd] max.cobounded2)
  have I: "(\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M) = ennreal (\<integral>w. ?h w \<partial>M)"
  proof -
    have "indicator A w * ennreal (\<phi> (?put (R w))) = ennreal (?h w)" for w by (simp add: indicator_def)
    then show ?thesis by (simp add: nn_integral_eq_integral[OF hi AE_I2[OF hn]])
  qed
  obtain E where E: "E \<in> sets M"
    "{w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (?put (R w)) w} \<subseteq> E"
    "ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M)"
    using SDE_md_ville_random_integral[OF x c2 c nn gen R A AH] by blast
  have nonneg: "0 \<le> (\<integral>w. ?h w \<partial>M)" by (rule Bochner_Integration.integral_nonneg) (simp add: hn)
  have "c * measure M E \<le> (\<integral>w. ?h w \<partial>M)"
    using E(3) unfolding I
    by (simp only: finite_measure.emeasure_eq_measure[OF fm]
        ennreal_mult'[OF less_imp_le[OF c], symmetric] ennreal_le_iff[OF nonneg])
  then show ?thesis using E(1,2) by blast
qed

corollary SDE_md_ville_all:
  assumes c2: "sde_c2_md x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s w. H s \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) s w \<le> 0"
  shows "\<exists>E\<in>sets M. {w\<in>space M. ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z w} \<subseteq> E
    \<and> c * measure M E \<le> \<phi> Z"
proof -
  have m1: "measure M (space M) = 1"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
  show ?thesis
  proof (cases "vwb_lens x \<and> H Z")
    case True
    then have x: "vwb_lens x" and H: "H Z" by blast+
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have AM: "space M \<in> sets (ito_augment M F 0)" using sets.top[of "ito_augment M F 0"] by (simp add: Aug.space_F)
    have put_get: "put\<^bsub>x\<^esub> Z (get\<^bsub>x\<^esub> Z) = Z" using x by simp
    have R: "(\<lambda>_. get\<^bsub>x\<^esub> Z) \<in> borel_measurable (ito_augment M F 0)" by measurable
    have AH: "H (put\<^bsub>x\<^esub> Z ((\<lambda>_. get\<^bsub>x\<^esub> Z) w))" if "w \<in> space M" for w by (simp add: put_get H)
    have bnd: "\<phi> (put\<^bsub>x\<^esub> Z ((\<lambda>_. get\<^bsub>x\<^esub> Z) w)) \<le> \<phi> Z" if "w \<in> space M" for w by (simp add: put_get)
    show ?thesis using SDE_md_ville_random_aux[OF x c2 c nn gen R AM AH bnd] by (simp add: put_get m1)
  next
    case False
    let ?E = "{w\<in>space M. ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z w}"
    have E: "?E = (if c \<le> \<phi> Z then space M else {})"
      using False by (simp add: SDE_md_not_ok_fdia sde_ok_md_def SdL_fun.rep_eq)
    show ?thesis by (intro bexI[of _ ?E]) (simp_all add: E m1 nn)
  qed
qed

lemma SDE_md_ville_at:
  assumes c2: "sde_c2_md x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s w. H s \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) s w \<le> 0"
  shows "ville_at (SDE_time x b \<sigma> H) \<phi> Z"
  unfolding ville_at_def by (intro allI impI SDE_md_ville_all[OF c2 _ nn gen])

lemma SDE_md_ville_random:
  assumes c2: "sde_c2_md x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s w. H s \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) s w \<le> 0"
  shows "ville_random (SDE_time x b \<sigma> H) x \<phi> Z"
  unfolding ville_random_def
proof (intro allI impI)
  fix c B :: real and A R
  assume c: "0 < c" and B0: "0 \<le> B" and Bc: "B < c"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and bnd: "\<forall>w\<in>A. \<phi> (put\<^bsub>x\<^esub> Z (R w)) \<le> B"
  let ?put = "put\<^bsub>x\<^esub> Z"
  let ?dia = "\<lambda>w. (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (?put (R w)) w"
  let ?E = "{w\<in>space M. w \<in> A \<and> ereal c \<le> ?dia w}"
  have ok: "sde_ok_md x b \<sigma> H (?put (R w))" if "w \<in> ?E" for w
  proof (rule ccontr)
    assume n: "\<not> sde_ok_md x b \<sigma> H (?put (R w))"
    from that bnd Bc show False by (auto simp: SDE_md_not_ok_fdia[OF n] SdL_fun.rep_eq)
  qed
  show "\<exists>E\<in>sets M. ?E \<subseteq> E \<and> c * measure M E \<le> B * measure M A"
  proof (cases "vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case False
    then have "?E = {}" using ok unfolding sde_ok_md_def by blast
    then show ?thesis by (intro bexI[of _ "{}"]) (simp_all add: B0)
  next
    case True
    then have x: "vwb_lens x" and op: "sde_open x H" by blast+
    let ?G = "{v. H (?put v)}"
    define AH where "AH = {w\<in>A. R w \<in> ?G}"
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have sub: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
    have G: "?G \<in> sets borel" using op by (auto simp: sde_open_def intro: borel_open)
    have AH: "AH \<in> sets (ito_augment M F 0)"
    proof -
      have "AH = A \<inter> (R -` ?G \<inter> space (ito_augment M F 0))"
        using sets.sets_into_space[OF A] unfolding AH_def by blast
      then show ?thesis using A measurable_sets[OF R G] by simp
    qed
    have AM: "A \<in> sets M" and AHM: "AH \<in> sets M" using A AH sub unfolding subalgebra_def by blast+
    have dom: "H (?put (R w))" and bd: "\<phi> (?put (R w)) \<le> B" if "w \<in> AH" for w
      using that bnd by (auto simp: AH_def)
    obtain E where E: "E \<in> sets M" "{w\<in>space M. w \<in> AH \<and> ereal c \<le> ?dia w} \<subseteq> E"
      "c * measure M E \<le> (\<integral>w. indicator AH w * \<phi> (?put (R w)) \<partial>M)"
      using SDE_md_ville_random_aux[OF x c2 c nn gen R AH dom bd] by blast
    have incl: "?E \<subseteq> E" using ok E(2) unfolding sde_ok_md_def AH_def by blast
    have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
    have int: "integrable M (\<lambda>w. B * indicator AH w)"
      by (rule integrable_real_mult_indicator[OF AHM finite_measure.integrable_const[OF fm]])
    have "(\<integral>w. indicator AH w * \<phi> (?put (R w)) \<partial>M) \<le> B * measure M A"
    proof (cases "integrable M (\<lambda>w. indicator AH w * \<phi> (?put (R w)))")
      case True
      have "(\<integral>w. indicator AH w * \<phi> (?put (R w)) \<partial>M) \<le> (\<integral>w. B * indicator AH w \<partial>M)"
        by (rule integral_mono[OF True int]) (auto simp: indicator_def bd)
      also have "\<dots> = B * measure M AH" using AHM by simp
      also have "\<dots> \<le> B * measure M A"
        by (intro mult_left_mono[OF _ B0] finite_measure.finite_measure_mono[OF fm _ AM]) (auto simp: AH_def)
      finally show ?thesis .
    next
      case False
      then show ?thesis by (simp add: B0 not_integrable_integral_eq)
    qed
    with incl E(1,3) show ?thesis by (intro bexI[of _ E]) auto
  qed
qed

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

end


context sdl_brownian
begin

section \<open>Test function, slice continuity and the hit event\<close>

definition sde_test_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> 'v \<Rightarrow> real" where
  "sde_test_md x H \<phi> k v = (if v \<in> closure {u. H (put\<^bsub>x\<^esub> k u)} then \<phi> (put\<^bsub>x\<^esub> k v) else 0)"

lemma sde_c2_md_slice:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>"
  shows "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    and "{u. H (put\<^bsub>x\<^esub> k u)} \<noteq> {} \<Longrightarrow>
      \<exists>D D2. ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v)) D D2"
proof -
  have pp: "put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> k u) v = put\<^bsub>x\<^esub> k v" for u v using x by simp
  have main: "(\<exists>D D2. ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v)) D D2) \<and>
      continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    if ne: "{u. H (put\<^bsub>x\<^esub> k u)} \<noteq> {}"
  proof -
    obtain u where u: "H (put\<^bsub>x\<^esub> k u)" using ne by blast
    show ?thesis using c2[unfolded sde_c2_md_def, rule_format, OF u] by (simp add: pp)
  qed
  show "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    using main by (cases "{u. H (put\<^bsub>x\<^esub> k u)} = {}") auto
  show "{u. H (put\<^bsub>x\<^esub> k u)} \<noteq> {} \<Longrightarrow>
      \<exists>D D2. ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v)) D D2"
    using main by blast
qed

lemma sde_test_md_measurable:
  assumes "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
  shows "sde_test_md x H \<phi> k \<in> borel_measurable borel"
  unfolding sde_test_md_def
  by (rule borel_measurable_continuous_on_if[OF _ assms]) (auto intro: continuous_on_const)

lemma sde_unit_column:
  "(\<lambda>(i::unit) u. \<sigma> (put\<^bsub>x\<^esub> Z u) i) = (\<lambda>_ u. \<sigma> (put\<^bsub>x\<^esub> Z u) ())"
  by (intro ext) simp

definition sde_hit_md where
  "sde_hit_md x b \<sigma> H \<phi> k c v w \<longleftrightarrow> c \<le> sde_test_md x H \<phi> k v \<or>
     (\<forall>n::nat. sde_cross_md x b \<sigma> H k (sde_test_md x H \<phi> k) (c - 1 / real (Suc n)) v w)"

lemma sde_hit_md_measurable:
  assumes "continuous_on (closure {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M ito_natural_future)
    (\<lambda>(v, w). sde_hit_md x b \<sigma> H \<phi> k c v w)"
proof -
  note tm = sde_test_md_measurable[OF assms]
  have c: "\<And>n. Measurable.pred (borel \<Otimes>\<^sub>M ito_natural_future)
      (\<lambda>(v, w). sde_cross_md x b \<sigma> H k (sde_test_md x H \<phi> k) (c - 1 / real (Suc n)) v w)"
    by (rule sde_cross_md_measurable[OF tm])
  have t: "Measurable.pred (borel \<Otimes>\<^sub>M ito_natural_future) (\<lambda>z. c \<le> sde_test_md x H \<phi> k (fst z))"
    using tm by measurable
  have "Measurable.pred (borel \<Otimes>\<^sub>M ito_natural_future) (\<lambda>z. c \<le> sde_test_md x H \<phi> k (fst z) \<or>
      (\<forall>n::nat. sde_cross_md x b \<sigma> H k (sde_test_md x H \<phi> k) (c - 1 / real (Suc n)) (fst z) (snd z)))"
    using c by (intro pred_intros_logic t pred_intros_countable(1)) (simp add: case_prod_unfold)
  then show ?thesis unfolding sde_hit_md_def case_prod_unfold .
qed

section \<open>Approximation by rational interior times\<close>

lemma ennreal_between_real:
  assumes "0 \<le> t" "ennreal t < T"
  obtains r where "t < r" "ennreal r < T"
proof -
  obtain m where m: "ennreal t < m" "m < T" using dense[OF assms(2)] by blast
  then have "m < top" using less_le_trans top_greatest by blast
  then have "m \<noteq> \<infinity>" by simp
  then obtain r where r: "m = ennreal r" "0 \<le> r" by (cases m rule: ennreal_cases) auto
  with m show thesis using assms(1) by (intro that[of r]) (auto simp: ennreal_less_iff)
qed

lemma sde_interior_md_cross_approx:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and v :: 'v and w and b and \<sigma> and H and k and c
  assumes x: "vwb_lens x"
    and f: "continuous_on (closure {z. H (put\<^bsub>x\<^esub> k z)}) f"
  defines "u \<equiv> put\<^bsub>x\<^esub> k v"
  assumes t: "0 \<le> t" "ennreal t < sde_T_md x b \<sigma> H u w"
    and gt: "c < f (sde_Y_md x b \<sigma> H u t w)"
  obtains q where "q \<in> \<rat>" "max 0 t < q"
    "ennreal q < sde_T_md x b \<sigma> H u w" "c < f (sde_Y_md x b \<sigma> H u q w)"
proof -
  let ?T = "sde_T_md x b \<sigma> H u w"
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H u s w"
  let ?G = "{z. H (put\<^bsub>x\<^esub> k z)}"
  obtain r where r: "t < r" "ennreal r < ?T" using ennreal_between_real[OF t] .
  have lt: "ennreal s < ?T" if s: "0 \<le> s" "s < r" for s
  proof -
    have "ennreal s < ennreal r" using s t(1) r(1) by (intro ennreal_lessI) auto
    then show ?thesis using r(2) by (rule less_trans)
  qed
  have Yd: "?Y s \<in> ?G" if s: "0 \<le> s" "s < r" for s
    using sde_Y_md_domain[OF s(1) lt[OF s]] x by (simp add: u_def)
  have cY: "continuous_on {0..<r} ?Y"
    by (rule continuous_on_subset[OF sde_Y_md_continuous]) (use lt in auto)
  have "continuous_on {0..<r} (\<lambda>s. f (?Y s))"
  proof (rule continuous_on_compose2[OF f cY])
    show "?Y ` {0..<r} \<subseteq> closure ?G"
    proof
      fix y assume "y \<in> ?Y ` {0..<r}"
      then obtain s where "s \<in> {0..<r}" "y = ?Y s" by blast
      then show "y \<in> closure ?G" using Yd closure_subset[of ?G] by auto
    qed
  qed
  then have "((\<lambda>s. f (?Y s)) \<longlongrightarrow> f (?Y t)) (at t within {0..<r})"
    using t(1) r(1) by (simp add: continuous_on_def)
  from order_tendstoD(1)[OF this gt] have "eventually (\<lambda>s. c < f (?Y s)) (at t within {0..<r})" .
  then obtain d where d: "0 < d" "\<And>s. s \<in> {0..<r} \<Longrightarrow> s \<noteq> t \<Longrightarrow> dist s t < d \<Longrightarrow> c < f (?Y s)"
    by (auto simp: eventually_at)
  have "max 0 t < min r (t + d)" using t(1) r(1) d(1) by simp
  then obtain q where q: "q \<in> \<rat>" "max 0 t < q" "q < min r (t + d)" by (rule Rats_between)
  have "c < f (?Y q)" using d(2)[of q] q t(1) by (simp add: dist_real_def)
  moreover have "ennreal q < ?T" using lt[of q] q t(1) by simp
  ultimately show thesis using that[OF q(1) q(2)] by blast
qed

section \<open>Pathwise inclusion of the diamond event into the hit event\<close>

text \<open>This holds for every outcome: no null set and no good-path hypothesis. It is used
  with a random starting coordinate, which must stay outside every almost-sure statement.\<close>

lemma SDE_md_dia_hit:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and Hv: "H (put\<^bsub>x\<^esub> k v)"
    and le: "ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> k v) w"
  shows "sde_hit_md x b \<sigma> H \<phi> k c v w"
proof -
  define u where "u = put\<^bsub>x\<^esub> k v"
  let ?G = "{z. H (put\<^bsub>x\<^esub> k z)}"
  let ?f = "sde_test_md x H \<phi> k"
  have vG: "v \<in> ?G" using Hv by simp
  have vcl: "v \<in> closure ?G" by (rule closure_subset[THEN subsetD, OF vG])
  have tv: "?f v = \<phi> u" using vcl by (simp add: sde_test_md_def u_def)
  have cl: "continuous_on (closure ?G) ?f"
    by (rule continuous_on_cong[THEN iffD2, OF refl _ sde_c2_md_slice(1)[OF x c2]]) (simp add: sde_test_md_def)
  have f_nn: "\<And>z. 0 \<le> ?f z" using nn by (simp add: sde_test_md_def)
  have pp: "put\<^bsub>x\<^esub> u z = put\<^bsub>x\<^esub> k z" for z using x by (simp add: u_def)
  show ?thesis
  proof (cases "sde_good_md x b \<sigma> H u w")
    case False
    have "{fdia_val (SDE_time x b \<sigma> H) (SdL_fun \<phi>) u t w | t. 0 \<le> t \<and> ereal t \<le> SHP_time (SDE_time x b \<sigma> H) u w}
        = {ereal (\<phi> u)}"
      using SDE_md_stop_zero[OF False] by (auto simp: fdia_val_def SdL_fun.rep_eq)
    then have "(\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) u w = ereal (\<phi> u)"
      by (simp add: fdia_eq_Sup_val)
    with le have "c \<le> \<phi> u" by (simp add: u_def)
    then show ?thesis using tv by (simp add: sde_hit_md_def)
  next
    case good: True
    let ?T = "sde_T_md x b \<sigma> H u w"
    let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H u s w"
    have pos: "0 < ?T" using good by (simp add: sde_T_md_pos)
    have cross: "sde_cross_md x b \<sigma> H k ?f c' v w" if c': "c' < c" for c'
    proof -
      have "ereal c' < (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) u w"
        unfolding u_def by (rule less_le_trans[OF _ le]) (simp add: c')
      then obtain t where t: "0 \<le> t" "ereal t \<le> SHP_time (SDE_time x b \<sigma> H) u w"
        and gt: "ereal c' < fdia_val (SDE_time x b \<sigma> H) (SdL_fun \<phi>) u t w"
        unfolding fdia_eq_Sup_val less_Sup_iff by blast
      show ?thesis
      proof (cases "SHP_process (SDE_time x b \<sigma> H) u t w")
        case None
        then have neg: "c' < 0" using gt by (simp add: fdia_val_def)
        obtain r where r: "0 < r" "ennreal r < ?T" using ennreal_between_real[of 0 ?T] pos by auto
        obtain q where q: "q \<in> \<rat>" "0 < q" "q < r" using Rats_between[of 0 r] r(1) by auto
        have "ennreal q < ?T" using q r by (intro less_trans[OF _ r(2)]) (simp add: ennreal_less_iff)
        moreover have "c' < ?f (?Y q)" using neg f_nn[of "?Y q"] by linarith
        ultimately show ?thesis using q(1,2) by (auto simp: sde_cross_md_def u_def)
      next
        case (Some z)
        then have reach: "sde_reach_md (sde_Y_md x b \<sigma> H u) (sde_T_md x b \<sigma> H u) t w"
          and z: "z = put\<^bsub>x\<^esub> u (?Y t)"
          using good by (auto simp: SHP_process_SDE_md split: if_splits)
        have Ycl: "?Y t \<in> closure ?G" using sde_Y_md_closure[OF good reach] x by (simp add: u_def)
        have gtf: "c' < ?f (?Y t)"
          using gt Some z Ycl by (simp add: fdia_val_def SdL_fun.rep_eq pp sde_test_md_def)
        from reach have "t = 0 \<or> ennreal t < ?T \<or> (ennreal t = ?T \<and> sde_endpoint_md x b \<sigma> H u w)"
          unfolding sde_reach_md_iff by blast
        then show ?thesis
        proof (elim disjE conjE)
          assume "t = 0"
          then have lt: "ennreal t < ?T" using pos by simp
          show ?thesis
            by (rule sde_interior_md_cross_approx[OF x cl t(1) lt[unfolded u_def] gtf[unfolded u_def]])
              (auto simp: sde_cross_md_def u_def)
        next
          assume lt: "ennreal t < ?T"
          show ?thesis
            by (rule sde_interior_md_cross_approx[OF x cl t(1) lt[unfolded u_def] gtf[unfolded u_def]])
              (auto simp: sde_cross_md_def u_def)
        next
          assume et: "ennreal t = ?T" and ep: "sde_endpoint_md x b \<sigma> H u w"
          have tt: "t = enn2real ?T" using t(1) by (simp add: et[symmetric])
          have tp: "0 < t" using pos et t(1) by (cases "t = 0") auto
          have gte: "c' < ?f (sde_Y_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) (enn2real ?T) w)"
            using gtf by (subst (asm) tt) (simp add: u_def)
          have tpe: "0 < enn2real ?T" using tp tt by simp
          show ?thesis
            by (rule sde_endpoint_md_cross_approx[OF x cl ep[unfolded u_def] gte[unfolded u_def] tpe[unfolded u_def]])
              (auto simp: sde_cross_md_def u_def)
        qed
      qed
    qed
    have "\<forall>n::nat. sde_cross_md x b \<sigma> H k ?f (c - 1 / real (Suc n)) v w"
      by (intro allI cross) simp
    then show ?thesis by (simp add: sde_hit_md_def)
  qed
qed

section \<open>Per-start measurability without joint state measurability\<close>

lemma sde_kernel_md_natural_slice:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set" and v0 :: 'v
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>" and p: "p \<in> space P"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "(\<lambda>w. snd K p v0 w) \<in> borel_measurable ito_natural_future"
    and "Measurable.pred ito_natural_future (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w)"
    and "Measurable.pred ito_natural_future
      (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w \<and> pflow_has_left (fst K) (snd K) p v0 w)"
    and "(\<lambda>(t, w). pflow_reg (fst K) p v0 (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M ito_natural_future)"
    and "(\<lambda>w. pflow_left (fst K) (snd K) p v0 w) \<in> borel_measurable ito_natural_future"
proof -
  note N = sde_kernel_md_natural_data[OF co, folded K_def]
  let ?A = "ito_natural_future"
  have l1: "(\<lambda>w. ((p, v0), w)) \<in> ?A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ?A" using p by measurable
  have l2: "(\<lambda>(t, w). ((p, v0), t, w)) \<in> borel \<Otimes>\<^sub>M ?A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A"
    using p by measurable
  show "(\<lambda>w. snd K p v0 w) \<in> borel_measurable ?A" using measurable_compose[OF l1 N(1)] by simp
  show "Measurable.pred ?A (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w)"
    using measurable_compose[OF l1 N(2)] by simp
  show "Measurable.pred ?A (\<lambda>w. pflow_good G (fst K) (snd K) p v0 w \<and> pflow_has_left (fst K) (snd K) p v0 w)"
    using measurable_compose[OF l1 N(3)] by simp
  show "(\<lambda>(t, w). pflow_reg (fst K) p v0 (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M ?A)"
    using measurable_compose[OF l2 N(4)] by (simp add: case_prod_unfold)
  show "(\<lambda>w. pflow_left (fst K) (snd K) p v0 w) \<in> borel_measurable ?A"
    using measurable_compose[OF l1 N(5)] by simp
qed

lemma sde_run_md_measurable_at:
  assumes x: "vwb_lens x" and kS: "k \<in> space S"
  shows good_at: "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w)"
    and time_at: "(\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M"
    and endpoint_at: "Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w)"
    and path_at: "(\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
proof -
  have "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w) \<and>
      (\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M \<and>
      Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w) \<and>
      (\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
  proof (cases "sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case False
    then have n: "\<And>w. \<not> sde_good_md x b \<sigma> H k w" by (auto simp: sde_good_md_def sde_ok_md_def)
    show ?thesis by (simp add: case_prod_unfold n sde_Y_md_def sde_T_md_def sde_endpoint_md_iff)
  next
    case True
    then have co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
    show ?thesis
    proof (cases "sde_meas_md S x b \<sigma> H")
      case m: True
      have sec: "(\<lambda>w. (k, w)) \<in> M \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M" using kS by measurable
      have sec2: "(\<lambda>(t, w). (t, k, w)) \<in> borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M" using kS by measurable
      note R = sde_md_run_measurable[OF m]
      show ?thesis
        using measurable_compose[OF sec R(1)] measurable_compose[OF sec R(2)]
          measurable_compose[OF sec R(3)] measurable_compose[OF sec2 R(4)]
        by (simp add: o_def case_prod_unfold)
    next
      case nm: False
      let ?G = "\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)}"
      let ?KC = "sde_kernel_md (count_space UNIV) ?G (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) ())"
      let ?K = "sde_slice_kernel_md x b \<sigma> H k"
      let ?v = "get\<^bsub>x\<^esub> k"
      have ker: "?K = (fst ?KC (), snd ?KC ())"
        using nm by (simp add: sde_slice_kernel_md_def Let_def)
      have eqf: "(\<lambda>_::unit. fst ?K) = fst ?KC" and eqs: "(\<lambda>_::unit. snd ?K) = snd ?KC"
        by (auto simp: ker fun_eq_iff)
      note N = sde_kernel_md_natural_slice[OF sde_slice_param_coeffs_md[OF co op, of k] _, of "()" ?v, simplified]
      have id: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M ito_natural_future"
        by (rule measurable_from_subalg[OF subalgebra_ito_natural_future]) simp
      have sm: "\<And>f. f \<in> borel_measurable ito_natural_future \<Longrightarrow> f \<in> borel_measurable M"
        by (rule measurable_from_subalg[OF subalgebra_ito_natural_future])
      have pm: "\<And>P. Measurable.pred ito_natural_future P \<Longrightarrow> Measurable.pred M P"
        unfolding pred_def using subalgebra_ito_natural_future
        by (auto simp: subalgebra_def subset_eq)
      let ?rg = "\<lambda>w. pflow_good ?G (fst ?KC) (snd ?KC) () ?v w"
      have gm: "Measurable.pred M ?rg" by (rule pm) (use N(2) in simp)
      have good: "sde_good_md x b \<sigma> H k w \<longleftrightarrow> H k \<and> ?rg w" for w
        using True x by (simp add: sde_good_md_def sde_ok_md_def eqf eqs)
      have gd[measurable]: "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w)"
        unfolding good using gm by (cases "H k") auto
      have eq: "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow>
          H k \<and> (?rg w \<and> pflow_has_left (fst ?KC) (snd ?KC) () ?v w)" for w
        using good[of w] by (simp add: sde_endpoint_md_iff eqf eqs)
      have gl: "Measurable.pred M (\<lambda>w. ?rg w \<and> pflow_has_left (fst ?KC) (snd ?KC) () ?v w)"
        by (rule pm) (use N(3) in simp)
      have em: "Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w)"
        unfolding eq using gl by (cases "H k") auto
      have zm[measurable]: "(\<lambda>w. snd ?KC () ?v w) \<in> borel_measurable M"
        by (rule sm) (use N(1) in simp)
      have tm: "(\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M"
      proof -
        have "(\<lambda>w. if sde_good_md x b \<sigma> H k w then snd ?KC () ?v w else 0) \<in> borel_measurable M"
          by measurable
        moreover have "(\<lambda>w. sde_T_md x b \<sigma> H k w) =
            (\<lambda>w. if sde_good_md x b \<sigma> H k w then snd ?KC () ?v w else 0)"
          by (auto simp: fun_eq_iff sde_T_md_def ker)
        ultimately show ?thesis by simp
      qed
      have idp: "(\<lambda>z. (fst z, snd z)) \<in> borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M ito_natural_future"
        by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd id])
      have rm[measurable]: "(\<lambda>z. pflow_reg (fst ?KC) () ?v (max 0 (fst z)) (snd z)) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        using measurable_compose[OF idp N(4)] by (simp add: case_prod_unfold)
      have lm[measurable]: "(\<lambda>w. pflow_left (fst ?KC) (snd ?KC) () ?v w) \<in> borel_measurable M"
        by (rule sm) (use N(5) in simp)
      have gd2[measurable]: "Measurable.pred (borel \<Otimes>\<^sub>M M) (\<lambda>z. sde_good_md x b \<sigma> H k (snd z))"
        by (rule measurable_compose[OF measurable_snd gd])
      have tm2[measurable]: "(\<lambda>z. sde_T_md x b \<sigma> H k (snd z)) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        by (rule measurable_compose[OF measurable_snd tm])
      have lm2[measurable]: "(\<lambda>z. pflow_left (fst ?KC) (snd ?KC) () ?v (snd z)) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        by (rule measurable_compose[OF measurable_snd lm])
      have "(\<lambda>z. if sde_good_md x b \<sigma> H k (snd z) then
          if ennreal (max 0 (fst z)) < sde_T_md x b \<sigma> H k (snd z)
          then pflow_reg (fst ?KC) () ?v (max 0 (fst z)) (snd z)
          else pflow_left (fst ?KC) (snd ?KC) () ?v (snd z)
          else ?v) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)" by measurable
      then have ym: "(\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)"
        by (rule measurable_cong[THEN iffD1, rotated])
          (auto simp: sde_Y_md_def pflow_left_def eqf eqs space_pair_measure case_prod_unfold)
      from gd tm em ym show ?thesis by blast
    qed
  qed
  then show "Measurable.pred M (\<lambda>w. sde_good_md x b \<sigma> H k w)"
      "(\<lambda>w. sde_T_md x b \<sigma> H k w) \<in> borel_measurable M"
      "Measurable.pred M (\<lambda>w. sde_endpoint_md x b \<sigma> H k w)"
      "(\<lambda>(t, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M M)" by blast+
qed

lemma SDE_md_time_measurable_at:
  assumes x: "vwb_lens x" and kS: "k \<in> space S"
  shows "SHP_time (SDE_time x b \<sigma> H) k \<in> borel_measurable M"
proof -
  have "(\<lambda>w. enn2ereal (sde_T_md x b \<sigma> H k w)) \<in> borel_measurable M"
    using sde_run_md_measurable_at(2)[OF x kS] by measurable
  then show ?thesis by (simp add: SHP_time_SDE_md[abs_def])
qed

lemma SDE_md_process_measurable_at:
  assumes x: "vwb_lens x" and pm: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "(\<lambda>(t, \<omega>). SHP_process (SDE_time x b \<sigma> H) k t \<omega>) \<in> borel \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof -
  have kS: "k \<in> space S" using measurable_space[OF pm, of "get\<^bsub>x\<^esub> k"] x by simp
  note R = sde_run_md_measurable_at[OF x kS]
  let ?C = "borel \<Otimes>\<^sub>M M"
  let ?w = "snd :: real \<times> 'a \<Rightarrow> 'a"
  let ?Y = "\<lambda>z. sde_Y_md x b \<sigma> H k (max 0 (fst z)) (snd z)"
  let ?R = "\<lambda>z. sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) (fst z) (snd z)"
  let ?g = "\<lambda>z. sde_good_md x b \<sigma> H k (snd z)"
  have gd[measurable]: "Measurable.pred ?C ?g" by (rule measurable_compose[OF measurable_snd R(1)])
  have tm[measurable]: "(\<lambda>z. sde_T_md x b \<sigma> H k (snd z)) \<in> borel_measurable ?C"
    by (rule measurable_compose[OF measurable_snd R(2)])
  have em[measurable]: "Measurable.pred ?C (\<lambda>z. sde_endpoint_md x b \<sigma> H k (snd z))"
    by (rule measurable_compose[OF measurable_snd R(3)])
  have rm[measurable]: "Measurable.pred ?C ?R"
    unfolding sde_reach_md_iff by measurable
  have ym[measurable]: "?Y \<in> borel_measurable ?C" using R(4) by (simp add: case_prod_unfold)
  have putY[measurable]: "(\<lambda>z. put\<^bsub>x\<^esub> k (?Y z)) \<in> ?C \<rightarrow>\<^sub>M S"
    by (rule measurable_compose[OF ym pm])
  have kk: "(\<lambda>z. Some k) \<in> ?C \<rightarrow>\<^sub>M option_measure S" using kS by measurable
  have "(\<lambda>z. if ?g z then (if ?R z then Some (put\<^bsub>x\<^esub> k (?Y z)) else None)
      else if fst z = 0 then Some k else None) \<in> ?C \<rightarrow>\<^sub>M option_measure S"
    using kS by measurable
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated])
      (auto simp: SHP_process_SDE_md sde_reach_md_def case_prod_unfold)
qed

section \<open>Invalid data and the domain before the stop time\<close>

lemma SDE_md_not_ok_fdia:
  "\<not> sde_ok_md x b \<sigma> H k \<Longrightarrow> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> = app_sdl f k \<omega>"
proof -
  assume n: "\<not> sde_ok_md x b \<sigma> H k"
  then have ng: "\<not> sde_good_md x b \<sigma> H k \<omega>" by (simp add: sde_good_md_def)
  have "{fdia_val (SDE_time x b \<sigma> H) f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time (SDE_time x b \<sigma> H) k \<omega>}
      = {app_sdl f k \<omega>}"
    using SDE_md_stop_zero[OF ng] by (auto simp: fdia_val_def zero_ereal_def)
  then show ?thesis unfolding fdia_eq_Sup_val by simp
qed

lemma SDE_md_defined_before_stop:
  assumes "0 \<le> s" "ereal s < SHP_time (SDE_time x b \<sigma> H) k \<omega>"
  shows "SHP_process (SDE_time x b \<sigma> H) k s \<omega> \<noteq> None"
proof (cases "sde_good_md x b \<sigma> H k \<omega>")
  case True
  then show ?thesis using assms
    by (auto simp: SHP_time_SDE_md SHP_process_SDE_md sde_reach_md_def ereal_less_enn2ereal)
next
  case False
  then show ?thesis using assms by (simp add: SDE_md_stop_zero)
qed

section \<open>Ville bounds for vector SDEs\<close>

text \<open>On a fixed slice the measurable hit event bounds the diamond pointwise. For
  admissible coefficients the bound freezes the initial coordinate against the natural
  future algebra; for invalid coefficients or a non-open guard only time zero matters.\<close>

theorem SDE_md_ville_random_integral:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>v w. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) w \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and AH: "\<And>w. w \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R w))"
  shows "\<exists>E\<in>sets M. {w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R w)) w} \<subseteq> E
    \<and> ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (put\<^bsub>x\<^esub> Z (R w))) \<partial>M)"
proof (cases "A = {}")
  case True
  then show ?thesis by (intro bexI[of _ "{}"]) simp_all
next
  case ane: False
  let ?put = "put\<^bsub>x\<^esub> Z"
  let ?G = "{v. H (?put v)}"
  let ?g = "sde_test_md x H \<phi> Z"
  let ?P = "count_space (UNIV :: unit set)"
  define E where "E = {w\<in>space M. w \<in> A \<and> sde_hit_md x b \<sigma> H \<phi> Z c (R w) w}"
  have incl: "{w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (?put (R w)) w} \<subseteq> E"
    unfolding E_def by (auto intro: SDE_md_dia_hit[OF x c2 nn] AH)
  have gm: "?g \<in> borel_measurable borel" by (rule sde_test_md_measurable[OF sde_c2_md_slice(1)[OF x c2]])
  have g: "?g v = \<phi> (?put v)" if "v \<in> ?G" for v
    using closure_subset[THEN subsetD, OF that] by (simp add: sde_test_md_def)
  have gR: "?g (R w) = \<phi> (?put (R w))" if "w \<in> A" for w using AH[OF that] by (simp add: g)
  have eq: "indicator A w * ennreal (max 0 (?g (R w))) = indicator A w * ennreal (\<phi> (?put (R w)))" for w
    by (cases "w \<in> A") (simp_all add: indicator_def gR nn)
  have bound: "E \<in> sets M \<and> ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M)"
  proof (cases "sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case True
    then have co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
    have ne: "?G \<noteq> {}" using AH ane by blast
    have G: "open ?G" using op unfolding sde_open_def by blast
    obtain D D2 where d: "ito_c2_on_md ?G (\<lambda>v. \<phi> (?put v)) D D2"
      using sde_c2_md_slice(2)[OF x c2 ne] by blast
    have g2: "ito_c2_on_md ?G ?g D D2"
      by (rule ito_c2_on_md_cong_open[where f="?g" and g="\<lambda>v. \<phi> (?put v)", OF G, THEN iffD2, OF _ d]) (rule g)
    have gnn: "0 \<le> ?g v" if "v \<in> ?G" for v using that by (simp add: g nn)
    have gg: "ito_generator_md (\<lambda>v. b (?put v)) (\<lambda>(_::unit) v. \<sigma> (?put v) ()) D D2 v \<le> 0"
      if "v \<in> ?G" for v
    proof -
      from that have H: "H (?put v)" by simp
      have L: "app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) (?put v) undefined =
          ereal (ito_generator_md (\<lambda>u. b (?put u)) (\<lambda>(_::unit) u. \<sigma> (?put u) ()) D D2 v)"
        by (simp only: L_md_SdL_fun_slice[OF x op d H] sde_unit_column)
      show ?thesis using gen[OF H, of undefined, unfolded L] by (simp add: zero_ereal_def)
    qed
    have p: "() \<in> space ?P" by simp
    note V = ville_natural_kernel_md_random[OF sde_slice_kernel_md_unit(1,2)[OF x co op] p g2 gm gnn gg c R A]
    show ?thesis using V unfolding E_def sde_hit_md_def sde_cross_md_pflow[OF x co op] eq by blast
  next
    case False
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have sub: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
    have AM: "A \<in> sets M" using A sub unfolding subalgebra_def by blast
    have Rm: "R \<in> borel_measurable M" by (rule measurable_from_subalg[OF sub R])
    have gmR: "(\<lambda>w. ?g (R w)) \<in> borel_measurable M" by (rule measurable_compose[OF Rm gm])
    have n: "\<And>u w. \<not> sde_good_md x b \<sigma> H u w" using False by (auto simp: sde_good_md_def sde_ok_md_def)
    have E: "E = {w\<in>space M. w \<in> A \<and> c \<le> ?g (R w)}"
      by (simp add: E_def sde_hit_md_def sde_cross_md_def sde_T_md_def n)
    have Em: "E \<in> sets M" unfolding E using AM gmR by measurable
    have "ennreal c * emeasure M E = (\<integral>\<^sup>+w. ennreal c * indicator E w \<partial>M)"
      by (rule nn_integral_cmult_indicator[OF Em, symmetric])
    also have "\<dots> \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M)"
      by (rule nn_integral_mono) (auto simp: E gR indicator_def intro: ennreal_leI)
    finally show ?thesis using Em by blast
  qed
  with incl show ?thesis by blast
qed

corollary SDE_md_ville_random_aux:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>v w. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) w \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and AH: "\<And>w. w \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R w))"
    and bnd: "\<And>w. w \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R w)) \<le> B"
  shows "\<exists>E\<in>sets M. {w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R w)) w} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>w. indicator A w * \<phi> (put\<^bsub>x\<^esub> Z (R w)) \<partial>M)"
proof -
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have sub: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
  have AM: "A \<in> sets M" using A sub unfolding subalgebra_def by blast
  have Rm: "R \<in> borel_measurable M" by (rule measurable_from_subalg[OF sub R])
  let ?put = "put\<^bsub>x\<^esub> Z"
  let ?g = "sde_test_md x H \<phi> Z"
  let ?h = "\<lambda>w. indicator A w * \<phi> (?put (R w))"
  have gm: "?g \<in> borel_measurable borel" by (rule sde_test_md_measurable[OF sde_c2_md_slice(1)[OF x c2]])
  have gR: "?g (R w) = \<phi> (?put (R w))" if w: "w \<in> A" for w
    using AH[OF w] closure_subset[of "{v. H (?put v)}"] by (auto simp: sde_test_md_def)
  have hm: "?h \<in> borel_measurable M"
  proof -
    have "(\<lambda>w. indicator A w * ?g (R w)) \<in> borel_measurable M"
      using AM measurable_compose[OF Rm gm] by measurable
    moreover have "(\<lambda>w. indicator A w * ?g (R w)) = ?h"
      by (auto simp: fun_eq_iff indicator_def gR)
    ultimately show ?thesis by simp
  qed
  have hn: "0 \<le> ?h w" for w by (simp add: indicator_def nn)
  have hi: "integrable M ?h"
    by (rule Bochner_Integration.integrable_bound[OF finite_measure.integrable_const[OF fm, of "max 0 B"] hm])
      (intro AE_I2, auto simp: indicator_def nn intro: order_trans[OF bnd] max.cobounded2)
  have I: "(\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M) = ennreal (\<integral>w. ?h w \<partial>M)"
  proof -
    have "indicator A w * ennreal (\<phi> (?put (R w))) = ennreal (?h w)" for w by (simp add: indicator_def)
    then show ?thesis by (simp add: nn_integral_eq_integral[OF hi AE_I2[OF hn]])
  qed
  obtain E where E: "E \<in> sets M"
    "{w\<in>space M. w \<in> A \<and> ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (?put (R w)) w} \<subseteq> E"
    "ennreal c * emeasure M E \<le> (\<integral>\<^sup>+w. indicator A w * ennreal (\<phi> (?put (R w))) \<partial>M)"
    using SDE_md_ville_random_integral[OF x c2 c nn gen R A AH] by blast
  have nonneg: "0 \<le> (\<integral>w. ?h w \<partial>M)" by (rule Bochner_Integration.integral_nonneg) (simp add: hn)
  have "c * measure M E \<le> (\<integral>w. ?h w \<partial>M)"
    using E(3) unfolding I
    by (simp only: finite_measure.emeasure_eq_measure[OF fm]
        ennreal_mult'[OF less_imp_le[OF c], symmetric] ennreal_le_iff[OF nonneg])
  then show ?thesis using E(1,2) by blast
qed

corollary SDE_md_ville_all:
  assumes c2: "sde_c2_md x H \<phi>" and c: "0 < c" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s w. H s \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) s w \<le> 0"
  shows "\<exists>E\<in>sets M. {w\<in>space M. ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z w} \<subseteq> E
    \<and> c * measure M E \<le> \<phi> Z"
proof -
  have m1: "measure M (space M) = 1"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
  show ?thesis
  proof (cases "vwb_lens x \<and> H Z")
    case True
    then have x: "vwb_lens x" and H: "H Z" by blast+
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have AM: "space M \<in> sets (ito_augment M F 0)" using sets.top[of "ito_augment M F 0"] by (simp add: Aug.space_F)
    have put_get: "put\<^bsub>x\<^esub> Z (get\<^bsub>x\<^esub> Z) = Z" using x by simp
    have R: "(\<lambda>_. get\<^bsub>x\<^esub> Z) \<in> borel_measurable (ito_augment M F 0)" by measurable
    have AH: "H (put\<^bsub>x\<^esub> Z ((\<lambda>_. get\<^bsub>x\<^esub> Z) w))" if "w \<in> space M" for w by (simp add: put_get H)
    have bnd: "\<phi> (put\<^bsub>x\<^esub> Z ((\<lambda>_. get\<^bsub>x\<^esub> Z) w)) \<le> \<phi> Z" if "w \<in> space M" for w by (simp add: put_get)
    show ?thesis using SDE_md_ville_random_aux[OF x c2 c nn gen R AM AH bnd] by (simp add: put_get m1)
  next
    case False
    let ?E = "{w\<in>space M. ereal c \<le> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z w}"
    have E: "?E = (if c \<le> \<phi> Z then space M else {})"
      using False by (simp add: SDE_md_not_ok_fdia sde_ok_md_def SdL_fun.rep_eq)
    show ?thesis by (intro bexI[of _ ?E]) (simp_all add: E m1 nn)
  qed
qed

lemma SDE_md_ville_at:
  assumes c2: "sde_c2_md x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s w. H s \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) s w \<le> 0"
  shows "ville_at (SDE_time x b \<sigma> H) \<phi> Z"
  unfolding ville_at_def by (intro allI impI SDE_md_ville_all[OF c2 _ nn gen])

lemma SDE_md_ville_random:
  assumes c2: "sde_c2_md x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s w. H s \<Longrightarrow> app_sdl (L_md x b \<sigma> (SdL_fun \<phi>)) s w \<le> 0"
  shows "ville_random (SDE_time x b \<sigma> H) x \<phi> Z"
  unfolding ville_random_def
proof (intro allI impI)
  fix c B :: real and A R
  assume c: "0 < c" and B0: "0 \<le> B" and Bc: "B < c"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and bnd: "\<forall>w\<in>A. \<phi> (put\<^bsub>x\<^esub> Z (R w)) \<le> B"
  let ?put = "put\<^bsub>x\<^esub> Z"
  let ?dia = "\<lambda>w. (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (?put (R w)) w"
  let ?E = "{w\<in>space M. w \<in> A \<and> ereal c \<le> ?dia w}"
  have ok: "sde_ok_md x b \<sigma> H (?put (R w))" if "w \<in> ?E" for w
  proof (rule ccontr)
    assume n: "\<not> sde_ok_md x b \<sigma> H (?put (R w))"
    from that bnd Bc show False by (auto simp: SDE_md_not_ok_fdia[OF n] SdL_fun.rep_eq)
  qed
  show "\<exists>E\<in>sets M. ?E \<subseteq> E \<and> c * measure M E \<le> B * measure M A"
  proof (cases "vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case False
    then have "?E = {}" using ok unfolding sde_ok_md_def by blast
    then show ?thesis by (intro bexI[of _ "{}"]) (simp_all add: B0)
  next
    case True
    then have x: "vwb_lens x" and op: "sde_open x H" by blast+
    let ?G = "{v. H (?put v)}"
    define AH where "AH = {w\<in>A. R w \<in> ?G}"
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have sub: "subalgebra M (ito_augment M F 0)" by (rule Aug.subalgebra_F)
    have G: "?G \<in> sets borel" using op by (auto simp: sde_open_def intro: borel_open)
    have AH: "AH \<in> sets (ito_augment M F 0)"
    proof -
      have "AH = A \<inter> (R -` ?G \<inter> space (ito_augment M F 0))"
        using sets.sets_into_space[OF A] unfolding AH_def by blast
      then show ?thesis using A measurable_sets[OF R G] by simp
    qed
    have AM: "A \<in> sets M" and AHM: "AH \<in> sets M" using A AH sub unfolding subalgebra_def by blast+
    have dom: "H (?put (R w))" and bd: "\<phi> (?put (R w)) \<le> B" if "w \<in> AH" for w
      using that bnd by (auto simp: AH_def)
    obtain E where E: "E \<in> sets M" "{w\<in>space M. w \<in> AH \<and> ereal c \<le> ?dia w} \<subseteq> E"
      "c * measure M E \<le> (\<integral>w. indicator AH w * \<phi> (?put (R w)) \<partial>M)"
      using SDE_md_ville_random_aux[OF x c2 c nn gen R AH dom bd] by blast
    have incl: "?E \<subseteq> E" using ok E(2) unfolding sde_ok_md_def AH_def by blast
    have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
    have int: "integrable M (\<lambda>w. B * indicator AH w)"
      by (rule integrable_real_mult_indicator[OF AHM finite_measure.integrable_const[OF fm]])
    have "(\<integral>w. indicator AH w * \<phi> (?put (R w)) \<partial>M) \<le> B * measure M A"
    proof (cases "integrable M (\<lambda>w. indicator AH w * \<phi> (?put (R w)))")
      case True
      have "(\<integral>w. indicator AH w * \<phi> (?put (R w)) \<partial>M) \<le> (\<integral>w. B * indicator AH w \<partial>M)"
        by (rule integral_mono[OF True int]) (auto simp: indicator_def bd)
      also have "\<dots> = B * measure M AH" using AHM by simp
      also have "\<dots> \<le> B * measure M A"
        by (intro mult_left_mono[OF _ B0] finite_measure.finite_measure_mono[OF fm _ AM]) (auto simp: AH_def)
      finally show ?thesis .
    next
      case False
      then show ?thesis by (simp add: B0 not_integrable_integral_eq)
    qed
    with incl E(1,3) show ?thesis by (intro bexI[of _ E]) auto
  qed
qed

end

end

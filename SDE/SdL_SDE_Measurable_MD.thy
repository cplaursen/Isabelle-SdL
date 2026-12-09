theory SdL_SDE_Measurable_MD
  imports SdL_SDE_Sem_MD
begin

context sdl_multi_brownian
begin

section \<open>A measurable endpoint test\<close>

definition sde_endpoint_md where
  "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow>
    0 < sde_T_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w < \<infinity> \<and>
    sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k)
      (enn2real (sde_T_md x b \<sigma> H k w)) w"

lemma sde_Y_md_at_lifetime:
  assumes good: "sde_good_md x b \<sigma> H k w" and t: "0 \<le> t" "ennreal t = sde_T_md x b \<sigma> H k w"
  shows "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w \<longleftrightarrow>
    pflow_has_left (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k))
      (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k) w"
proof -
  let ?T = "sde_T_md x b \<sigma> H k w"
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H k s w"
  let ?R = "\<lambda>s. sde_reg_md x b \<sigma> H k s w"
  let ?L = "sde_left_md x b \<sigma> H k w"
  have T: "?T = snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w"
    using good by (simp add: sde_T_md_def)
  have pos: "0 < ?T" using good by (simp add: sde_T_md_pos)
  then have tp: "0 < t" using t by (cases "t = 0") auto
  have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
    using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
  then have eq: "eventually (\<lambda>s. ?Y s = ?R s) (at_left t)"
    by (rule eventually_mono) (simp add: good t(2)[symmetric] ennreal_lessI sde_Y_md_def)
  have Yt: "?Y t = ?L" using good t by (simp add: sde_Y_md_def)
  have fin: "?T < \<infinity>" and tr: "enn2real ?T = t" using t by (simp_all add: t(2)[symmetric])
  show ?thesis using tendsto_cong[OF eq, of ?L] t fin tr
    by (simp add: sde_reach_md_def pflow_has_left_def Yt T[symmetric])
qed

lemma sde_endpoint_md_iff:
  "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow> sde_good_md x b \<sigma> H k w \<and>
    pflow_has_left (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k))
      (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k) w"
proof (cases "sde_good_md x b \<sigma> H k w")
  case good: True
  let ?T = "sde_T_md x b \<sigma> H k w"
  have T: "?T = snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w"
    using good by (simp add: sde_T_md_def)
  show ?thesis
  proof (cases "?T < \<infinity>")
    case True
    then have "ennreal (enn2real ?T) = ?T" by simp
    from sde_Y_md_at_lifetime[OF good _ this] True good show ?thesis
      by (simp add: sde_endpoint_md_def sde_T_md_pos)
  qed (simp add: sde_endpoint_md_def pflow_has_left_def T[symmetric])
qed (simp add: sde_endpoint_md_def sde_T_md_pos)

lemma sde_reach_md_iff:
  "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w \<longleftrightarrow>
    0 \<le> t \<and> (t = 0 \<or> ennreal t < sde_T_md x b \<sigma> H k w \<or>
      (ennreal t = sde_T_md x b \<sigma> H k w \<and> sde_endpoint_md x b \<sigma> H k w))"
proof (cases "sde_good_md x b \<sigma> H k w")
  case good: True
  have pos: "0 < sde_T_md x b \<sigma> H k w" using good by (simp add: sde_T_md_pos)
  show ?thesis
  proof (cases "0 \<le> t \<and> ennreal t = sde_T_md x b \<sigma> H k w")
    case True
    then have t: "0 \<le> t" "ennreal t = sde_T_md x b \<sigma> H k w" by blast+
    with pos have "t \<noteq> 0" by auto
    with sde_Y_md_at_lifetime[OF good t] good t show ?thesis by (simp add: sde_endpoint_md_iff)
  qed (use pos in \<open>auto simp: sde_reach_md_def\<close>)
next
  case False
  then show ?thesis
    by (auto simp: sde_reach_md_def sde_endpoint_md_def sde_T_md_def sde_Y_md_def[abs_def])
qed

section \<open>Measurability of the selected kernel\<close>

lemma sde_kernel_md_natural_data:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "(\<lambda>((p, v), w). snd K p v w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M rmb.multi_natural_future)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M rmb.multi_natural_future)
      (\<lambda>((p, v), w). pflow_good G (fst K) (snd K) p v w)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M rmb.multi_natural_future)
      (\<lambda>((p, v), w). pflow_good G (fst K) (snd K) p v w \<and> pflow_has_left (fst K) (snd K) p v w)"
    and "(\<lambda>((p, v), t, w). pflow_reg (fst K) p v (max 0 t) w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M rmb.multi_natural_future)"
    and "(\<lambda>((p, v), w). pflow_left (fst K) (snd K) p v w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M rmb.multi_natural_future)"
  unfolding K_def using rmb.natural_kernel_multi_md_data[OF co sde_kernel_md(2,3)[where P=P and G=G and b=b and \<sigma>=\<sigma>, OF co]] by simp_all

section \<open>Joint measurability of the program\<close>

lemma sde_md_run_measurable:
  assumes m: "sde_meas_md S x b \<sigma> H"
  shows good: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, w). sde_good_md x b \<sigma> H k w)"
    and time: "(\<lambda>(k, w). sde_T_md x b \<sigma> H k w) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    and endpoint: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, w). sde_endpoint_md x b \<sigma> H k w)"
    and path: "(\<lambda>(t, k, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M)"
proof -
  let ?B = "S \<Otimes>\<^sub>M M" and ?C = "borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M"
  let ?g = "\<lambda>(k, w). sde_good_md x b \<sigma> H k w"
  let ?T = "\<lambda>(k, w). sde_T_md x b \<sigma> H k w"
  let ?E = "\<lambda>(k, w). sde_endpoint_md x b \<sigma> H k w"
  let ?Y = "\<lambda>(t, k, w). sde_Y_md x b \<sigma> H k (max 0 t) w"
  have "Measurable.pred ?B ?g \<and> ?T \<in> borel_measurable ?B \<and> Measurable.pred ?B ?E \<and> ?Y \<in> borel_measurable ?C"
  proof (cases "vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case False
    then have n: "\<And>k w. \<not> sde_good_md x b \<sigma> H k w" by (auto simp: sde_good_md_def sde_ok_md_def)
    from m have gm[measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S" by (simp add: sde_meas_md_def)
    show ?thesis
      by (simp_all add: case_prod_unfold n sde_Y_md_def sde_T_md_def sde_endpoint_md_iff) measurable
  next
    case True
    then have x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
    have gm[measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S"
      and putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
      and Hs: "{k \<in> space S. H k} \<in> sets S" using m by (simp_all add: sde_meas_md_def)
    have Hm[measurable]: "Measurable.pred S H"
      by (rule measurable_cong[THEN iffD1, OF _ pred_sets1[OF Hs measurable_ident_sets[OF refl]]]) auto
    have p0[measurable]: "(\<lambda>k. put\<^bsub>x\<^esub> k 0) \<in> S \<rightarrow>\<^sub>M S"
      using measurable_compose[OF _ putm, of "\<lambda>k. (k, 0)" S] by simp
    let ?G = "\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)}"
    define K where "K = sde_kernel_md S ?G (\<lambda>p v. b (put\<^bsub>x\<^esub> p v)) (\<lambda>p i v. \<sigma> (put\<^bsub>x\<^esub> p v) i)"
    have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs S ?G (\<lambda>p v. b (put\<^bsub>x\<^esub> p v))
        (\<lambda>p v. \<sigma> (put\<^bsub>x\<^esub> p v) i)" by (rule sde_param_coeffs_md[OF co op m])
    note N = sde_kernel_md_natural_data[where P = S and G = ?G and b = "\<lambda>p v. b (put\<^bsub>x\<^esub> p v)" and \<sigma> = "\<lambda>p i v. \<sigma> (put\<^bsub>x\<^esub> p v) i", OF pc, folded K_def]
    let ?A = rmb.multi_natural_future
    let ?p = "\<lambda>k. put\<^bsub>x\<^esub> k 0"
    let ?v = "get\<^bsub>x\<^esub>"
    have id[measurable]: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M ?A"
      by (rule measurable_from_subalg[OF rmb.subalgebra_multi_natural_future]) simp
    have mp: "(\<lambda>z. ((?p (fst z), ?v (fst z)), snd z)) \<in> ?B \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ?A"
      by (intro measurable_Pair measurable_compose[OF measurable_snd id]) measurable
    have mp2: "(\<lambda>y. ((?p (fst (snd y)), ?v (fst (snd y))), fst y, snd (snd y))) \<in>
        ?C \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A"
      by (intro measurable_Pair measurable_compose[OF _ id]) measurable
    have ker: "sde_slice_kernel_md x b \<sigma> H k = (fst K (?p k), snd K (?p k))" if "k \<in> space S" for k
      using m measurable_space[OF p0] that by (simp add: sde_slice_kernel_md_def K_def Let_def)
    let ?raw_good = "\<lambda>k w. pflow_good ?G (fst K) (snd K) (?p k) (?v k) w"
    let ?l = "\<lambda>k w. pflow_has_left (fst K) (snd K) (?p k) (?v k) w"
    have gm': "Measurable.pred ?B (\<lambda>z. ?raw_good (fst z) (snd z))"
      using measurable_compose[OF mp N(2)] by simp
    have gl: "Measurable.pred ?B (\<lambda>z. ?raw_good (fst z) (snd z) \<and> ?l (fst z) (snd z))"
      using measurable_compose[OF mp N(3)] by simp
    have good: "sde_good_md x b \<sigma> H k w \<longleftrightarrow> H k \<and> ?raw_good k w" if "k \<in> space S" for k w
      using True x ker[OF that] by (simp add: sde_good_md_def sde_ok_md_def pflow_good_def pflow_cert_def pflow_reg_def)
    have "Measurable.pred ?B (\<lambda>z. H (fst z) \<and> ?raw_good (fst z) (snd z))" using gm' by measurable
    then have gd: "Measurable.pred ?B (\<lambda>(k, w). sde_good_md x b \<sigma> H k w)"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: case_prod_unfold space_pair_measure good)
    have gl': "Measurable.pred ?B (\<lambda>z. H (fst z) \<and> (?raw_good (fst z) (snd z) \<and> ?l (fst z) (snd z)))" using gl by measurable
    have eq: "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow> H k \<and> (?raw_good k w \<and> ?l k w)"
      if "k \<in> space S" for k w
      using good[OF that, of w] ker[OF that] by (simp add: sde_endpoint_md_iff pflow_has_left_def pflow_left_def pflow_reg_def)
    from gl' have em: "Measurable.pred ?B ?E"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: case_prod_unfold space_pair_measure eq)
    have zm[measurable]: "(\<lambda>z. snd K (?p (fst z)) (?v (fst z)) (snd z)) \<in> borel_measurable ?B"
      using measurable_compose[OF mp N(1)] by simp
    have gd'[measurable]: "Measurable.pred ?B (\<lambda>z. sde_good_md x b \<sigma> H (fst z) (snd z))"
      using gd by (simp add: case_prod_unfold)
    have "(\<lambda>z. if sde_good_md x b \<sigma> H (fst z) (snd z) then snd K (?p (fst z)) (?v (fst z)) (snd z) else 0)
        \<in> borel_measurable ?B" by measurable
    then have tm: "(\<lambda>(k, w). sde_T_md x b \<sigma> H k w) \<in> borel_measurable ?B"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: ker sde_T_md_def space_pair_measure)
    have tm'[measurable]: "(\<lambda>z. sde_T_md x b \<sigma> H (fst z) (snd z)) \<in> borel_measurable ?B"
      using tm by (simp add: case_prod_unfold)
    have lm[measurable]: "(\<lambda>z. pflow_left (fst K) (snd K) (?p (fst z)) (?v (fst z)) (snd z)) \<in> borel_measurable ?B"
      using measurable_compose[OF mp N(5)] by simp
    have rm[measurable]: "(\<lambda>y. pflow_reg (fst K) (?p (fst (snd y))) (?v (fst (snd y))) (max 0 (fst y)) (snd (snd y)))
        \<in> borel_measurable ?C" using measurable_compose[OF mp2 N(4)] by simp
    have "(\<lambda>y. if sde_good_md x b \<sigma> H (fst (snd y)) (snd (snd y)) then
        if ennreal (max 0 (fst y)) < sde_T_md x b \<sigma> H (fst (snd y)) (snd (snd y)) then
          pflow_reg (fst K) (?p (fst (snd y))) (?v (fst (snd y))) (max 0 (fst y)) (snd (snd y))
        else pflow_left (fst K) (snd K) (?p (fst (snd y))) (?v (fst (snd y))) (snd (snd y))
        else ?v (fst (snd y))) \<in> borel_measurable ?C" by measurable
    then have ym: "?Y \<in> borel_measurable ?C"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: ker sde_Y_md_def pflow_left_def pflow_reg_def space_pair_measure)
    from gd tm em ym show ?thesis by blast
  qed
  then show "Measurable.pred ?B ?g" "?T \<in> borel_measurable ?B" "Measurable.pred ?B ?E" "?Y \<in> borel_measurable ?C" by blast+
qed

lemma sde_reach_md_measurable:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M)
    (\<lambda>(t, k, w). sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w)"
  using sde_md_run_measurable(2,3)[OF assms, unfolded case_prod_unfold]
  unfolding sde_reach_md_iff case_prod_unfold by measurable

lemma SDE_md_time_measurable:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "(\<lambda>(k, w). SHP_time (SDE_time x b \<sigma> H) k w) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  using sde_md_run_measurable(2)[OF assms, unfolded case_prod_unfold]
  unfolding SHP_time_SDE_md case_prod_unfold by measurable

lemma SDE_md_process_measurable:
  assumes m: "sde_meas_md S x b \<sigma> H"
  shows "(\<lambda>(t, k, w). SHP_process (SDE_time x b \<sigma> H) k t w) \<in>
    borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof -
  let ?C = "borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M"
  let ?k = "\<lambda>y. fst (snd y)"
  let ?w = "\<lambda>y. snd (snd y)"
  let ?Y = "\<lambda>y. sde_Y_md x b \<sigma> H (?k y) (max 0 (fst y)) (?w y)"
  let ?R = "\<lambda>y. sde_reach_md (sde_Y_md x b \<sigma> H (?k y)) (sde_T_md x b \<sigma> H (?k y)) (fst y) (?w y)"
  let ?g = "\<lambda>y. sde_good_md x b \<sigma> H (?k y) (?w y)"
  have putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using m by (simp add: sde_meas_md_def)
  have putY[measurable]: "(\<lambda>y. put\<^bsub>x\<^esub> (?k y) (?Y y)) \<in> ?C \<rightarrow>\<^sub>M S"
    using measurable_compose[OF measurable_Pair[OF measurable_compose[OF measurable_snd measurable_fst]
          sde_md_run_measurable(4)[OF m, unfolded case_prod_unfold]] putm] by simp
  have "(\<lambda>y. if ?g y then (if ?R y then Some (put\<^bsub>x\<^esub> (?k y) (?Y y)) else None)
      else if fst y = 0 then Some (?k y) else None) \<in> ?C \<rightarrow>\<^sub>M option_measure S"
    using sde_reach_md_measurable[OF m, unfolded case_prod_unfold]
      sde_md_run_measurable(1)[OF m, unfolded case_prod_unfold] by measurable
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: SHP_process_SDE_md sde_reach_md_def)
qed

theorem SDE_md_measurable:
  "sde_meas_md S x b \<sigma> H \<Longrightarrow> shp_time_measurable (SDE_time x b \<sigma> H)"
  unfolding shp_time_measurable_def by (intro conjI SDE_md_time_measurable SDE_md_process_measurable)

section \<open>Strict interior crossing on a fixed slice\<close>

text \<open>The first argument of the event varies only the moving coordinate. The test is a
  function of that coordinate, not a measurable function on the whole state space.
  The initial state and a finite attained endpoint are not sampled by the event.\<close>

definition sde_cross_md where
  "sde_cross_md x b \<sigma> H k f c v w \<longleftrightarrow>
    (\<exists>q\<in>\<rat>. 0 < q \<and> ennreal q < sde_T_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) w \<and>
      c < f (sde_Y_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) q w))"

lemma sde_cross_md_pflow:
  fixes k :: "'s"
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "sde_cross_md x b \<sigma> H k f c v w \<longleftrightarrow>
    pflow_cross (\<lambda>_::unit. {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>_. fst K) (\<lambda>_. snd K) () f c v w"
  using x co op unfolding K_def
  by (auto simp: sde_cross_md_def pflow_cross_def sde_T_md_def sde_Y_md_def sde_good_md_def sde_ok_md_def
      sde_slice_kernel_md_put[OF x] split: if_splits)

lemma sde_cross_md_measurable:
  fixes f :: "'v::euclidean_space \<Rightarrow> real"
  assumes f: "f \<in> borel_measurable borel"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M rmb.multi_natural_future) (\<lambda>(v, w). sde_cross_md x b \<sigma> H k f c v w)"
proof (cases "vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
  case False
  then have n: "\<And>u w. \<not> sde_good_md x b \<sigma> H u w" by (auto simp: sde_good_md_def sde_ok_md_def)
  show ?thesis by (simp add: sde_cross_md_def case_prod_unfold sde_T_md_def n)
next
  case True
  then have x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
  have p: "() \<in> space (count_space UNIV)" by simp
  show ?thesis unfolding sde_cross_md_pflow[OF x co op]
    by (rule rmb.pflow_cross_multi_natural_measurable[OF _ sde_slice_kernel_md_unit(2)[OF x co op] p f])
      (rule sde_slice_kernel_md_unit(1)[OF x co op])
qed

lemma sde_cross_md_event:
  fixes f :: "'v::euclidean_space \<Rightarrow> real"
  assumes "f \<in> borel_measurable borel"
  shows "{(v, w). w \<in> space M \<and> sde_cross_md x b \<sigma> H k f c v w} \<in> sets (borel \<Otimes>\<^sub>M rmb.multi_natural_future)"
proof -
  have sp: "space rmb.multi_natural_future = space M" using rmb.subalgebra_multi_natural_future by (simp add: subalgebra_def)
  have "{z \<in> space (borel \<Otimes>\<^sub>M rmb.multi_natural_future).
      case z of (v, w) \<Rightarrow> sde_cross_md x b \<sigma> H k f c v w} \<in> sets (borel \<Otimes>\<^sub>M rmb.multi_natural_future)"
    using sde_cross_md_measurable[OF assms, of x b \<sigma> H k c] unfolding pred_def by simp
  moreover have "{(v, w). w \<in> space M \<and> sde_cross_md x b \<sigma> H k f c v w} =
      {z \<in> space (borel \<Otimes>\<^sub>M rmb.multi_natural_future). case z of (v, w) \<Rightarrow> sde_cross_md x b \<sigma> H k f c v w}"
    by (auto simp: space_pair_measure sp)
  ultimately show ?thesis by simp
qed

text \<open>A strict inequality at an attained positive finite endpoint is already witnessed
  at rational interior times arbitrarily close to that endpoint, if the slice test is
  continuous up to the boundary. This does not extend to non-strict attainment.\<close>

lemma sde_endpoint_md_cross_approx:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and v :: 'v and w and b and \<sigma> and H and k and c and a
  assumes x: "vwb_lens x"
    and f: "continuous_on (closure {z. H (put\<^bsub>x\<^esub> k z)}) f"
  defines "u \<equiv> put\<^bsub>x\<^esub> k v"
  defines "t \<equiv> enn2real (sde_T_md x b \<sigma> H u w)"
  assumes endpt: "sde_endpoint_md x b \<sigma> H u w"
    and gt: "c < f (sde_Y_md x b \<sigma> H u t w)" and a: "a < t"
  obtains q where "q \<in> \<rat>" "max 0 a < q" "q < t"
    "ennreal q < sde_T_md x b \<sigma> H u w" "c < f (sde_Y_md x b \<sigma> H u q w)"
proof -
  let ?T = "sde_T_md x b \<sigma> H u w"
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H u s w"
  let ?G = "{z. H (put\<^bsub>x\<^esub> k z)}"
  have pos: "0 < ?T" and fin: "?T < \<infinity>"
    and r: "sde_reach_md (sde_Y_md x b \<sigma> H u) (sde_T_md x b \<sigma> H u) t w"
    using endpt by (simp_all add: sde_endpoint_md_def t_def)
  have tp: "0 < t" using pos fin by (simp add: t_def enn2real_positive_iff)
  have T: "?T = ennreal t" using fin by (simp add: t_def)
  have g: "sde_good_md x b \<sigma> H u w" using pos by (simp add: sde_T_md_pos)
  have lim: "(?Y \<longlongrightarrow> ?Y t) (at_left t)" using r T by (simp add: sde_reach_md_def)
  have Yt: "?Y t \<in> closure ?G" using sde_Y_md_closure[OF g r] x by (simp add: u_def)
  have interior: "ennreal s < ?T" if "0 < s" "s < t" for s
    using that by (simp add: T ennreal_lessI)
  have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
    using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
  then have evG: "eventually (\<lambda>s. ?Y s \<in> closure ?G) (at_left t)"
  proof (rule eventually_mono)
    fix s assume s: "0 < s \<and> s < t"
    have "H (put\<^bsub>x\<^esub> u (?Y s))" using sde_Y_md_domain[of s x b \<sigma> H u w] s interior[of s] by simp
    then show "?Y s \<in> closure ?G" using x by (intro closure_subset[THEN subsetD]) (simp add: u_def)
  qed
  have "((\<lambda>s. f (?Y s)) \<longlongrightarrow> f (?Y t)) (at_left t)"
    by (rule continuous_on_tendsto_compose[OF f lim Yt evG])
  from order_tendstoD(1)[OF this gt] have "eventually (\<lambda>s. c < f (?Y s)) (at_left t)" .
  then obtain b where b: "b < t" "\<And>s. b < s \<Longrightarrow> s < t \<Longrightarrow> c < f (?Y s)"
    using tp by (subst (asm) eventually_at_left[of 0 t]) auto
  have "max (max 0 a) b < t" using a b tp by simp
  then obtain q where q: "q \<in> \<rat>" "max (max 0 a) b < q" "q < t" by (rule Rats_between)
  then have gtq: "0 < q" "a < q" "c < f (?Y q)" by (auto intro: b(2))
  show thesis by (rule that[OF q(1) _ q(3) interior[OF gtq(1) q(3)] gtq(3)]) (use gtq in simp)
qed

end


context sdl_brownian
begin

section \<open>A measurable endpoint test\<close>

definition sde_endpoint_md where
  "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow>
    0 < sde_T_md x b \<sigma> H k w \<and> sde_T_md x b \<sigma> H k w < \<infinity> \<and>
    sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k)
      (enn2real (sde_T_md x b \<sigma> H k w)) w"

lemma sde_Y_md_at_lifetime:
  assumes good: "sde_good_md x b \<sigma> H k w" and t: "0 \<le> t" "ennreal t = sde_T_md x b \<sigma> H k w"
  shows "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w \<longleftrightarrow>
    pflow_has_left (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k))
      (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k) w"
proof -
  let ?T = "sde_T_md x b \<sigma> H k w"
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H k s w"
  let ?R = "\<lambda>s. sde_reg_md x b \<sigma> H k s w"
  let ?L = "sde_left_md x b \<sigma> H k w"
  have T: "?T = snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w"
    using good by (simp add: sde_T_md_def)
  have pos: "0 < ?T" using good by (simp add: sde_T_md_pos)
  then have tp: "0 < t" using t by (cases "t = 0") auto
  have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
    using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
  then have eq: "eventually (\<lambda>s. ?Y s = ?R s) (at_left t)"
    by (rule eventually_mono) (simp add: good t(2)[symmetric] ennreal_lessI sde_Y_md_def)
  have Yt: "?Y t = ?L" using good t by (simp add: sde_Y_md_def)
  have fin: "?T < \<infinity>" and tr: "enn2real ?T = t" using t by (simp_all add: t(2)[symmetric])
  show ?thesis using tendsto_cong[OF eq, of ?L] t fin tr
    by (simp add: sde_reach_md_def pflow_has_left_def Yt T[symmetric])
qed

lemma sde_endpoint_md_iff:
  "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow> sde_good_md x b \<sigma> H k w \<and>
    pflow_has_left (\<lambda>_::unit. fst (sde_slice_kernel_md x b \<sigma> H k))
      (\<lambda>_. snd (sde_slice_kernel_md x b \<sigma> H k)) () (get\<^bsub>x\<^esub> k) w"
proof (cases "sde_good_md x b \<sigma> H k w")
  case good: True
  let ?T = "sde_T_md x b \<sigma> H k w"
  have T: "?T = snd (sde_slice_kernel_md x b \<sigma> H k) (get\<^bsub>x\<^esub> k) w"
    using good by (simp add: sde_T_md_def)
  show ?thesis
  proof (cases "?T < \<infinity>")
    case True
    then have "ennreal (enn2real ?T) = ?T" by simp
    from sde_Y_md_at_lifetime[OF good _ this] True good show ?thesis
      by (simp add: sde_endpoint_md_def sde_T_md_pos)
  qed (simp add: sde_endpoint_md_def pflow_has_left_def T[symmetric])
qed (simp add: sde_endpoint_md_def sde_T_md_pos)

lemma sde_reach_md_iff:
  "sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w \<longleftrightarrow>
    0 \<le> t \<and> (t = 0 \<or> ennreal t < sde_T_md x b \<sigma> H k w \<or>
      (ennreal t = sde_T_md x b \<sigma> H k w \<and> sde_endpoint_md x b \<sigma> H k w))"
proof (cases "sde_good_md x b \<sigma> H k w")
  case good: True
  have pos: "0 < sde_T_md x b \<sigma> H k w" using good by (simp add: sde_T_md_pos)
  show ?thesis
  proof (cases "0 \<le> t \<and> ennreal t = sde_T_md x b \<sigma> H k w")
    case True
    then have t: "0 \<le> t" "ennreal t = sde_T_md x b \<sigma> H k w" by blast+
    with pos have "t \<noteq> 0" by auto
    with sde_Y_md_at_lifetime[OF good t] good t show ?thesis by (simp add: sde_endpoint_md_iff)
  qed (use pos in \<open>auto simp: sde_reach_md_def\<close>)
next
  case False
  then show ?thesis
    by (auto simp: sde_reach_md_def sde_endpoint_md_def sde_T_md_def sde_Y_md_def[abs_def])
qed

section \<open>Measurability of the selected kernel\<close>

lemma sde_kernel_md_natural_data:
  fixes P :: "'p measure" and G :: "'p \<Rightarrow> 'v::euclidean_space set"
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "(\<lambda>((p, v), w). snd K p v w) \<in> borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)
      (\<lambda>((p, v), w). pflow_good G (fst K) (snd K) p v w)"
    and "Measurable.pred ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)
      (\<lambda>((p, v), w). pflow_good G (fst K) (snd K) p v w \<and> pflow_has_left (fst K) (snd K) p v w)"
    and "(\<lambda>((p, v), t, w). pflow_reg (fst K) p v (max 0 t) w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ito_natural_future)"
    and "(\<lambda>((p, v), w). pflow_left (fst K) (snd K) p v w) \<in>
      borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)"
  unfolding K_def using natural_kernel_md_data[OF co sde_kernel_md(2,3)[OF co]] by simp_all

section \<open>Joint measurability of the program\<close>

lemma sde_md_run_measurable:
  assumes m: "sde_meas_md S x b \<sigma> H"
  shows good: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, w). sde_good_md x b \<sigma> H k w)"
    and time: "(\<lambda>(k, w). sde_T_md x b \<sigma> H k w) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    and endpoint: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, w). sde_endpoint_md x b \<sigma> H k w)"
    and path: "(\<lambda>(t, k, w). sde_Y_md x b \<sigma> H k (max 0 t) w) \<in> borel_measurable (borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M)"
proof -
  let ?B = "S \<Otimes>\<^sub>M M" and ?C = "borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M"
  let ?g = "\<lambda>(k, w). sde_good_md x b \<sigma> H k w"
  let ?T = "\<lambda>(k, w). sde_T_md x b \<sigma> H k w"
  let ?E = "\<lambda>(k, w). sde_endpoint_md x b \<sigma> H k w"
  let ?Y = "\<lambda>(t, k, w). sde_Y_md x b \<sigma> H k (max 0 t) w"
  have "Measurable.pred ?B ?g \<and> ?T \<in> borel_measurable ?B \<and> Measurable.pred ?B ?E \<and> ?Y \<in> borel_measurable ?C"
  proof (cases "vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
    case False
    then have n: "\<And>k w. \<not> sde_good_md x b \<sigma> H k w" by (auto simp: sde_good_md_def sde_ok_md_def)
    from m have gm[measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S" by (simp add: sde_meas_md_def)
    show ?thesis
      by (simp_all add: case_prod_unfold n sde_Y_md_def sde_T_md_def sde_endpoint_md_iff) measurable
  next
    case True
    then have x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
    have gm[measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S"
      and putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
      and Hs: "{k \<in> space S. H k} \<in> sets S" using m by (simp_all add: sde_meas_md_def)
    have Hm[measurable]: "Measurable.pred S H"
      by (rule measurable_cong[THEN iffD1, OF _ pred_sets1[OF Hs measurable_ident_sets[OF refl]]]) auto
    have p0[measurable]: "(\<lambda>k. put\<^bsub>x\<^esub> k 0) \<in> S \<rightarrow>\<^sub>M S"
      using measurable_compose[OF _ putm, of "\<lambda>k. (k, 0)" S] by simp
    let ?G = "\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)}"
    define K where "K = sde_kernel_md S ?G (\<lambda>p v. b (put\<^bsub>x\<^esub> p v)) (\<lambda>p v. \<sigma> (put\<^bsub>x\<^esub> p v) ())"
    note N = sde_kernel_md_natural_data[OF sde_param_coeffs_md[OF co op m], folded K_def]
    let ?A = ito_natural_future
    let ?p = "\<lambda>k. put\<^bsub>x\<^esub> k 0"
    let ?v = "get\<^bsub>x\<^esub>"
    have id[measurable]: "(\<lambda>w. w) \<in> M \<rightarrow>\<^sub>M ?A"
      by (rule measurable_from_subalg[OF subalgebra_ito_natural_future]) simp
    have mp: "(\<lambda>z. ((?p (fst z), ?v (fst z)), snd z)) \<in> ?B \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ?A"
      by (intro measurable_Pair measurable_compose[OF measurable_snd id]) measurable
    have mp2: "(\<lambda>y. ((?p (fst (snd y)), ?v (fst (snd y))), fst y, snd (snd y))) \<in>
        ?C \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M borel \<Otimes>\<^sub>M ?A"
      by (intro measurable_Pair measurable_compose[OF _ id]) measurable
    have ker: "sde_slice_kernel_md x b \<sigma> H k = (fst K (?p k), snd K (?p k))" if "k \<in> space S" for k
      using m measurable_space[OF p0] that by (simp add: sde_slice_kernel_md_def K_def Let_def)
    let ?raw_good = "\<lambda>k w. pflow_good ?G (fst K) (snd K) (?p k) (?v k) w"
    let ?l = "\<lambda>k w. pflow_has_left (fst K) (snd K) (?p k) (?v k) w"
    have gm': "Measurable.pred ?B (\<lambda>z. ?raw_good (fst z) (snd z))"
      using measurable_compose[OF mp N(2)] by simp
    have gl: "Measurable.pred ?B (\<lambda>z. ?raw_good (fst z) (snd z) \<and> ?l (fst z) (snd z))"
      using measurable_compose[OF mp N(3)] by simp
    have good: "sde_good_md x b \<sigma> H k w \<longleftrightarrow> H k \<and> ?raw_good k w" if "k \<in> space S" for k w
      using True x ker[OF that] by (simp add: sde_good_md_def sde_ok_md_def pflow_good_def pflow_cert_def pflow_reg_def)
    have "Measurable.pred ?B (\<lambda>z. H (fst z) \<and> ?raw_good (fst z) (snd z))" using gm' by measurable
    then have gd: "Measurable.pred ?B (\<lambda>(k, w). sde_good_md x b \<sigma> H k w)"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: case_prod_unfold space_pair_measure good)
    have gl': "Measurable.pred ?B (\<lambda>z. H (fst z) \<and> (?raw_good (fst z) (snd z) \<and> ?l (fst z) (snd z)))" using gl by measurable
    have eq: "sde_endpoint_md x b \<sigma> H k w \<longleftrightarrow> H k \<and> (?raw_good k w \<and> ?l k w)"
      if "k \<in> space S" for k w
      using good[OF that, of w] ker[OF that] by (simp add: sde_endpoint_md_iff pflow_has_left_def pflow_left_def pflow_reg_def)
    from gl' have em: "Measurable.pred ?B ?E"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: case_prod_unfold space_pair_measure eq)
    have zm[measurable]: "(\<lambda>z. snd K (?p (fst z)) (?v (fst z)) (snd z)) \<in> borel_measurable ?B"
      using measurable_compose[OF mp N(1)] by simp
    have gd'[measurable]: "Measurable.pred ?B (\<lambda>z. sde_good_md x b \<sigma> H (fst z) (snd z))"
      using gd by (simp add: case_prod_unfold)
    have "(\<lambda>z. if sde_good_md x b \<sigma> H (fst z) (snd z) then snd K (?p (fst z)) (?v (fst z)) (snd z) else 0)
        \<in> borel_measurable ?B" by measurable
    then have tm: "(\<lambda>(k, w). sde_T_md x b \<sigma> H k w) \<in> borel_measurable ?B"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: ker sde_T_md_def space_pair_measure)
    have tm'[measurable]: "(\<lambda>z. sde_T_md x b \<sigma> H (fst z) (snd z)) \<in> borel_measurable ?B"
      using tm by (simp add: case_prod_unfold)
    have lm[measurable]: "(\<lambda>z. pflow_left (fst K) (snd K) (?p (fst z)) (?v (fst z)) (snd z)) \<in> borel_measurable ?B"
      using measurable_compose[OF mp N(5)] by simp
    have rm[measurable]: "(\<lambda>y. pflow_reg (fst K) (?p (fst (snd y))) (?v (fst (snd y))) (max 0 (fst y)) (snd (snd y)))
        \<in> borel_measurable ?C" using measurable_compose[OF mp2 N(4)] by simp
    have "(\<lambda>y. if sde_good_md x b \<sigma> H (fst (snd y)) (snd (snd y)) then
        if ennreal (max 0 (fst y)) < sde_T_md x b \<sigma> H (fst (snd y)) (snd (snd y)) then
          pflow_reg (fst K) (?p (fst (snd y))) (?v (fst (snd y))) (max 0 (fst y)) (snd (snd y))
        else pflow_left (fst K) (snd K) (?p (fst (snd y))) (?v (fst (snd y))) (snd (snd y))
        else ?v (fst (snd y))) \<in> borel_measurable ?C" by measurable
    then have ym: "?Y \<in> borel_measurable ?C"
      by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: ker sde_Y_md_def pflow_left_def pflow_reg_def space_pair_measure)
    from gd tm em ym show ?thesis by blast
  qed
  then show "Measurable.pred ?B ?g" "?T \<in> borel_measurable ?B" "Measurable.pred ?B ?E" "?Y \<in> borel_measurable ?C" by blast+
qed

lemma sde_reach_md_measurable:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M)
    (\<lambda>(t, k, w). sde_reach_md (sde_Y_md x b \<sigma> H k) (sde_T_md x b \<sigma> H k) t w)"
  using sde_md_run_measurable(2,3)[OF assms, unfolded case_prod_unfold]
  unfolding sde_reach_md_iff case_prod_unfold by measurable

lemma SDE_md_time_measurable:
  assumes "sde_meas_md S x b \<sigma> H"
  shows "(\<lambda>(k, w). SHP_time (SDE_time x b \<sigma> H) k w) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  using sde_md_run_measurable(2)[OF assms, unfolded case_prod_unfold]
  unfolding SHP_time_SDE_md case_prod_unfold by measurable

lemma SDE_md_process_measurable:
  assumes m: "sde_meas_md S x b \<sigma> H"
  shows "(\<lambda>(t, k, w). SHP_process (SDE_time x b \<sigma> H) k t w) \<in>
    borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
proof -
  let ?C = "borel \<Otimes>\<^sub>M S \<Otimes>\<^sub>M M"
  let ?k = "\<lambda>y. fst (snd y)"
  let ?w = "\<lambda>y. snd (snd y)"
  let ?Y = "\<lambda>y. sde_Y_md x b \<sigma> H (?k y) (max 0 (fst y)) (?w y)"
  let ?R = "\<lambda>y. sde_reach_md (sde_Y_md x b \<sigma> H (?k y)) (sde_T_md x b \<sigma> H (?k y)) (fst y) (?w y)"
  let ?g = "\<lambda>y. sde_good_md x b \<sigma> H (?k y) (?w y)"
  have putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using m by (simp add: sde_meas_md_def)
  have putY[measurable]: "(\<lambda>y. put\<^bsub>x\<^esub> (?k y) (?Y y)) \<in> ?C \<rightarrow>\<^sub>M S"
    using measurable_compose[OF measurable_Pair[OF measurable_compose[OF measurable_snd measurable_fst]
          sde_md_run_measurable(4)[OF m, unfolded case_prod_unfold]] putm] by simp
  have "(\<lambda>y. if ?g y then (if ?R y then Some (put\<^bsub>x\<^esub> (?k y) (?Y y)) else None)
      else if fst y = 0 then Some (?k y) else None) \<in> ?C \<rightarrow>\<^sub>M option_measure S"
    using sde_reach_md_measurable[OF m, unfolded case_prod_unfold]
      sde_md_run_measurable(1)[OF m, unfolded case_prod_unfold] by measurable
  then show ?thesis
    by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: SHP_process_SDE_md sde_reach_md_def)
qed

theorem SDE_md_measurable:
  "sde_meas_md S x b \<sigma> H \<Longrightarrow> shp_time_measurable (SDE_time x b \<sigma> H)"
  unfolding shp_time_measurable_def by (intro conjI SDE_md_time_measurable SDE_md_process_measurable)

section \<open>Strict interior crossing on a fixed slice\<close>

text \<open>The first argument of the event varies only the moving coordinate. The test is a
  function of that coordinate, not a measurable function on the whole state space.
  The initial state and a finite attained endpoint are not sampled by the event.\<close>

definition sde_cross_md where
  "sde_cross_md x b \<sigma> H k f c v w \<longleftrightarrow>
    (\<exists>q\<in>\<rat>. 0 < q \<and> ennreal q < sde_T_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) w \<and>
      c < f (sde_Y_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) q w))"

lemma sde_cross_md_pflow:
  fixes k :: "'s"
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "sde_cross_md x b \<sigma> H k f c v w \<longleftrightarrow>
    pflow_cross (\<lambda>_::unit. {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>_. fst K) (\<lambda>_. snd K) () f c v w"
  using x co op unfolding K_def
  by (auto simp: sde_cross_md_def pflow_cross_def sde_T_md_def sde_Y_md_def sde_good_md_def sde_ok_md_def
      sde_slice_kernel_md_put[OF x] split: if_splits)

lemma sde_cross_md_measurable:
  fixes f :: "'v::euclidean_space \<Rightarrow> real"
  assumes f: "f \<in> borel_measurable borel"
  shows "Measurable.pred (borel \<Otimes>\<^sub>M ito_natural_future) (\<lambda>(v, w). sde_cross_md x b \<sigma> H k f c v w)"
proof (cases "vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H")
  case False
  then have n: "\<And>u w. \<not> sde_good_md x b \<sigma> H u w" by (auto simp: sde_good_md_def sde_ok_md_def)
  show ?thesis by (simp add: sde_cross_md_def case_prod_unfold sde_T_md_def n)
next
  case True
  then have x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" by blast+
  have p: "() \<in> space (count_space UNIV)" by simp
  show ?thesis unfolding sde_cross_md_pflow[OF x co op]
    by (rule pflow_cross_natural_measurable[OF sde_slice_kernel_md_unit(1,2)[OF x co op] p f])
qed

lemma sde_cross_md_event:
  fixes f :: "'v::euclidean_space \<Rightarrow> real"
  assumes "f \<in> borel_measurable borel"
  shows "{(v, w). w \<in> space M \<and> sde_cross_md x b \<sigma> H k f c v w} \<in> sets (borel \<Otimes>\<^sub>M ito_natural_future)"
proof -
  have sp: "space ito_natural_future = space M" using subalgebra_ito_natural_future by (simp add: subalgebra_def)
  have "{z \<in> space (borel \<Otimes>\<^sub>M ito_natural_future).
      case z of (v, w) \<Rightarrow> sde_cross_md x b \<sigma> H k f c v w} \<in> sets (borel \<Otimes>\<^sub>M ito_natural_future)"
    using sde_cross_md_measurable[OF assms, of x b \<sigma> H k c] unfolding pred_def by simp
  moreover have "{(v, w). w \<in> space M \<and> sde_cross_md x b \<sigma> H k f c v w} =
      {z \<in> space (borel \<Otimes>\<^sub>M ito_natural_future). case z of (v, w) \<Rightarrow> sde_cross_md x b \<sigma> H k f c v w}"
    by (auto simp: space_pair_measure sp)
  ultimately show ?thesis by simp
qed

text \<open>A strict inequality at an attained positive finite endpoint is already witnessed
  at rational interior times arbitrarily close to that endpoint, if the slice test is
  continuous up to the boundary. This does not extend to non-strict attainment.\<close>

lemma sde_endpoint_md_cross_approx:
  fixes f :: "'v::euclidean_space \<Rightarrow> real" and v :: 'v and w and b and \<sigma> and H and k and c and a
  assumes x: "vwb_lens x"
    and f: "continuous_on (closure {z. H (put\<^bsub>x\<^esub> k z)}) f"
  defines "u \<equiv> put\<^bsub>x\<^esub> k v"
  defines "t \<equiv> enn2real (sde_T_md x b \<sigma> H u w)"
  assumes endpt: "sde_endpoint_md x b \<sigma> H u w"
    and gt: "c < f (sde_Y_md x b \<sigma> H u t w)" and a: "a < t"
  obtains q where "q \<in> \<rat>" "max 0 a < q" "q < t"
    "ennreal q < sde_T_md x b \<sigma> H u w" "c < f (sde_Y_md x b \<sigma> H u q w)"
proof -
  let ?T = "sde_T_md x b \<sigma> H u w"
  let ?Y = "\<lambda>s. sde_Y_md x b \<sigma> H u s w"
  let ?G = "{z. H (put\<^bsub>x\<^esub> k z)}"
  have pos: "0 < ?T" and fin: "?T < \<infinity>"
    and r: "sde_reach_md (sde_Y_md x b \<sigma> H u) (sde_T_md x b \<sigma> H u) t w"
    using endpt by (simp_all add: sde_endpoint_md_def t_def)
  have tp: "0 < t" using pos fin by (simp add: t_def enn2real_positive_iff)
  have T: "?T = ennreal t" using fin by (simp add: t_def)
  have g: "sde_good_md x b \<sigma> H u w" using pos by (simp add: sde_T_md_pos)
  have lim: "(?Y \<longlongrightarrow> ?Y t) (at_left t)" using r T by (simp add: sde_reach_md_def)
  have Yt: "?Y t \<in> closure ?G" using sde_Y_md_closure[OF g r] x by (simp add: u_def)
  have interior: "ennreal s < ?T" if "0 < s" "s < t" for s
    using that by (simp add: T ennreal_lessI)
  have "eventually (\<lambda>s. 0 < s \<and> s < t) (at_left t)"
    using tp by (auto simp: eventually_at_left intro!: exI[of _ 0])
  then have evG: "eventually (\<lambda>s. ?Y s \<in> closure ?G) (at_left t)"
  proof (rule eventually_mono)
    fix s assume s: "0 < s \<and> s < t"
    have "H (put\<^bsub>x\<^esub> u (?Y s))" using sde_Y_md_domain[of s x b \<sigma> H u w] s interior[of s] by simp
    then show "?Y s \<in> closure ?G" using x by (intro closure_subset[THEN subsetD]) (simp add: u_def)
  qed
  have "((\<lambda>s. f (?Y s)) \<longlongrightarrow> f (?Y t)) (at_left t)"
    by (rule continuous_on_tendsto_compose[OF f lim Yt evG])
  from order_tendstoD(1)[OF this gt] have "eventually (\<lambda>s. c < f (?Y s)) (at_left t)" .
  then obtain b where b: "b < t" "\<And>s. b < s \<Longrightarrow> s < t \<Longrightarrow> c < f (?Y s)"
    using tp by (subst (asm) eventually_at_left[of 0 t]) auto
  have "max (max 0 a) b < t" using a b tp by simp
  then obtain q where q: "q \<in> \<rat>" "max (max 0 a) b < q" "q < t" by (rule Rats_between)
  then have gtq: "0 < q" "a < q" "c < f (?Y q)" by (auto intro: b(2))
  show thesis by (rule that[OF q(1) _ q(3) interior[OF gtq(1) q(3)] gtq(3)]) (use gtq in simp)
qed

end

end

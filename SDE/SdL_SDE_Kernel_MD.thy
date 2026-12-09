theory SdL_SDE_Kernel_MD
  imports SdL_SDE_MD SdL_SDE_sem "Ito_Integral.Ito_Param_Ville_Random"
begin

section \<open>Measurable data for Euclidean coordinate SDEs\<close>

definition sde_meas_md :: "'s measure \<Rightarrow> ('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow>
    ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i::finite \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> bool" where
  "sde_meas_md S x b \<sigma> H \<longleftrightarrow>
    (\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<and>
    b \<in> borel_measurable S \<and> (\<forall>i. (\<lambda>k. \<sigma> k i) \<in> borel_measurable S) \<and>
    {k \<in> space S. H k} \<in> sets S \<and>
    (\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel) \<and>
    get\<^bsub>x\<^esub> \<in> borel_measurable S"

lemma sde_meas_md_real:
  "sde_meas_md S x b (\<lambda>k (_::unit). \<sigma> k) H \<longleftrightarrow> sde_meas S x b \<sigma> H"
  by (simp add: sde_meas_md_def sde_meas_def)

section \<open>The several-driver Euclidean SDE program\<close>

locale sdl_multi_brownian = sdl_filtered M F S + rmb: relative_multi_brownian M F W
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process" and S :: "'s measure"

context sdl_multi_brownian
begin

lemma sde_param_coeffs_md:
  fixes i :: 'i
  assumes co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" and m: "sde_meas_md S x b \<sigma> H"
  shows "relative_brownian_motion.ito_lsde_param_coeffs S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)})
    (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
proof -
  interpret B: relative_brownian_motion "W i" F by (rule rmb.component)
  have putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" and bm: "b \<in> borel_measurable S"
    and sm: "(\<lambda>k. \<sigma> k i) \<in> borel_measurable S" and Hm: "{k \<in> space S. H k} \<in> sets S"
    and dm: "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using m unfolding sde_meas_md_def by blast+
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
  have sm': "(\<lambda>(k, v). \<sigma> (put\<^bsub>x\<^esub> k v) i) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using measurable_compose[OF putm sm] by (simp add: case_prod_beta')
  show ?thesis
    unfolding B.ito_lsde_param_coeffs_def
  proof (intro conjI ballI)
    fix k assume "k \<in> space S"
    show "open {v. H (put\<^bsub>x\<^esub> k v)}" using op unfolding sde_open_def by blast
    show "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
      by (rule sde_coeffs_md_ito_lsde[OF co])
  next
    show "{(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}} \<in> sets (S \<Otimes>\<^sub>M borel)" by (rule graph)
    show "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)" by (rule dm)
    show "(\<lambda>(k, v). b (put\<^bsub>x\<^esub> k v)) \<in> borel_measurable
        (restrict_space (S \<Otimes>\<^sub>M borel) {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}})"
      by (rule measurable_restrict_space1[OF bm'])
    show "(\<lambda>(k, v). \<sigma> (put\<^bsub>x\<^esub> k v) i) \<in> borel_measurable
        (restrict_space (S \<Otimes>\<^sub>M borel) {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}})"
      by (rule measurable_restrict_space1[OF sm'])
  qed
qed


text \<open>A single slice needs no measurable structure on the state space. Its open domain
  and continuous coefficients suffice for the unit-parameter family.\<close>

lemma sde_slice_param_coeffs_md:
  fixes i :: 'i
  assumes co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  shows "relative_brownian_motion.ito_lsde_param_coeffs (count_space (UNIV :: unit set))
    (\<lambda>_. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
proof -
  interpret B: relative_brownian_motion "W i" F by (rule rmb.component)
  let ?P = "count_space (UNIV :: unit set)"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
  let ?b = "\<lambda>v. b (put\<^bsub>x\<^esub> k v)" and ?s = "\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i"
  let ?B = "?P \<Otimes>\<^sub>M borel"
  let ?Q = "restrict_space ?B {(p, v). p \<in> space ?P \<and> v \<in> ?G}"
  have G: "open ?G" using op unfolding sde_open_def by blast
  have cm: "continuous_on ?G ?b" "continuous_on ?G ?s" using co unfolding sde_coeffs_md_def by blast+
  have Gm: "?G \<in> sets borel" using G by simp
  have snd: "snd \<in> ?B \<rightarrow>\<^sub>M borel" by measurable
  have graph: "{(p, v). p \<in> space ?P \<and> v \<in> ?G} \<in> sets ?B"
    using measurable_sets[OF snd Gm] by (simp add: space_pair_measure vimage_def Int_def case_prod_unfold)
  have dm: "(\<lambda>v. infdist v (- ?G)) \<in> borel_measurable borel" by measurable
  have sndG: "snd \<in> ?Q \<rightarrow>\<^sub>M restrict_space borel ?G"
    by (rule measurable_restrict_space3[OF snd]) (auto simp: case_prod_unfold)
  show ?thesis
    unfolding B.ito_lsde_param_coeffs_def
    using graph G sde_coeffs_md_ito_lsde[OF co, of k i] measurable_compose[OF snd dm]
      measurable_compose[OF sndG borel_measurable_continuous_on_restrict[OF cm(1)]]
      measurable_compose[OF sndG borel_measurable_continuous_on_restrict[OF cm(2)]]
    by (simp add: case_prod_unfold)
qed

section \<open>Selection in the Brownian natural filtration\<close>

text \<open>Ambient solution properties and joint natural measurability belong to the same pair.
  This selector is used both for the state-parametric family and for a unit-parameter slice.\<close>

definition sde_kernel_md :: "'p measure \<Rightarrow> ('p \<Rightarrow> 'v::euclidean_space set) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'i \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<times> ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal)" where
  "sde_kernel_md P G b \<sigma> = (SOME K. rmb.natural_kernel_multi_md P G b \<sigma> (fst K) (snd K))"

lemma sde_kernel_md:
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows flow: "rmb.ito_lsde_param_flow_multi_md P G b \<sigma> (fst K) (snd K)"
    and prog: "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z))"
    and stop: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
proof -
  let ?ok = "\<lambda>K. rmb.ito_lsde_param_flow_multi_md P G b \<sigma> (fst K) (snd K) \<and>
    relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z)) \<and>
    (\<forall>t\<ge>0. {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M rmb.multi_past t))"
  obtain \<Phi> \<zeta> where "?ok (\<Phi>, \<zeta>)"
    by (rule rmb.ito_lsde_param_flow_multi_md_exists_natural[OF co]) fastforce
  then have "?ok K" unfolding K_def sde_kernel_md_def by (rule someI)
  then show "rmb.ito_lsde_param_flow_multi_md P G b \<sigma> (fst K) (snd K)"
    "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z))"
    "\<And>t. 0 \<le> t \<Longrightarrow> {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)" by blast+
qed

lemma sde_kernel_md_left_measurable:
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "(\<lambda>((p, v), w). pflow_left (fst K) (snd K) p v w) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M rmb.multi_natural_future)"
  unfolding K_def
  by (rule rmb.natural_kernel_multi_md_data(5)[OF co sde_kernel_md(2,3)[where P=P and G=G and b=b and \<sigma>=\<sigma>, OF co]])

text \<open>Restrictions of the selected family to one parameter, before time regularisation.\<close>

lemma sde_kernel_md_section:
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)" and p: "p \<in> space P"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past borel (fst K p)"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {(v, w). w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets (borel \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
    and "\<And>v. v \<notin> G p \<Longrightarrow> (\<forall>t w. fst K p v t w = v) \<and> (\<forall>w. snd K p v w = 0)"
proof -
  note ker = sde_kernel_md[where P=P and G=G and b=b and \<sigma>=\<sigma>, OF co, folded K_def]
  interpret N: relative_multi_brownian M rmb.multi_past W by (rule rmb.relative_multi_brownian_multi_past)
  interpret NB: relative_brownian_motion "W (undefined::'i)" rmb.multi_past by (rule N.component)
  interpret NA: filtered_probability_space M "ito_augment M rmb.multi_past"
    by (rule N.ito_augment_filtered_probability_space)
  have lift: "(\<lambda>z. ((p, fst z), snd z)) \<in> borel \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A" for A
    using p by measurable
  show "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past borel (fst K p)"
    unfolding NB.ito_param_progressive_def rmb.source
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    from ker(2) t have "(\<lambda>(z, s, w). fst K (fst z) (snd z) s w) \<in>
        borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
      unfolding NB.ito_param_progressive_def rmb.source by blast
    from measurable_compose[OF lift this] show "(\<lambda>(v, s, w). fst K p v s w) \<in>
        borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
      by (simp add: case_prod_unfold)
  qed
  fix t :: real assume t: "0 \<le> t"
  show "{(v, w). w \<in> space M \<and> snd K p v w \<le> ennreal t} \<in> sets (borel \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
  proof -
    let ?A = "ito_augment M rmb.multi_past t"
    let ?E = "{((q, v), w). q \<in> space P \<and> w \<in> space M \<and> snd K q v w \<le> ennreal t}"
    have "(\<lambda>z. ((p, fst z), snd z)) -` ?E \<inter> space (borel \<Otimes>\<^sub>M ?A) =
        {(v, w). w \<in> space M \<and> snd K p v w \<le> ennreal t}"
      using p by (auto simp: space_pair_measure NA.space_F)
    then show ?thesis using measurable_sets[OF lift ker(3)[OF t]] by simp
  qed
next
  fix v assume "v \<notin> G p"
  then show "(\<forall>t w. fst K p v t w = v) \<and> (\<forall>w. snd K p v w = 0)"
    using sde_kernel_md(1)[where P=P and G=G and b=b and \<sigma>=\<sigma>, OF co, folded K_def] unfolding rmb.ito_lsde_param_flow_multi_md_def by blast
qed

lemma sde_kernel_md_section_good_AE:
  assumes co: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs P G b (\<lambda>p. \<sigma> p i)" and p: "p \<in> space P" and v: "v \<in> G p"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "\<exists>Y Z. rmb.ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. v) Y Z \<and>
    (AE w in M. snd K p v w = Z w \<and>
      pflow_good (\<lambda>_::unit. G p) (\<lambda>_. fst K p) (\<lambda>_. snd K p) () v w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (\<lambda>_::unit. fst K p) () v t w = Y t w))"
proof -
  obtain Y Z where props: "rmb.ito_lsde_props_multi_md (G p) (b p) (\<sigma> p) (\<lambda>_. v) Y Z"
    and ae: "AE w in M. snd K p v w = Z w \<and> (\<forall>t\<ge>0. fst K p v t w = Y t w) \<and>
      pflow_good G (fst K) (snd K) p v w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (fst K) p v t w = Y t w)"
    by (rule rmb.ito_lsde_param_flow_multi_md_good_AE[OF co sde_kernel_md(1)[where P=P and G=G and b=b and \<sigma>=\<sigma>, OF co, folded K_def] p v])
  have good: "pflow_good (\<lambda>_::unit. G p) (\<lambda>_. fst K p) (\<lambda>_. snd K p) () v w =
      pflow_good G (fst K) (snd K) p v w" for w
    by (simp only: pflow_good_def pflow_cert_def pflow_reg_def)
  have reg: "pflow_reg (\<lambda>_::unit. fst K p) () v t w = pflow_reg (fst K) p v t w" for t w
    by (simp only: pflow_reg_def)
  show ?thesis
  proof (intro exI conjI, rule props)
    from ae show "AE w in M. snd K p v w = Z w \<and>
      pflow_good (\<lambda>_::unit. G p) (\<lambda>_. fst K p) (\<lambda>_. snd K p) () v w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (\<lambda>_::unit. fst K p) () v t w = Y t w)"
      unfolding good reg by eventually_elim blast
  qed
qed

text \<open>The slice parameter is the state with its moving coordinate set to zero.
  If no measurable family is available at that parameter, only the sliced data are passed
  to the unit-parameter selector. Neither choice selects separately for each start.\<close>

abbreviation sde_use_param_md where
  "sde_use_param_md x b \<sigma> H k \<equiv> sde_meas_md S x b \<sigma> H \<and> put\<^bsub>x\<^esub> k 0 \<in> space S"

definition sde_slice_kernel_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    ('v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<times> ('v \<Rightarrow> 'a \<Rightarrow> ennreal)" where
  "sde_slice_kernel_md x b \<sigma> H k =
    (if sde_use_param_md x b \<sigma> H k then
      let K = sde_kernel_md S (\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)})
        (\<lambda>p v. b (put\<^bsub>x\<^esub> p v)) (\<lambda>p i v. \<sigma> (put\<^bsub>x\<^esub> p v) i); p = put\<^bsub>x\<^esub> k 0
      in (fst K p, snd K p)
    else
      let K = sde_kernel_md (count_space UNIV) (\<lambda>_. {v. H (put\<^bsub>x\<^esub> k v)})
        (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ i v. \<sigma> (put\<^bsub>x\<^esub> k v) i)
      in (fst K (), snd K ()))"

lemma sde_slice_kernel_md_put:
  "vwb_lens x \<Longrightarrow> sde_slice_kernel_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) = sde_slice_kernel_md x b \<sigma> H k"
  by (simp add: sde_slice_kernel_md_def Let_def)

lemma sde_slice_kernel_md_unit:
  fixes k :: "'s"
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs (count_space UNIV) (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)})
      (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
    and "rmb.natural_kernel_multi_md (count_space UNIV) (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)})
      (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ i v. \<sigma> (put\<^bsub>x\<^esub> k v) i) (\<lambda>_. fst K) (\<lambda>_. snd K)"
proof -
  let ?U = "count_space (UNIV :: unit set)"
  let ?G = "\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)}"
  let ?b = "\<lambda>p v. b (put\<^bsub>x\<^esub> p v)" and ?s = "\<lambda>p i v. \<sigma> (put\<^bsub>x\<^esub> p v) i"
  show cu: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k i)"
    by (rule sde_slice_param_coeffs_md[OF co op])
  show "rmb.natural_kernel_multi_md ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k) (\<lambda>_. fst K) (\<lambda>_. snd K)"
  proof (cases "sde_use_param_md x b \<sigma> H k")
    case True
    let ?p = "put\<^bsub>x\<^esub> k 0"
    let ?Q = "?U \<Otimes>\<^sub>M borel" and ?P = "S \<Otimes>\<^sub>M borel"
    let ?L = "sde_kernel_md S ?G ?b ?s"
    have p: "?p \<in> space S" and m: "sde_meas_md S x b \<sigma> H" using True by simp_all
    have K: "K = (fst ?L ?p, snd ?L ?p)" using True by (simp add: K_def sde_slice_kernel_md_def Let_def)
    have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs S ?G ?b (\<lambda>p. ?s p i)"
      by (rule sde_param_coeffs_md[OF co op m])
    note ker = sde_kernel_md[where P = S and G = ?G and b = ?b and \<sigma> = ?s, OF pc]
    interpret B0: relative_brownian_motion "W (undefined::'i)" F by (rule rmb.component)
    have ca: "rmb.multi_param_progressive ?P (\<lambda>z. fst ?L (fst z) (snd z))"
      and sa: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, v), w). p \<in> space S \<and> w \<in> space M \<and> snd ?L p v w \<le> ennreal t}
        \<in> sets (?P \<Otimes>\<^sub>M ito_augment M F t)"
      using ker(1) unfolding rmb.ito_lsde_param_flow_multi_md_def by blast+
    have lift: "(\<lambda>z. ((?p, snd (fst z)), snd z)) \<in> ?Q \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M ?P \<Otimes>\<^sub>M A" for A
      using p by measurable
    have prog: "(\<lambda>(z, s, w). fst K (snd z) s w) \<in> borel_measurable (?Q \<Otimes>\<^sub>M C)"
      if "(\<lambda>(z, s, w). fst ?L (fst z) (snd z) s w) \<in> borel_measurable (?P \<Otimes>\<^sub>M C)" for C
      using measurable_compose[OF lift that] by (simp add: K case_prod_unfold)
    have stop: "{((u, v), w). u \<in> space ?U \<and> w \<in> space M \<and> snd K v w \<le> ennreal t} \<in> sets (?Q \<Otimes>\<^sub>M A)"
      if "space A = space M"
        "{((p, v), w). p \<in> space S \<and> w \<in> space M \<and> snd ?L p v w \<le> ennreal t} \<in> sets (?P \<Otimes>\<^sub>M A)" for A t
    proof -
      have eq: "(\<lambda>z. ((?p, snd (fst z)), snd z)) -`
          {((p, v), w). p \<in> space S \<and> w \<in> space M \<and> snd ?L p v w \<le> ennreal t} \<inter> space (?Q \<Otimes>\<^sub>M A) =
          {((u, v), w). u \<in> space ?U \<and> w \<in> space M \<and> snd K v w \<le> ennreal t}"
        by (rule set_eqI, rename_tac z, case_tac z) (auto simp: K p that(1) space_pair_measure case_prod_unfold)
      show ?thesis using measurable_sets[OF lift that(2)] unfolding eq .
    qed
    interpret N: relative_multi_brownian M rmb.multi_past W by (rule rmb.relative_multi_brownian_multi_past)
    interpret NB: relative_brownian_motion "W (undefined::'i)" rmb.multi_past by (rule N.component)
    interpret NA: filtered_probability_space M "ito_augment M rmb.multi_past"
      by (rule N.ito_augment_filtered_probability_space)
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have prog_a: "rmb.multi_param_progressive ?Q (\<lambda>z. fst K (snd z))"
      using ca unfolding B0.ito_param_progressive_def rmb.source by (blast intro: prog)
    have prog_n: "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past ?Q (\<lambda>z. fst K (snd z))"
      using ker(2) unfolding NB.ito_param_progressive_def rmb.source by (blast intro: prog)
    have pp: "put\<^bsub>x\<^esub> ?p v = put\<^bsub>x\<^esub> k v" for v using x by simp
    have total: "(\<forall>t w. fst ?L ?p v t w = v) \<and> (\<forall>w. snd ?L ?p v w = 0)" if "v \<notin> ?G k" for v
    proof -
      have "v \<notin> ?G ?p" using that by (simp add: pp)
      then show ?thesis using ker(1) unfolding rmb.ito_lsde_param_flow_multi_md_def by blast
    qed
    have sol: "\<exists>Y Z. rmb.ito_lsde_props_multi_md (?G ?p) (?b ?p) (?s ?p) (\<lambda>_. v) Y Z \<and>
          (AE w in M. snd ?L ?p v w = Z w \<and> (\<forall>t\<ge>0. fst ?L ?p v t w = Y t w))" if "v \<in> ?G k" for v
    proof -
      have "v \<in> ?G ?p" using that by (simp add: pp)
      then show ?thesis using ker(1) p unfolding rmb.ito_lsde_param_flow_multi_md_def by blast
    qed
    have flow: "rmb.ito_lsde_param_flow_multi_md ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k) (\<lambda>_. fst K) (\<lambda>_. snd K)"
      unfolding rmb.ito_lsde_param_flow_multi_md_def
    proof (intro conjI allI impI ballI)
      show "rmb.multi_param_progressive ?Q (\<lambda>z. fst K (snd z))" by (rule prog_a)
      show "{((u, v), w). u \<in> space ?U \<and> w \<in> space M \<and> snd K v w \<le> ennreal t}
          \<in> sets (?Q \<Otimes>\<^sub>M ito_augment M F t)" if "0 \<le> t" for t
        by (rule stop[OF Aug.space_F sa[OF that]])
      show "fst K v t w = v" "snd K v w = 0" if "v \<notin> ?G k" for v t w
        using total[OF that] by (auto simp: K)
      show "\<exists>Y Z. rmb.ito_lsde_props_multi_md (?G k) (?b k) (?s k) (\<lambda>_. v) Y Z \<and>
          (AE w in M. snd K v w = Z w \<and> (\<forall>t\<ge>0. fst K v t w = Y t w))" if "v \<in> ?G k" for v
        using sol[OF that] by (simp add: K pp)
    qed
    show ?thesis using flow prog_n stop[OF NA.space_F ker(3)] by blast
  next
    case False
    let ?L = "sde_kernel_md ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k)"
    have K: "K = (fst ?L (), snd ?L ())" unfolding K_def sde_slice_kernel_md_def
      by (simp only: False if_False Let_def)
    have eq: "(\<lambda>_::unit. fst K) = fst ?L" "(\<lambda>_::unit. snd K) = snd ?L"
      by (auto simp: K fun_eq_iff)
    show ?thesis using sde_kernel_md[where P = ?U and G = "\<lambda>_. ?G k" and b = "\<lambda>_. ?b k" and \<sigma> = "\<lambda>_. ?s k", OF cu] unfolding eq[symmetric] by blast
  qed
qed

lemma sde_slice_kernel_md_natural:
  fixes k :: "'s"
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past borel (fst K)"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {(v, w). w \<in> space M \<and> snd K v w \<le> ennreal t}
      \<in> sets (borel \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
    and "\<And>v. \<not> H (put\<^bsub>x\<^esub> k v) \<Longrightarrow> (\<forall>t w. fst K v t w = v) \<and> (\<forall>w. snd K v w = 0)"
proof -
  let ?G = "\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)}" and ?b = "\<lambda>p v. b (put\<^bsub>x\<^esub> p v)" and ?s = "\<lambda>p i v. \<sigma> (put\<^bsub>x\<^esub> p v) i"
  let ?p = "put\<^bsub>x\<^esub> k 0"
  have "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past borel (fst K) \<and>
    (\<forall>t\<ge>0. {(v, w). w \<in> space M \<and> snd K v w \<le> ennreal t} \<in> sets (borel \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)) \<and>
    (\<forall>v. v \<notin> ?G k \<longrightarrow> (\<forall>t w. fst K v t w = v) \<and> (\<forall>w. snd K v w = 0))"
  proof (cases "sde_use_param_md x b \<sigma> H k")
    case True
    then have p: "?p \<in> space S" and m: "sde_meas_md S x b \<sigma> H" by simp_all
    have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs S ?G ?b (\<lambda>p. ?s p i)"
      by (rule sde_param_coeffs_md[OF co op m])
    note sec = sde_kernel_md_section[OF pc p]
    show ?thesis using True x sec by (auto simp: K_def sde_slice_kernel_md_def Let_def)
  next
    case False
    have p: "() \<in> space (count_space UNIV)" by simp
    have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs (count_space (UNIV :: unit set)) (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k i)"
      by (rule sde_slice_param_coeffs_md[OF co op])
    note sec = sde_kernel_md_section[OF pc p]
    show ?thesis using False sec by (auto simp: K_def sde_slice_kernel_md_def Let_def)
  qed
  then show "relative_brownian_motion.ito_param_progressive (W (undefined::'i)) rmb.multi_past borel (fst K)"
    "\<And>t. 0 \<le> t \<Longrightarrow> {(v, w). w \<in> space M \<and> snd K v w \<le> ennreal t}
      \<in> sets (borel \<Otimes>\<^sub>M ito_augment M rmb.multi_past t)"
    "\<And>v. \<not> H (put\<^bsub>x\<^esub> k v) \<Longrightarrow> (\<forall>t w. fst K v t w = v) \<and> (\<forall>w. snd K v w = 0)" by blast+
qed

lemma sde_slice_kernel_md_good_AE:
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
    and v: "H (put\<^bsub>x\<^esub> k v)"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "\<exists>Y Z. rmb.ito_lsde_props_multi_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>u. b (put\<^bsub>x\<^esub> k u))
    (\<lambda>i u. \<sigma> (put\<^bsub>x\<^esub> k u) i) (\<lambda>_. v) Y Z \<and>
    (AE w in M. snd K v w = Z w \<and>
      pflow_good (\<lambda>_::unit. {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>_. fst K) (\<lambda>_. snd K) () v w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (\<lambda>_::unit. fst K) () v t w = Y t w))"
proof (cases "sde_use_param_md x b \<sigma> H k")
  case True
  let ?p = "put\<^bsub>x\<^esub> k 0"
  have p: "?p \<in> space S" and m: "sde_meas_md S x b \<sigma> H" using True by simp_all
  have vp: "v \<in> {u. H (put\<^bsub>x\<^esub> ?p u)}" using x v by simp
  have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs S (\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)})
      (\<lambda>p v. b (put\<^bsub>x\<^esub> p v)) (\<lambda>p v. \<sigma> (put\<^bsub>x\<^esub> p v) i)"
    by (rule sde_param_coeffs_md[OF co op m])
  show ?thesis
    using sde_kernel_md_section_good_AE[OF pc p vp] True x
    by (simp add: K_def sde_slice_kernel_md_def Let_def)
next
  case False
  have p: "() \<in> space (count_space UNIV)" and v': "v \<in> {u. H (put\<^bsub>x\<^esub> k u)}" using v by simp_all
  have pc: "\<And>i. relative_brownian_motion.ito_lsde_param_coeffs (count_space UNIV) (\<lambda>_::unit. {u. H (put\<^bsub>x\<^esub> k u)})
      (\<lambda>_ u. b (put\<^bsub>x\<^esub> k u)) (\<lambda>_ u. \<sigma> (put\<^bsub>x\<^esub> k u) i)"
    by (rule sde_slice_param_coeffs_md[OF co op])
  show ?thesis
    using sde_kernel_md_section_good_AE[OF pc p v']
    by (simp only: K_def sde_slice_kernel_md_def False if_False Let_def fst_conv snd_conv)
qed

end

context sdl_brownian
begin

lemma sde_param_coeffs_md:
  assumes co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H" and m: "sde_meas_md S x b \<sigma> H"
  shows "ito_lsde_param_coeffs S (\<lambda>k. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>k v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>k v. \<sigma> (put\<^bsub>x\<^esub> k v) ())"
proof -
  have putm: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" and bm: "b \<in> borel_measurable S"
    and sm: "(\<lambda>k. \<sigma> k ()) \<in> borel_measurable S" and Hm: "{k \<in> space S. H k} \<in> sets S"
    and dm: "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using m unfolding sde_meas_md_def by blast+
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
  have sm': "(\<lambda>(k, v). \<sigma> (put\<^bsub>x\<^esub> k v) ()) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    using measurable_compose[OF putm sm] by (simp add: case_prod_beta')
  show ?thesis
    unfolding ito_lsde_param_coeffs_def
  proof (intro conjI ballI)
    fix k assume "k \<in> space S"
    show "open {v. H (put\<^bsub>x\<^esub> k v)}" using op unfolding sde_open_def by blast
    show "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ())"
      by (rule sde_coeffs_md_ito_lsde[OF co])
  next
    show "{(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}} \<in> sets (S \<Otimes>\<^sub>M borel)" by (rule graph)
    show "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)" by (rule dm)
    show "(\<lambda>(k, v). b (put\<^bsub>x\<^esub> k v)) \<in> borel_measurable
        (restrict_space (S \<Otimes>\<^sub>M borel) {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}})"
      by (rule measurable_restrict_space1[OF bm'])
    show "(\<lambda>(k, v). \<sigma> (put\<^bsub>x\<^esub> k v) ()) \<in> borel_measurable
        (restrict_space (S \<Otimes>\<^sub>M borel) {(k, v). k \<in> space S \<and> v \<in> {u. H (put\<^bsub>x\<^esub> k u)}})"
      by (rule measurable_restrict_space1[OF sm'])
  qed
qed


text \<open>A single slice needs no measurable structure on the state space. Its open domain
  and continuous coefficients suffice for the unit-parameter family.\<close>

lemma sde_slice_param_coeffs_md:
  assumes co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  shows "ito_lsde_param_coeffs (count_space (UNIV :: unit set))
    (\<lambda>_. {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) ())"
proof -
  let ?P = "count_space (UNIV :: unit set)"
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
  let ?b = "\<lambda>v. b (put\<^bsub>x\<^esub> k v)" and ?s = "\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) ()"
  let ?B = "?P \<Otimes>\<^sub>M borel"
  let ?Q = "restrict_space ?B {(p, v). p \<in> space ?P \<and> v \<in> ?G}"
  have G: "open ?G" using op unfolding sde_open_def by blast
  have cm: "continuous_on ?G ?b" "continuous_on ?G ?s" using co unfolding sde_coeffs_md_def by blast+
  have Gm: "?G \<in> sets borel" using G by simp
  have snd: "snd \<in> ?B \<rightarrow>\<^sub>M borel" by measurable
  have graph: "{(p, v). p \<in> space ?P \<and> v \<in> ?G} \<in> sets ?B"
    using measurable_sets[OF snd Gm] by (simp add: space_pair_measure vimage_def Int_def case_prod_unfold)
  have dm: "(\<lambda>v. infdist v (- ?G)) \<in> borel_measurable borel" by measurable
  have sndG: "snd \<in> ?Q \<rightarrow>\<^sub>M restrict_space borel ?G"
    by (rule measurable_restrict_space3[OF snd]) (auto simp: case_prod_unfold)
  show ?thesis
    unfolding ito_lsde_param_coeffs_def
    using graph G sde_coeffs_md_ito_lsde[OF co, of k "()"] measurable_compose[OF snd dm]
      measurable_compose[OF sndG borel_measurable_continuous_on_restrict[OF cm(1)]]
      measurable_compose[OF sndG borel_measurable_continuous_on_restrict[OF cm(2)]]
    by (simp add: case_prod_unfold)
qed

section \<open>Selection in the Brownian natural filtration\<close>

text \<open>Ambient solution properties and joint natural measurability belong to the same pair.
  This selector is used both for the state-parametric family and for a unit-parameter slice.\<close>

definition sde_kernel_md :: "'p measure \<Rightarrow> ('p \<Rightarrow> 'v::euclidean_space set) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('p \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow>
    ('p \<Rightarrow> 'v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<times> ('p \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> ennreal)" where
  "sde_kernel_md P G b \<sigma> = (SOME K.
    ito_lsde_param_flow_md P G b \<sigma> (fst K) (snd K) \<and>
    natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z)) \<and>
    (\<forall>t\<ge>0. {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t)))"

lemma sde_kernel_md:
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows flow: "ito_lsde_param_flow_md P G b \<sigma> (fst K) (snd K)"
    and prog: "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z))"
    and stop: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t)"
proof -
  let ?ok = "\<lambda>K. ito_lsde_param_flow_md P G b \<sigma> (fst K) (snd K) \<and>
    natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z)) \<and>
    (\<forall>t\<ge>0. {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t))"
  obtain \<Phi> \<zeta> where "?ok (\<Phi>, \<zeta>)"
    by (rule ito_lsde_param_flow_md_exists_natural[OF co]) fastforce
  then have "?ok K" unfolding K_def sde_kernel_md_def by (rule someI)
  then show "ito_lsde_param_flow_md P G b \<sigma> (fst K) (snd K)"
    "natural_driver.ito_param_progressive (P \<Otimes>\<^sub>M borel) (\<lambda>z. fst K (fst z) (snd z))"
    "\<And>t. 0 \<le> t \<Longrightarrow> {((p, v), w). p \<in> space P \<and> w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_augment M past t)" by blast+
qed

lemma sde_kernel_md_left_measurable:
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "(\<lambda>((p, v), w). pflow_left (fst K) (snd K) p v w) \<in>
    borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M ito_natural_future)"
  unfolding K_def by (rule pflow_left_natural_future_measurable[OF co sde_kernel_md(2,3)[OF co]])

text \<open>Restrictions of the selected family to one parameter, before time regularisation.\<close>

lemma sde_kernel_md_section:
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>" and p: "p \<in> space P"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "natural_driver.ito_param_progressive borel (fst K p)"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {(v, w). w \<in> space M \<and> snd K p v w \<le> ennreal t}
      \<in> sets (borel \<Otimes>\<^sub>M ito_augment M past t)"
    and "\<And>v. v \<notin> G p \<Longrightarrow> (\<forall>t w. fst K p v t w = v) \<and> (\<forall>w. snd K p v w = 0)"
proof -
  note ker = sde_kernel_md[OF co, folded K_def]
  have lift: "(\<lambda>z. ((p, fst z), snd z)) \<in> borel \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M (P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M A" for A
    using p by measurable
  show "natural_driver.ito_param_progressive borel (fst K p)"
    unfolding natural_driver.ito_param_progressive_def
  proof (intro allI impI)
    fix t :: real assume t: "0 \<le> t"
    from ker(2) t have "(\<lambda>(z, s, w). fst K (fst z) (snd z) s w) \<in>
        borel_measurable ((P \<Otimes>\<^sub>M borel) \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M past t)"
      unfolding natural_driver.ito_param_progressive_def by blast
    from measurable_compose[OF lift this] show "(\<lambda>(v, s, w). fst K p v s w) \<in>
        borel_measurable (borel \<Otimes>\<^sub>M restrict_space borel {0..t} \<Otimes>\<^sub>M ito_augment M past t)"
      by (simp add: case_prod_unfold)
  qed
  fix t :: real assume t: "0 \<le> t"
  show "{(v, w). w \<in> space M \<and> snd K p v w \<le> ennreal t} \<in> sets (borel \<Otimes>\<^sub>M ito_augment M past t)"
  proof -
    interpret N: relative_brownian_motion W "ito_augment M past"
      by (rule natural_driver.relative_brownian_motion_ito_augment)
    let ?A = "ito_augment M past t"
    let ?E = "{((q, v), w). q \<in> space P \<and> w \<in> space M \<and> snd K q v w \<le> ennreal t}"
    have "(\<lambda>z. ((p, fst z), snd z)) -` ?E \<inter> space (borel \<Otimes>\<^sub>M ?A) =
        {(v, w). w \<in> space M \<and> snd K p v w \<le> ennreal t}"
      using p by (auto simp: space_pair_measure N.space_F)
    then show ?thesis using measurable_sets[OF lift ker(3)[OF t]] by simp
  qed
next
  fix v assume "v \<notin> G p"
  then show "(\<forall>t w. fst K p v t w = v) \<and> (\<forall>w. snd K p v w = 0)"
    using sde_kernel_md(1)[OF co, folded K_def] unfolding ito_lsde_param_flow_md_def by blast
qed

lemma sde_kernel_md_section_good_AE:
  assumes co: "ito_lsde_param_coeffs P G b \<sigma>" and p: "p \<in> space P" and v: "v \<in> G p"
  defines "K \<equiv> sde_kernel_md P G b \<sigma>"
  shows "\<exists>Y Z. ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. v) Y Z \<and>
    (AE w in M. snd K p v w = Z w \<and>
      pflow_good (\<lambda>_::unit. G p) (\<lambda>_. fst K p) (\<lambda>_. snd K p) () v w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (\<lambda>_::unit. fst K p) () v t w = Y t w))"
proof -
  obtain Y Z where props: "ito_lsde_props_md (G p) (b p) (\<sigma> p) (\<lambda>_. v) Y Z"
    and ae: "AE w in M. snd K p v w = Z w \<and> (\<forall>t\<ge>0. fst K p v t w = Y t w) \<and>
      pflow_good G (fst K) (snd K) p v w \<and> (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (fst K) p v t w = Y t w)"
    by (rule ito_lsde_param_flow_md_good_AE[OF co sde_kernel_md(1)[OF co, folded K_def] p v])
  have good: "pflow_good (\<lambda>_::unit. G p) (\<lambda>_. fst K p) (\<lambda>_. snd K p) () v w =
      pflow_good G (fst K) (snd K) p v w" for w
    by (simp only: pflow_good_def pflow_cert_def pflow_reg_def)
  have reg: "pflow_reg (\<lambda>_::unit. fst K p) () v t w = pflow_reg (fst K) p v t w" for t w
    by (simp only: pflow_reg_def)
  show ?thesis
  proof (intro exI conjI, rule props)
    from ae show "AE w in M. snd K p v w = Z w \<and>
      pflow_good (\<lambda>_::unit. G p) (\<lambda>_. fst K p) (\<lambda>_. snd K p) () v w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (\<lambda>_::unit. fst K p) () v t w = Y t w)"
      unfolding good reg by eventually_elim blast
  qed
qed

text \<open>The slice parameter is the state with its moving coordinate set to zero.
  If no measurable family is available at that parameter, only the sliced data are passed
  to the unit-parameter selector. Neither choice selects separately for each start.\<close>

abbreviation sde_use_param_md where
  "sde_use_param_md x b \<sigma> H k \<equiv> sde_meas_md S x b \<sigma> H \<and> put\<^bsub>x\<^esub> k 0 \<in> space S"

definition sde_slice_kernel_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow>
    ('v \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> 'v) \<times> ('v \<Rightarrow> 'a \<Rightarrow> ennreal)" where
  "sde_slice_kernel_md x b \<sigma> H k =
    (if sde_use_param_md x b \<sigma> H k then
      let K = sde_kernel_md S (\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)})
        (\<lambda>p v. b (put\<^bsub>x\<^esub> p v)) (\<lambda>p v. \<sigma> (put\<^bsub>x\<^esub> p v) ()); p = put\<^bsub>x\<^esub> k 0
      in (fst K p, snd K p)
    else
      let K = sde_kernel_md (count_space UNIV) (\<lambda>_. {v. H (put\<^bsub>x\<^esub> k v)})
        (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) ())
      in (fst K (), snd K ()))"

lemma sde_slice_kernel_md_put:
  "vwb_lens x \<Longrightarrow> sde_slice_kernel_md x b \<sigma> H (put\<^bsub>x\<^esub> k v) = sde_slice_kernel_md x b \<sigma> H k"
  by (simp add: sde_slice_kernel_md_def Let_def)

lemma sde_slice_kernel_md_unit:
  fixes k :: "'s"
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "ito_lsde_param_coeffs (count_space UNIV) (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)})
      (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) ())"
    and "natural_kernel_md (count_space UNIV) (\<lambda>_::unit. {v. H (put\<^bsub>x\<^esub> k v)})
      (\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v) ()) (\<lambda>_. fst K) (\<lambda>_. snd K)"
proof -
  let ?U = "count_space (UNIV :: unit set)"
  let ?G = "\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)}"
  let ?b = "\<lambda>p v. b (put\<^bsub>x\<^esub> p v)" and ?s = "\<lambda>p v. \<sigma> (put\<^bsub>x\<^esub> p v) ()"
  show cu: "ito_lsde_param_coeffs ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k)"
    by (rule sde_slice_param_coeffs_md[OF co op])
  show "natural_kernel_md ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k) (\<lambda>_. fst K) (\<lambda>_. snd K)"
  proof (cases "sde_use_param_md x b \<sigma> H k")
    case True
    let ?p = "put\<^bsub>x\<^esub> k 0"
    let ?Q = "?U \<Otimes>\<^sub>M borel" and ?P = "S \<Otimes>\<^sub>M borel"
    let ?L = "sde_kernel_md S ?G ?b ?s"
    have p: "?p \<in> space S" and m: "sde_meas_md S x b \<sigma> H" using True by simp_all
    have K: "K = (fst ?L ?p, snd ?L ?p)" using True by (simp add: K_def sde_slice_kernel_md_def Let_def)
    note ker = sde_kernel_md[OF sde_param_coeffs_md[OF co op m]]
    have ca: "ito_param_progressive ?P (\<lambda>z. fst ?L (fst z) (snd z))"
      and sa: "\<And>t. 0 \<le> t \<Longrightarrow> {((p, v), w). p \<in> space S \<and> w \<in> space M \<and> snd ?L p v w \<le> ennreal t}
        \<in> sets (?P \<Otimes>\<^sub>M ito_augment M F t)"
      using ker(1) unfolding ito_lsde_param_flow_md_def by blast+
    have lift: "(\<lambda>z. ((?p, snd (fst z)), snd z)) \<in> ?Q \<Otimes>\<^sub>M A \<rightarrow>\<^sub>M ?P \<Otimes>\<^sub>M A" for A
      using p by measurable
    have prog: "(\<lambda>(z, s, w). fst K (snd z) s w) \<in> borel_measurable (?Q \<Otimes>\<^sub>M C)"
      if "(\<lambda>(z, s, w). fst ?L (fst z) (snd z) s w) \<in> borel_measurable (?P \<Otimes>\<^sub>M C)" for C
      using measurable_compose[OF lift that] by (simp add: K case_prod_unfold)
    have stop: "{((u, v), w). u \<in> space ?U \<and> w \<in> space M \<and> snd K v w \<le> ennreal t} \<in> sets (?Q \<Otimes>\<^sub>M A)"
      if "space A = space M"
        "{((p, v), w). p \<in> space S \<and> w \<in> space M \<and> snd ?L p v w \<le> ennreal t} \<in> sets (?P \<Otimes>\<^sub>M A)" for A t
    proof -
      have eq: "(\<lambda>z. ((?p, snd (fst z)), snd z)) -`
          {((p, v), w). p \<in> space S \<and> w \<in> space M \<and> snd ?L p v w \<le> ennreal t} \<inter> space (?Q \<Otimes>\<^sub>M A) =
          {((u, v), w). u \<in> space ?U \<and> w \<in> space M \<and> snd K v w \<le> ennreal t}"
        by (rule set_eqI, rename_tac z, case_tac z) (auto simp: K p that(1) space_pair_measure case_prod_unfold)
      show ?thesis using measurable_sets[OF lift that(2)] unfolding eq .
    qed
    interpret N: relative_brownian_motion W "ito_augment M past"
      by (rule natural_driver.relative_brownian_motion_ito_augment)
    interpret Aug: filtered_probability_space M "ito_augment M F"
      by (rule ito_augment_filtered_probability_space)
    have prog_a: "ito_param_progressive ?Q (\<lambda>z. fst K (snd z))"
      using ca unfolding ito_param_progressive_def by (blast intro: prog)
    have prog_n: "natural_driver.ito_param_progressive ?Q (\<lambda>z. fst K (snd z))"
      using ker(2) unfolding natural_driver.ito_param_progressive_def by (blast intro: prog)
    have pp: "put\<^bsub>x\<^esub> ?p v = put\<^bsub>x\<^esub> k v" for v using x by simp
    have total: "(\<forall>t w. fst ?L ?p v t w = v) \<and> (\<forall>w. snd ?L ?p v w = 0)" if "v \<notin> ?G k" for v
    proof -
      have "v \<notin> ?G ?p" using that by (simp add: pp)
      then show ?thesis using ker(1) unfolding ito_lsde_param_flow_md_def by blast
    qed
    have sol: "\<exists>Y Z. ito_lsde_props_md (?G ?p) (?b ?p) (?s ?p) (\<lambda>_. v) Y Z \<and>
          (AE w in M. snd ?L ?p v w = Z w \<and> (\<forall>t\<ge>0. fst ?L ?p v t w = Y t w))" if "v \<in> ?G k" for v
    proof -
      have "v \<in> ?G ?p" using that by (simp add: pp)
      then show ?thesis using ker(1) p unfolding ito_lsde_param_flow_md_def by blast
    qed
    have flow: "ito_lsde_param_flow_md ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k) (\<lambda>_. fst K) (\<lambda>_. snd K)"
      unfolding ito_lsde_param_flow_md_def
    proof (intro conjI allI impI ballI)
      show "ito_param_progressive ?Q (\<lambda>z. fst K (snd z))" by (rule prog_a)
      show "{((u, v), w). u \<in> space ?U \<and> w \<in> space M \<and> snd K v w \<le> ennreal t}
          \<in> sets (?Q \<Otimes>\<^sub>M ito_augment M F t)" if "0 \<le> t" for t
        by (rule stop[OF Aug.space_F sa[OF that]])
      show "fst K v t w = v" "snd K v w = 0" if "v \<notin> ?G k" for v t w
        using total[OF that] by (auto simp: K)
      show "\<exists>Y Z. ito_lsde_props_md (?G k) (?b k) (?s k) (\<lambda>_. v) Y Z \<and>
          (AE w in M. snd K v w = Z w \<and> (\<forall>t\<ge>0. fst K v t w = Y t w))" if "v \<in> ?G k" for v
        using sol[OF that] by (simp add: K pp)
    qed
    show ?thesis using flow prog_n stop[OF N.space_F ker(3)] by blast
  next
    case False
    let ?L = "sde_kernel_md ?U (\<lambda>_. ?G k) (\<lambda>_. ?b k) (\<lambda>_. ?s k)"
    have K: "K = (fst ?L (), snd ?L ())" unfolding K_def sde_slice_kernel_md_def
      by (simp only: False if_False Let_def)
    have eq: "(\<lambda>_::unit. fst K) = fst ?L" "(\<lambda>_::unit. snd K) = snd ?L"
      by (auto simp: K fun_eq_iff)
    show ?thesis using sde_kernel_md[OF cu] unfolding eq[symmetric] by blast
  qed
qed

lemma sde_slice_kernel_md_natural:
  fixes k :: "'s"
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "natural_driver.ito_param_progressive borel (fst K)"
    and "\<And>t. 0 \<le> t \<Longrightarrow> {(v, w). w \<in> space M \<and> snd K v w \<le> ennreal t}
      \<in> sets (borel \<Otimes>\<^sub>M ito_augment M past t)"
    and "\<And>v. \<not> H (put\<^bsub>x\<^esub> k v) \<Longrightarrow> (\<forall>t w. fst K v t w = v) \<and> (\<forall>w. snd K v w = 0)"
proof -
  let ?G = "\<lambda>p. {v. H (put\<^bsub>x\<^esub> p v)}" and ?b = "\<lambda>p v. b (put\<^bsub>x\<^esub> p v)" and ?s = "\<lambda>p v. \<sigma> (put\<^bsub>x\<^esub> p v) ()"
  let ?p = "put\<^bsub>x\<^esub> k 0"
  have "natural_driver.ito_param_progressive borel (fst K) \<and>
    (\<forall>t\<ge>0. {(v, w). w \<in> space M \<and> snd K v w \<le> ennreal t} \<in> sets (borel \<Otimes>\<^sub>M ito_augment M past t)) \<and>
    (\<forall>v. v \<notin> ?G k \<longrightarrow> (\<forall>t w. fst K v t w = v) \<and> (\<forall>w. snd K v w = 0))"
  proof (cases "sde_use_param_md x b \<sigma> H k")
    case True
    then have p: "?p \<in> space S" and m: "sde_meas_md S x b \<sigma> H" by simp_all
    note sec = sde_kernel_md_section[OF sde_param_coeffs_md[OF co op m] p]
    show ?thesis using True x sec by (auto simp: K_def sde_slice_kernel_md_def Let_def)
  next
    case False
    have p: "() \<in> space (count_space UNIV)" by simp
    note sec = sde_kernel_md_section[OF sde_slice_param_coeffs_md[OF co op, of k] p]
    show ?thesis using False sec by (auto simp: K_def sde_slice_kernel_md_def Let_def)
  qed
  then show "natural_driver.ito_param_progressive borel (fst K)"
    "\<And>t. 0 \<le> t \<Longrightarrow> {(v, w). w \<in> space M \<and> snd K v w \<le> ennreal t}
      \<in> sets (borel \<Otimes>\<^sub>M ito_augment M past t)"
    "\<And>v. \<not> H (put\<^bsub>x\<^esub> k v) \<Longrightarrow> (\<forall>t w. fst K v t w = v) \<and> (\<forall>w. snd K v w = 0)" by blast+
qed

lemma sde_slice_kernel_md_good_AE:
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b \<sigma> H" and op: "sde_open x H"
    and v: "H (put\<^bsub>x\<^esub> k v)"
  defines "K \<equiv> sde_slice_kernel_md x b \<sigma> H k"
  shows "\<exists>Y Z. ito_lsde_props_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>u. b (put\<^bsub>x\<^esub> k u))
    (\<lambda>u. \<sigma> (put\<^bsub>x\<^esub> k u) ()) (\<lambda>_. v) Y Z \<and>
    (AE w in M. snd K v w = Z w \<and>
      pflow_good (\<lambda>_::unit. {u. H (put\<^bsub>x\<^esub> k u)}) (\<lambda>_. fst K) (\<lambda>_. snd K) () v w \<and>
      (\<forall>t\<ge>0. ennreal t < Z w \<longrightarrow> pflow_reg (\<lambda>_::unit. fst K) () v t w = Y t w))"
proof (cases "sde_use_param_md x b \<sigma> H k")
  case True
  let ?p = "put\<^bsub>x\<^esub> k 0"
  have p: "?p \<in> space S" and m: "sde_meas_md S x b \<sigma> H" using True by simp_all
  have vp: "v \<in> {u. H (put\<^bsub>x\<^esub> ?p u)}" using x v by simp
  show ?thesis
    using sde_kernel_md_section_good_AE[OF sde_param_coeffs_md[OF co op m] p vp] True x
    by (simp add: K_def sde_slice_kernel_md_def Let_def)
next
  case False
  have p: "() \<in> space (count_space UNIV)" and v': "v \<in> {u. H (put\<^bsub>x\<^esub> k u)}" using v by simp_all
  show ?thesis
    using sde_kernel_md_section_good_AE[OF sde_slice_param_coeffs_md[OF co op, of k] p v']
    by (simp only: K_def sde_slice_kernel_md_def False if_False Let_def fst_conv snd_conv)
qed

end

end

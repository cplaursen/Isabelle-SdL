theory SdL_SDE
  imports "SdL_Time.SdL_Time_measurable" "Ito_Integral.Ito_Brownian_Local_Uniqueness" "Ito_Integral.Ito_Dynkin" "Ito_Integral.Ito_Local_Flow"
begin

section \<open> Scalar SDEs: signature and setting \<close>

text \<open> An SDE moves a single real coordinate @{term x} of the state. Its drift @{term b}
  and diffusion @{term \<sigma>} are read off the whole state; from a fixed initial state
  @{term k} only the @{term x} coordinate changes, so the coefficients that the solver sees
  are the time-homogeneous slices @{term "\<lambda>_ v. b (put\<^bsub>x\<^esub> k v)"} and
  @{term "\<lambda>_ v. \<sigma> (put\<^bsub>x\<^esub> k v)"}. \<close>

subsection \<open> Coefficient and domain hypotheses \<close>

text \<open> Local Lipschitz continuity on the domain (Decision 5): for every base state
  @{term k}, the sliced coefficients are continuous on the slice
  @{term "{v. H (put\<^bsub>x\<^esub> k v)}"} of the domain and Lipschitz on each of its compact
  subsets. There is no growth condition, so solutions may explode before leaving the
  domain. The compact-subset form is what the cutoff construction of the solution uses. \<close>

definition sde_coeffs :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> bool" where
"sde_coeffs x b \<sigma> H \<longleftrightarrow> (\<forall>k.
   continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) \<and>
   continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) \<and>
   (\<forall>C. compact C \<longrightarrow> C \<subseteq> {v. H (put\<^bsub>x\<^esub> k v)} \<longrightarrow> (\<exists>L. \<forall>u\<in>C. \<forall>v\<in>C.
      \<bar>b (put\<^bsub>x\<^esub> k u) - b (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar> \<and>
      \<bar>\<sigma> (put\<^bsub>x\<^esub> k u) - \<sigma> (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar>)))"

text \<open> Coefficients that are globally Lipschitz on every slice qualify, for any domain. \<close>

lemma sde_coeffs_global:
  assumes L: "0 \<le> L"
    and b: "\<And>k u v. \<bar>b (put\<^bsub>x\<^esub> k u) - b (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar>"
    and s: "\<And>k u v. \<bar>\<sigma> (put\<^bsub>x\<^esub> k u) - \<sigma> (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar>"
  shows "sde_coeffs x b \<sigma> H"
  unfolding sde_coeffs_def
proof (intro allI conjI impI)
  fix k
  show "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v))"
    by (rule lipschitz_on_continuous_on[of L]) (use L b in \<open>auto simp: lipschitz_on_def dist_real_def\<close>)
  show "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v))"
    by (rule lipschitz_on_continuous_on[of L]) (use L s in \<open>auto simp: lipschitz_on_def dist_real_def\<close>)
  show "\<exists>L. \<forall>u\<in>C. \<forall>v\<in>C. \<bar>b (put\<^bsub>x\<^esub> k u) - b (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar> \<and>
      \<bar>\<sigma> (put\<^bsub>x\<^esub> k u) - \<sigma> (put\<^bsub>x\<^esub> k v)\<bar> \<le> L * \<bar>u - v\<bar>" for C
    using b s by blast
qed

text \<open> The domain @{term H} is open in the moving coordinate: every slice through a base
  state is open in the topology of that coordinate. The state space itself needs no topology;
  the trajectory only moves along such a slice. \<close>

definition sde_open :: "('v::topological_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> bool" where
"sde_open x H \<longleftrightarrow> (\<forall>k. open {v. H (put\<^bsub>x\<^esub> k v)})"

subsection \<open> The generator \<close>

text \<open> The generator @{text "L x b \<sigma> f = b \<cdot> \<partial>\<^sub>x f + \<onehalf> \<sigma>\<^sup>2 \<cdot> \<partial>\<^sub>x\<^sup>2 f"}, pointwise in the
  state and the outcome. The derivatives are taken along the slice through the state, with
  @{const deriv}; they are the classical ones wherever @{term f} is twice differentiable in
  the coordinate (@{text L_SdL_fun_slice}). \<close>

definition L :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"L x b \<sigma> f = mk_sdl (\<lambda>k \<omega>. let g = (\<lambda>v. real_of_ereal (app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)) in
   ereal (ito_generator (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)) (deriv g) (deriv (deriv g)) (get\<^bsub>x\<^esub> k)))"

text \<open> Regularity of a real-valued formula for the differential rule: on the slice of the
  domain through every state of the domain it is @{text "C\<^sup>2"}, and it is continuous up to
  the boundary of the slice (where the SDE stops). \<close>

definition sde_c2 :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> bool" where
"sde_c2 x H F \<longleftrightarrow> (\<forall>k. H k \<longrightarrow>
   (\<exists>f' f''. ito_c2_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. F (put\<^bsub>x\<^esub> k v)) f' f'') \<and>
   continuous_on (closure {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>v. F (put\<^bsub>x\<^esub> k v)))"

text \<open> On an open slice the generator of a @{text "C\<^sup>2"} formula is the library generator
  with the classical derivatives, at every point of the slice. \<close>

lemma L_SdL_fun_slice:
  assumes x: "vwb_lens x" and Hop: "sde_open x H"
    and c2: "ito_c2_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. F (put\<^bsub>x\<^esub> k v)) f' f''"
    and v: "H (put\<^bsub>x\<^esub> k v)"
  shows "app_sdl (L x b \<sigma> (SdL_fun F)) (put\<^bsub>x\<^esub> k v) \<omega> =
    ereal (ito_generator (\<lambda>u. b (put\<^bsub>x\<^esub> k u)) (\<lambda>u. \<sigma> (put\<^bsub>x\<^esub> k u)) f' f'' v)"
  \<comment> \<open>Sketch. put x (put x k v) u = put x k u and get x (put x k v) = v (vwb_lens).
    With g = \<lambda>u. F (put x k u) and the open slice G: DERIV_imp_deriv gives deriv g = f' on G;
    deriv (deriv g) v = f'' v from has_field_derivative_transform_within_open (deriv g = f' on
    the open G \<ni> v). Unfold L_def, SdL_fun.rep_eq, mk_sdl_inverse.\<close>
proof -
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
  have Gopen: "open ?G" using Hop unfolding sde_open_def by blast
  define g where "g = (\<lambda>u. F (put\<^bsub>x\<^esub> k u))"
  have pp: "put\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> k v) u = put\<^bsub>x\<^esub> k u" for u using x by simp
  have gv: "get\<^bsub>x\<^esub> (put\<^bsub>x\<^esub> k v) = v" using x by simp
  have vG: "v \<in> ?G" using v by simp
  have rep: "app_sdl (SdL_fun F) s \<omega> = ereal (F s)" for s by (simp add: SdL_fun.rep_eq)
  have d1: "deriv g u = f' u" if "u \<in> ?G" for u
    using ito_c2_onD(1)[OF c2 that] unfolding g_def by (rule DERIV_imp_deriv)
  have d2: "deriv (deriv g) v = f'' v"
  proof (rule DERIV_imp_deriv)
    have ev: "eventually (\<lambda>u. f' u = deriv g u) (nhds v)"
      using Gopen vG by (auto intro!: eventually_mono[OF eventually_nhds_in_open[of ?G v]] d1[symmetric])
    show "(deriv g has_real_derivative f'' v) (at v)"
      by (rule DERIV_cong_ev[OF refl _ refl, THEN iffD1, OF _ ito_c2_onD(2)[OF c2 vG]])
         (use ev in \<open>auto elim: eventually_mono\<close>)
  qed
  have d1v: "deriv g v = f' v" using d1 vG by simp
  show ?thesis
    by (simp add: L_def mk_sdl_inverse rep pp gv g_def[symmetric] Let_def ito_generator_def d1v d2)
qed

subsection \<open> The Brownian setting \<close>

text \<open> The outcome space is that of a Brownian motion @{term W} relative to the filtration
  @{term F}; @{term "M = proc_source W"} is the probability space of both locales. \<close>

text \<open> The driver-free part of the setting: a filtered probability space together with the state
  measure. \<close>

locale sdl_filtered = filtered_probability_space M F + sdl_space M S
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure" and S :: "'s measure"
begin

lemma sdl_prob_space: "prob_space M"
  by (rule sdl_space.axioms[OF sdl_space_axioms])

end

locale sdl_brownian = relative_brownian_motion W F + sdl_space "proc_source W" S
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"

sublocale sdl_brownian \<subseteq> sdl_filtered "proc_source W" F S
  by unfold_locales

subsection \<open> SDE programs \<close>

text \<open> @{term "SDE_time x b \<sigma> H"} evolves the coordinate @{term x} by
  @{text "dx = b dt + \<sigma> dW"} while the state stays in @{term H}, and stops at the exit
  time. The locale @{text sdl_sde} states the pathwise facts that the SDE semantics
  satisfies, for an arbitrary program with a Euclidean coordinate. The concrete program has one column per driver and is defined in
  @{text SdL_SDE_Sem_MD}; the program of the logic is its instance @{text "'i = unit"}. Further, @{locale sdl_brownian} is shown to be a sublocale of
  @{text sdl_sde} in @{text SdL_SDE_Scalar}. \<close>

locale sdl_sde = sdl_brownian W F S
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure" +
  fixes SDE_time :: "('v::euclidean_space \<Longrightarrow> 's) \<comment> \<open> Moving coordinate \<close>
             \<Rightarrow> ('s \<Rightarrow> 'v) \<comment> \<open> Drift \<close>
             \<Rightarrow> ('s \<Rightarrow> unit \<Rightarrow> 'v) \<comment> \<open> Diffusion \<close>
             \<Rightarrow> ('s \<Rightarrow> bool) \<comment> \<open> Domain \<close>
             \<Rightarrow> ('a, 's) shp_time"
  assumes SDE_starts: "SHP_starts_time (SDE_time x b \<sigma> H)"
    and mon': "\<lbrakk>vwb_lens x; sde_open x H;
               \<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l;
               H k; 0 \<le> l\<rbrakk>
       \<Longrightarrow> (\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> \<le> l"

end

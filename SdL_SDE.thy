theory SdL_SDE
  imports SdL_measurable "Ito_Integral.Ito_Brownian_Local_Uniqueness"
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
  state is an open set of reals. The state space carries no topology; the trajectory
  only moves along such a slice. \<close>

definition sde_open :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> bool" where
"sde_open x H \<longleftrightarrow> (\<forall>k. open {v. H (put\<^bsub>x\<^esub> k v)})"

subsection \<open> The generator (placeholder) \<close>

text \<open> The generator @{text "L x b \<sigma> f = b \<cdot> \<partial>\<^sub>x f + \<onehalf> \<sigma>\<^sup>2 \<cdot> \<partial>\<^sub>x\<^sup>2 f"}
  is defined in Phase 4; until then it is an unspecified constant. \<close>

consts L :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl"

subsection \<open> The Brownian setting \<close>

text \<open> The outcome space is that of a Brownian motion @{term W} relative to the filtration
  @{term F}; @{term "M = proc_source W"} is the probability space of both locales. \<close>

locale sdl_brownian = relative_brownian_motion W F + sdl_space "proc_source W" S
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
begin

lemma sdl_prob_space: "prob_space M"
  by (rule sdl_space.axioms[OF sdl_space_axioms])

end

subsection \<open> SDE programs \<close>

text \<open> @{term "SDE x b \<sigma> H"} evolves the coordinate @{term x} by
  @{text "dx = b dt + \<sigma> dW"} while the state stays in @{term H}, and stops at the exit
  time. Its definition (Phase 3.2--3.4) needs the solution and exit time; until then the
  locale @{text sdl_sde} fixes the program and assumes the pathwise facts that the
  definition will satisfy. \<close>

text_raw \<open>\DefineSnippet{SdL_axioms}{\<close>
locale sdl_sde = sdl_brownian W F S
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure" +
  fixes SDE :: "(real \<Longrightarrow> 's) \<comment> \<open> Moving coordinate \<close>
             \<Rightarrow> ('s \<Rightarrow> real) \<comment> \<open> Drift \<close>
             \<Rightarrow> ('s \<Rightarrow> real) \<comment> \<open> Diffusion \<close>
             \<Rightarrow> ('s \<Rightarrow> bool) \<comment> \<open> Domain \<close>
             \<Rightarrow> ('a, 's) shp"
  assumes SDE_starts: "vwb_lens x \<Longrightarrow> SHP_starts (SDE x b \<sigma> H)"
    and mon': "\<lbrakk>vwb_lens x; sde_open x H;
               \<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l;
               H k; 0 \<le> l\<rbrakk>
       \<Longrightarrow> (\<langle>SDE x b \<sigma> H\<rangle> f) k \<omega> \<le> l"
text_raw \<open>}%EndSnippet\<close>

text \<open> The differential rule (Platzer Thm 4) is proved in Phase 5; until then it is a
  hypothesis of its own locale, so that @{locale sdl_sde} can be discharged first. \<close>

text_raw \<open>\DefineSnippet{SdL_axioms_prob}{\<close>
locale sdl_diff = sdl_sde W F S SDE
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
    and SDE :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" +
  assumes diff: "\<lbrakk>vwb_lens x; sde_coeffs x b \<sigma> H; sde_open x H;
                  0 < k; \<And>\<omega>. SdL_fdia \<alpha> f Z \<omega> \<le> ereal (k * p); 0 \<le> f;
                  SdL_imp H (L x b \<sigma> f) \<le> 0\<rbrakk> \<Longrightarrow>
    \<P>(\<omega> in M. ereal k \<le> SdL_fdia (\<alpha> ; SDE x b \<sigma> H) f Z \<omega>) \<le> p"
text_raw \<open>}%EndSnippet\<close>

end

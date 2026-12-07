theory SdL_Dense_example
  imports SdL_Time_example SdL_Dense_SDE
begin

section \<open> The example in superdense time \<close>

text \<open> PLAN.md, step 7.5. Not in ROOT. This is @{text SdL_example} on the superdense core. The
  program, the SDE, the coefficient lemmas (@{text example_coeffs},
  @{text example_open}, @{text example_c2}) and the generator computation are
  reused from @{text SdL_example} unchanged; the differential rule is @{text ddiff}.

  One statement changes, @{text example} (and @{text example_step}): it needs the
  precondition @{text "x^2 + y^2 \<le> 1/3"} at the initial state @{text Z}. In the old semantics the
  test @{text "?x^2+y^2 \<le> 1/3"} hid the initial state: if it failed, the diamond saw nothing.
  Now the initial state is the first position of every run (Decision 14), so a failed test no
  longer hides it, and the diamond of the system is at least the value of @{text "x^2 + y^2"}
  at @{text Z}. Counterexample for the old statement: @{text Z} with @{text "x = y = 1"}.
  Then @{text "\<langle>system\<rangle>(x^2+y^2) Z \<omega> \<ge> 2 \<ge> 1"} for every outcome, so the probability is
  @{text 1}, not @{text "\<le> 1/3"} (proved below as @{text dexample_fails}). The precondition is
  the minimal change: it is exactly what makes the test a precondition again. \<close>

context SdL_Time_example
begin

text \<open> The discrete prefix. The bound needs the precondition at @{text Z}: both visited states
  satisfy it ( @{text "x^2/4 + y^2 \<le> x^2 + y^2"}). \<close>

lemma dexample_step:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3"
  shows "app_sdl (dfdia (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2])
            (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) Z \<omega> \<le> ereal (1 * (1/3))"
proof -
  have H: "(x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e Z" using pre by simp
  show ?thesis
    using H pre zero_le_power2[of "get\<^bsub>x\<^esub> Z"]
    by (simp add: dtest_seq dassign SdL_fun.rep_eq subst_app_def usubst_eval power_divide)
qed

text \<open> Without the precondition the prefix bound fails: the diamond is at least the value at
  the initial state. \<close>

lemma dexample_step_fails:
  assumes "1/3 < get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2"
  shows "\<not> app_sdl (dfdia (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2])
            (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) Z \<omega> \<le> ereal (1 * (1/3))"
proof -
  have "app_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) Z \<omega>
      \<le> app_sdl (dfdia (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) Z \<omega>"
    by (rule sdl_le_app[OF dfdia_ge])
  moreover have "ereal (1 * (1/3)) < app_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) Z \<omega>"
    using assms by (simp add: SdL_fun.rep_eq)
  ultimately show ?thesis by (auto dest: order_trans simp: not_le)
qed

end

text \<open> The example in a probabilistic setting with SDE semantics. \<close>

context SdL_example_sde
begin

definition "dSHP_example \<equiv> ((dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) ;\<^sub>D dSDE1 x (- $x / 2)\<^sub>e ($x)\<^sub>e H)"

definition "dSdL_system \<equiv> dfdia dSHP_example (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"

lemma dexample_end:
  "tr_fin (dtr (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) Z \<omega>) = Some Z' \<Longrightarrow> Z' = [x \<leadsto> x/2] Z"
  by (auto simp: fin_dseq fin_dtest dassign_def fin_ddiscrete split: if_splits)

lemma dexample_generator:
  "H \<longrightarrow>\<^sub>S L x (- $x / 2)\<^sub>e ($x)\<^sub>e (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) \<le> 0"
  \<comment> \<open>Generator of x^2 + y^2: -x/2 * 2x + x^2 * 2 / 2 = 0, via L_SdL_fun_slice (as in
    SdL_example, where this subgoal is inline in the proof of @{text example}).\<close>
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl (H \<longrightarrow>\<^sub>S L x (- $x / 2)\<^sub>e ($x)\<^sub>e (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "H k")
    case True
    have "app_sdl (L x (- $x / 2)\<^sub>e ($x)\<^sub>e (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k)) \<omega> =
        ereal (ito_generator (\<lambda>u. (- $x / 2)\<^sub>e (put\<^bsub>x\<^esub> k u)) (\<lambda>u. ($x)\<^sub>e (put\<^bsub>x\<^esub> k u))
          (\<lambda>v. 2 * v) (\<lambda>_. 2) (get\<^bsub>x\<^esub> k))"
      by (rule L_SdL_fun_slice[OF _ example_open example_c2_on]) (use True in simp_all)
    also have "\<dots> = 0" by (simp add: ito_generator_def power2_eq_square)
    finally show ?thesis
      using True by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

text \<open> The theorem, with the precondition at the initial state. \<close>

lemma dexample:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3"
  shows "\<P>(\<omega> in M. dSdL_system Z \<omega> \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> app_sdl (dfdia (dSHP_example) ?f) Z \<omega>) \<le> 1/3"
    unfolding dSHP_example_def
  proof (rule ddiff[where Z' = "[x \<leadsto> x/2] Z"])
    show "vwb_lens x" by simp
    show "sde_coeffs x (- $x / 2)\<^sub>e ($x)\<^sub>e H" by (rule example_coeffs)
    show "sde_open x H" by (rule example_open)
    show "sde_c2 x H (x\<^sup>2 + y\<^sup>2)\<^sub>e" by (rule example_c2)
    show "0 < (1::real)" by simp
    show "0 \<le> ?f"
      by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    show "H \<longrightarrow>\<^sub>S L x (- $x / 2)\<^sub>e ($x)\<^sub>e ?f \<le> 0" by (rule dexample_generator)
    fix \<omega> Z''
    show "app_sdl (dfdia (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) ?f) Z \<omega> \<le> ereal (1 * (1/3))"
      by (rule dexample_step[OF pre])
    show "tr_fin (dtr (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = [x \<leadsto> x/2] Z"
      by (rule dexample_end)
  qed
  then show ?thesis
    unfolding dSdL_system_def by (simp only: one_ereal_def[symmetric])
qed

text \<open> The old statement without the precondition is false: from @{text "x = y = 1"} the
  diamond is at least @{text 2} for every outcome, so the event is certain. \<close>

lemma dexample_fails:
  assumes "1 \<le> get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2"
  shows "\<P>(\<omega> in M. dSdL_system Z \<omega> \<ge> 1) = 1"
proof -
  have "{\<omega> \<in> space M. 1 \<le> dSdL_system Z \<omega>} = space M"
  proof (intro equalityI subsetI)
    fix \<omega> assume "\<omega> \<in> space M"
    have "app_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) Z \<omega> \<le> dSdL_system Z \<omega>"
      unfolding dSdL_system_def by (rule sdl_le_app[OF dfdia_ge])
    moreover have "(1::ereal) \<le> app_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) Z \<omega>"
      using assms by (simp add: SdL_fun.rep_eq one_ereal_def)
    ultimately show "\<omega> \<in> {\<omega> \<in> space M. 1 \<le> dSdL_system Z \<omega>}"
      using \<open>\<omega> \<in> space M\<close> by (auto dest: order_trans)
  qed auto
  then show ?thesis
    by (simp add: prob_space.prob_space[OF sdl_prob_space])
qed

end
end

theory SdL_Dense_Fresh_thermostat
  imports SdL_Dense_thermostat SdL_Dense_Fresh_SDE
begin

section \<open> The thermostat on fresh programs \<close>

text \<open> PLAN.md, step 6F.6. The thermostat of @{text SdL_Dense_thermostat} built from the fresh
  constructors of the skew product (Decision 9): assignments and guards act on the state
  component (@{const dfassign}, a conditional whose guard reads the state), the loop is
  @{const dstar}, and each SDE is the fresh SDE @{text dSDE_fresh}, driven by the noise that remains
  after everything before it. In the old program every iteration of the loop restarted the
  noise at time 0 (SOUNDNESS.md, entry 17), so the iterations were perfectly correlated; here
  the second iteration is driven by the increments after the end of the first. The thermostat
  has no probabilistic choice, so @{text dfoplus} is not used.

  The one-step bound @{text dOn_SDE_temp_bound} is kept, with the same bound 25 and the same
  premise, for the fresh SDE: @{text dfOn_SDE_temp_bound}. It is @{text dSDE_fresh_mon} (the
  restated @{text "mon'"} for fresh SDEs): the premise of that rule is the bound for the
  formula at every outcome, which holds here because the formula @{text "lift_sdl (SdL_fun temp)"}
  does not read the outcome. The loop bound (Decision 11) is step 6F.7. \<close>

declare [[literal_variables]]

locale thermostat_fresh = thermostat_sde + sdl_fresh
begin

definition "dfOn_SDE \<equiv> dSDE_fresh1 temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e"

definition "dfOff_SDE \<equiv> dSDE_fresh1 temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e"

definition "dfupdate_state \<equiv>
  dcond (\<lambda>z. (temp \<le> 20)\<^sub>e (fst z)) (dfassign [state \<leadsto> On]) (dfassign [state \<leadsto> Off])"

definition "dfsystem \<equiv> dfassign [temp \<leadsto> 20] ;\<^sub>D
   dstar (
      dfupdate_state ;\<^sub>D
      dcond (\<lambda>z. (state = On)\<^sub>e (fst z))
           dfOn_SDE
           dfOff_SDE
   )"

text \<open> Heating never overshoots: every state of the run (the initial one included) has
  temperature at most 25, for every outcome. \<close>

lemma dfOn_SDE_temp_bound:
  assumes "get\<^bsub>temp\<^esub> k \<le> 25"
  shows "app_sdl (dfdia dfOn_SDE (lift_sdl (SdL_fun (temp)\<^sup>e))) (k, \<omega>) () \<le> 25"
proof (cases "get\<^bsub>temp\<^esub> k < 25")
  case True
  show ?thesis unfolding dfOn_SDE_def
    apply (rule dSDE_fresh_mon)
    using True apply (simp_all add: SdL_fun.rep_eq sde_open_def open_Collect_less continuous_intros)
    apply (metis closure_lessThan lessThan_def atMost_iff)
    done
next
  case False
  have x: "vwb_lens temp" by simp
  from False have nok: "\<not> sde_ok temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e k"
    by (simp add: sde_ok_def)
  have nokm: "\<not> sde_good_md temp (temp + increase_rate)\<^sub>e (\<lambda>k _. (0.1)\<^sub>e k) (temp < 25)\<^sub>e k \<omega>'" for \<omega>'
  proof -
    have "\<not> sde_ok_md temp (temp + increase_rate)\<^sub>e (\<lambda>k _. (0.1)\<^sub>e k) (temp < 25)\<^sub>e k"
      using nok sde_ok_md_real by metis
    then show ?thesis by (simp add: sde_good_md_def)
  qed
  show ?thesis
    unfolding dfdia_app dfOn_SDE_def dSDE_fresh_eq states_dflow[OF SDE_fresh_md_starts]
  proof (rule SUP_least, safe)
    fix t v
    assume "SHP_process (SDE_fresh1_time temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e) (k, \<omega>) t () = Some v"
    then obtain v1 where v1: "SHP_process (SDE1_time temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e) k t \<omega> = Some v1"
      "v = (v1, \<theta> t \<omega>)"
      by (auto simp: SDE_fresh_time_def SHP_process_clocked)
    then have "v1 = k" using nokm by (simp add: SHP_process_SDE_md split: if_splits)
    then show "app_sdl (lift_sdl (SdL_fun (temp)\<^sup>e)) v () \<le> 25"
      using assms v1 by (simp add: SdL_fun.rep_eq)
  qed
qed

end

end

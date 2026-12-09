theory SdL_Time_thermostat
  imports "SdL_SDE.SdL_SDE_Scalar"
begin

declare [[literal_variables]]

datatype thermostat_state = On | Off

dataspace thermostat =
  constants
    increase_rate :: real
    decrease_rate :: real
  assumes    
    inc_pos: "increase_rate > 0" and
    dec_pos: "decrease_rate > 0"
  variables
    temp :: real
    state :: thermostat_state

text \<open> The thermostat in a probabilistic setting with SDE semantics. \<close>

locale thermostat_sde = thermostat increase_rate decrease_rate temp state + sdl_brownian W F S
  for increase_rate decrease_rate :: real
    and temp :: "real \<Longrightarrow> 's::scene_space" and state :: "thermostat_state \<Longrightarrow> 's"
    and W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
begin

definition "On_SDE \<equiv> SDE1_time temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e"

definition "Off_SDE \<equiv> SDE1_time temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e"

definition "update_state \<equiv> SHP_cond_time (temp \<le> 20)\<^sub>e (SHP_assign_time [state \<leadsto> On]) (SHP_assign_time [state \<leadsto> Off])"

definition system :: "('a, 's) shp_time" where
"system \<equiv> SHP_assign_time [temp \<leadsto> 20] ;\<^sub>T
   SHP_star_time (
      update_state ;\<^sub>T
      SHP_cond_time (state = On)\<^sub>e
           On_SDE
           Off_SDE
   )"

text \<open> The original development claimed @{text "\<langle>system\<rangle> temp \<le> 25"} for every outcome.
  That is false (SOUNDNESS.md, entry 16). In the second iteration of the loop the heater is
  off at temperature 25, and the noise of @{const Off_SDE} pushes the temperature above 25
  immediately, for almost every outcome. Safety of the loop is a probabilistic property; it
  needs the rules for sequencing after SDEs (PLAN.md, Phase 6). What does hold pathwise is
  that heating never overshoots: \<close>

lemma On_SDE_temp_bound:
  assumes "get\<^bsub>temp\<^esub> k \<le> 25"
  shows "(\<langle>On_SDE\<rangle>\<^sub>T (SdL_fun (temp)\<^sup>e)) k \<omega> \<le> 25"
proof (cases "get\<^bsub>temp\<^esub> k < 25")
  case True
  show ?thesis unfolding On_SDE_def
    apply (rule SDE1_mon)
    using True apply (simp_all add: SdL_fun.rep_eq)
    apply (metis closure_lessThan lessThan_def atMost_iff)
    done
next
  case False
  then have "\<not> sde_ok temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e k"
    by (simp add: sde_ok_def)
  then have "(\<langle>On_SDE\<rangle>\<^sub>T (SdL_fun (temp)\<^sup>e)) k \<omega> = app_sdl (SdL_fun (temp)\<^sup>e) k \<omega>"
    unfolding On_SDE_def by (rule SDE1_not_ok_fdia)
  then show ?thesis using assms by (simp add: SdL_fun.rep_eq)
qed

end

end
theory SdL_Dense_thermostat
  imports SdL_Time_thermostat SdL_Dense_SDE
begin

section \<open> The thermostat in superdense time \<close>

text \<open> PLAN.md, step 7.5. Not in ROOT. The thermostat of @{text SdL_thermostat} on the
  superdense core: the dataspace and the locale are reused, and the program is the same term
  built from the superdense constructors (@{text dassign}, @{text dcond}, @{text dstar},
  @{text dSDE}). The bound on heating, @{text On_SDE_temp_bound}, keeps the same statement
  and the same bound 25. It is now proved from @{text dSDE_mon} (the dense @{text "mon'"}),
  which has no condition on the sign of the bound; the old proof needed it for the value 0 at
  undefined times, which no longer occur. The diamond now also sees the initial state, which
  is below 25 by the premise, so nothing changes.

  The time-bounded probabilistic target (Decision 11) is a later step (6F.7). \<close>

declare [[literal_variables]]

context thermostat_sde
begin

definition "dOn_SDE \<equiv> dSDE1 temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e"

definition "dOff_SDE \<equiv> dSDE1 temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e"

definition "dupdate_state \<equiv> dcond (temp \<le> 20)\<^sub>e (dassign [state \<leadsto> On]) (dassign [state \<leadsto> Off])"

definition dsystem :: "('a, 's) dshp" where
"dsystem \<equiv> dassign [temp \<leadsto> 20] ;\<^sub>D
   dstar (
      dupdate_state ;\<^sub>D
      dcond (state = On)\<^sub>e
           dOn_SDE
           dOff_SDE
   )"

text \<open> Heating never overshoots: every state of the run (the initial one included) has
  temperature at most 25. \<close>

lemma dOn_SDE_temp_bound:
  assumes "get\<^bsub>temp\<^esub> k \<le> 25"
  shows "app_sdl (dfdia dOn_SDE (SdL_fun (temp)\<^sup>e)) k \<omega> \<le> 25"
proof (cases "get\<^bsub>temp\<^esub> k < 25")
  case True
  show ?thesis unfolding dOn_SDE_def
    apply (rule dSDE_mon)
    using True apply (simp_all add: SdL_fun.rep_eq sde_open_def open_Collect_less continuous_intros)
    apply (metis closure_lessThan lessThan_def atMost_iff)
    done
next
  case False
  have vwb_lens_temp_aux: "vwb_lens temp" by simp
  from False have nok: "\<not> sde_ok temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e k"
    by (simp add: sde_ok_def)
  have nokm: "\<not> sde_good_md temp (temp + increase_rate)\<^sub>e (\<lambda>k _. (0.1)\<^sub>e k) (temp < 25)\<^sub>e k \<omega>"
  proof -
    have "\<not> sde_ok_md temp (temp + increase_rate)\<^sub>e (\<lambda>k _. (0.1)\<^sub>e k) (temp < 25)\<^sub>e k"
      using nok sde_ok_md_real by metis
    then show ?thesis by (simp add: sde_good_md_def)
  qed
  show ?thesis unfolding dfdia_app dOn_SDE_def dSDE_def states_dflow[OF SDE_md_starts]
  proof (rule SUP_least, safe)
    fix t v
    assume "SHP_process (SDE1_time temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e) k t \<omega> = Some v"
    then have "v = k" using nokm by (simp add: SHP_process_SDE_md split: if_splits)
    then show "app_sdl (SdL_fun (temp)\<^sup>e) v \<omega> \<le> 25" using assms by (simp add: SdL_fun.rep_eq)
  qed
qed

end

end

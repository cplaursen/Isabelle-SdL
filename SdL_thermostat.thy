theory SdL_thermostat
  imports SdL_SDE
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

locale thermostat_sde = thermostat increase_rate decrease_rate temp state + sdl_sde W F S SDE
  for increase_rate decrease_rate :: real
    and temp :: "real \<Longrightarrow> 's::scene_space" and state :: "thermostat_state \<Longrightarrow> 's"
    and W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
    and SDE :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp"
begin

definition "On_SDE \<equiv> SDE temp (temp + increase_rate)\<^sub>e (0.1)\<^sub>e (temp < 25)\<^sub>e"

definition "Off_SDE \<equiv> SDE temp (temp - decrease_rate)\<^sub>e (0.1)\<^sub>e (temp > 20)\<^sub>e"

definition "update_state \<equiv> SHP_cond (temp \<le> 20)\<^sub>e (SHP_assign [state \<leadsto> On]) (SHP_assign [state \<leadsto> Off])"

definition system :: "('a, 's) shp" where
"system \<equiv> SHP_assign [temp \<leadsto> 20] ;
   SHP_star (
      update_state ;
      SHP_cond (state = On)\<^sub>e
           On_SDE
           Off_SDE
   )"

lemma temp_safe: "((\<langle>system\<rangle> (SdL_fun (temp)\<^sup>e)) k \<omega>) \<le> 25"
  sorry
end

end
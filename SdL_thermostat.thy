theory SdL_thermostat
  imports SdL_prob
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

context thermostat
begin

definition "On_SDE \<equiv> SDE
  (\<lambda>_. [temp \<leadsto> temp + increase_rate])
  (\<lambda>_ _ _. [temp \<leadsto> 0.1])
  (temp < 25)\<^sub>e"

definition "Off_SDE \<equiv> SDE
  (\<lambda>_. [temp \<leadsto> temp - decrease_rate])
  (\<lambda>_ _ _. [temp \<leadsto> 0.1])
  (temp > 20)\<^sub>e"

definition "update_state \<equiv> SHP_cond (temp \<le> 20)\<^sub>e (SHP_assign [state \<leadsto> On]) (SHP_assign [state \<leadsto> Off])"

definition system :: "('a, 'st) shp" where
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
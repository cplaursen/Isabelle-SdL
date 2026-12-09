theory SdL_Syntax_Examples
  imports SdL_Syntax "SdL.SdL_Fresh_thermostat" "SdL.SdL_Fresh_example" "SdL.SdL_example_2noise"
begin

section \<open> The examples in IsaVODEs-style syntax \<close>

text \<open> Each program of the examples, restated in the syntax of @{theory SdL_Syntax.SdL_Syntax}
  and proved equal to its original definition. \<close>

unbundle sdl_syntax

declare [[literal_variables]]

subsection \<open> The scalar example \<close>

context SdL_example_sde
begin

lemma dSHP_example_syntax:
  "dSHP_example = (\<questiondown>x\<^sup>2 + y\<^sup>2 \<le> 1/3? ; x ::= x/2 ; {dx = -x/2 dt + x dW | x\<^sup>2 + y\<^sup>2 < 10})"
  by (simp add: dSHP_example_def)

text \<open> An assigned expression may contain @{text "+"} without parentheses. \<close>

lemma "(x ::= x + 1 ; y ::= 2) = SHP_assign [x \<leadsto> x + 1] ; SHP_assign [y \<leadsto> 2]"
  by simp

lemma dSdL_system_syntax: "dSdL_system = \<langle>dSHP_example\<rangle> (x\<^sup>2 + y\<^sup>2)\<^sub>S"
  by (simp add: dSdL_system_def)

end

context SdL_example_fresh
begin

lemma dfSHP_example_syntax:
  "dfSHP_example = (\<questiondown>x\<^sup>2 + y\<^sup>2 \<le> 1/3? ; x ::= x/2 ; {dx = -x/2 dt + x dW | x\<^sup>2 + y\<^sup>2 < 10}\<^sub>F)"
  by (simp add: dfSHP_example_def)

lemma dfSdL_system_syntax: "dfSdL_system = \<langle>dfSHP_example\<rangle> (x\<^sup>2 + y\<^sup>2)\<^sub>S"
  by (simp add: dfSdL_system_def)

end

subsection \<open> The thermostat \<close>

context thermostat_sde
begin

lemma dsystem_syntax:
  "dsystem =
    (temp ::= 20 ;
     LOOP (
       IF temp \<le> 20 THEN state ::= On ELSE state ::= Off ;
       IF state = On
         THEN {dtemp = temp + increase_rate dt + 0.1 dW | temp < 25}
         ELSE {dtemp = temp - decrease_rate dt + 0.1 dW | temp > 20}))"
  by (simp add: dsystem_def dupdate_state_def dOn_SDE_def dOff_SDE_def)

end

context thermostat_fresh
begin

lemma dfsystem_syntax:
  "dfsystem =
    (temp ::= 20 ;
     LOOP (
       IF temp \<le> 20 THEN state ::= On ELSE state ::= Off ;
       IF state = On
         THEN {dtemp = temp + increase_rate dt + 0.1 dW | temp < 25}\<^sub>F
         ELSE {dtemp = temp - decrease_rate dt + 0.1 dW | temp > 20}\<^sub>F))"
  by (simp add: dfsystem_def dfupdate_state_def dfOn_SDE_def dfOff_SDE_def)

text \<open> Heating never overshoots: the result of @{text SdL_Fresh_thermostat}, stated in the
  new syntax. \<close>

lemma dfOn_SDE_temp_bound_syntax:
  "get\<^bsub>temp\<^esub> k \<le> 25 \<Longrightarrow> app_sdl (\<langle>dfOn_SDE\<rangle> (temp)\<^sub>S) (k, \<omega>) () \<le> 25"
  using dfOn_SDE_temp_bound by (simp add: SEXP_def)

text \<open> The box is the dual of the diamond. \<close>

lemma "|dfOn_SDE] (temp)\<^sub>S = - \<langle>dfOn_SDE\<rangle> (- (temp)\<^sub>S)"
  by (simp add: dfbox_def)

end

subsection \<open> Two independent noises \<close>

context SdL_example_2noise
begin

abbreviation "xy \<equiv> x +\<^sub>L y"

lemma dSHP_example_2noise_syntax:
  "dSHP_example_2noise =
    (\<questiondown>x\<^sup>2 + y\<^sup>2 \<le> 1/3? ; x ::= x/2 ;
     {dxy = (- x, - y) dt + (\<lambda>i. if i then (x, 0) else (0, y)) dW\<^sub>i | x\<^sup>2 + y\<^sup>2 < 10})"
  by (simp add: dSHP_example_2noise_def noise2_b_def noise2_\<sigma>_def SEXP_def)

lemma dfSHP_example_2noise_syntax:
  "dfSHP_example_2noise =
    (\<questiondown>x\<^sup>2 + y\<^sup>2 \<le> 1/3? ; x ::= x/2 ;
     {dxy = (- x, - y) dt + (\<lambda>i. if i then (x, 0) else (0, y)) dW\<^sub>i | x\<^sup>2 + y\<^sup>2 < 10}\<^sub>F)"
  by (simp add: dfSHP_example_2noise_def noise2_b_def noise2_\<sigma>_def SEXP_def)

end

text \<open> Printing: the definitions below display in the new syntax. \<close>

context thermostat_fresh
begin
thm dfsystem_def dfupdate_state_def
end

context SdL_example_sde
begin
thm dSHP_example_def dSdL_system_def
end

end

theory SdL_Fresh_thermostat_clock
  imports SdL_Fresh_horizon "Ito_Integral.Ito_Dynkin_Vector_Extras"
begin

section \<open> The thermostat with a clock: a bound over a time horizon \<close>

text \<open> MS.4. The thermostat of @{text SdL_Fresh_loop}, with a clock variable that evolves
  by @{text dt} beside the temperature in a two-dimensional fresh SDE on the lens
  @{text "temp +\<^sub>L clock"}. The loop runs while @{text "clock < T"}, so the run observes the
  temperature exactly on the time interval @{text "[0, T]"}, and the bound is explicit in @{text T}
  (SOUNDNESS.md, entry 41). \<close>

declare [[literal_variables]]

subsection \<open> The model \<close>

dataspace thermostat_clk = thermostat +
  variables clock :: real

locale thermostat_clock = thermostat_loop + thermostat_clk increase_rate decrease_rate temp state clock
  for clock +
  assumes clock_put_meas: "(\<lambda>(k, v). put\<^bsub>clock\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    and clock_get_meas [measurable]: "get\<^bsub>clock\<^esub> \<in> borel_measurable S"
begin

abbreviation "tc \<equiv> temp +\<^sub>L clock"

abbreviation On_b where
  "On_b \<equiv> \<lambda>s. (get\<^bsub>temp\<^esub> s + increase_rate, 1::real)"
abbreviation Off_b where
  "Off_b \<equiv> \<lambda>s. (get\<^bsub>temp\<^esub> s - decrease_rate, 1::real)"
abbreviation tc_\<sigma> where
  "tc_\<sigma> \<equiv> \<lambda>(s::'s) (_::unit). (0.1::real, 0::real)"

definition "dfOnT T \<equiv> SDE_fresh tc On_b tc_\<sigma> (temp < 25 \<and> clock < T)\<^sub>e"
definition "dfOffT T \<equiv> SDE_fresh tc Off_b tc_\<sigma> (temp > 20 \<and> clock < T)\<^sub>e"

definition "dfmodeT T \<equiv> SHP_cond (\<lambda>z. (state = On)\<^sub>e (fst z)) (dfOnT T) (dfOffT T)"

definition "dfbodyT T \<equiv> dftest (clock < T)\<^sub>e ; (dfupdate_state ; dfmodeT T)"

definition "dfsystemT T \<equiv> dfassign [temp \<leadsto> 20, clock \<leadsto> 0] ; SHP_star (dfbodyT T)"

definition heat_rate :: "real \<Rightarrow> real" where
  "heat_rate \<beta> = \<beta> * (25 + increase_rate) + \<beta>\<^sup>2 / 200"

definition "IcT T n = {k \<in> space S. T \<le> get\<^bsub>clock\<^esub> k \<or>
   (if even n then get\<^bsub>temp\<^esub> k \<le> 20 else get\<^bsub>temp\<^esub> k = 25)}"

definition "Dover T c = {z \<in> space (S \<Otimes>\<^sub>M M). ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) z () \<and>
   app_sdl ftemp z () \<le> ereal c}"

definition "Dfast T u = {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>temp\<^esub> (fst z) \<le> 20 \<and>
   (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) z ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
     get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> (fst z) + u)}"

definition "Dback T = {z \<in> space (S \<Otimes>\<^sub>M M).
   (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) z ()) = Some z' \<and> get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> (fst z))}"

abbreviation "Z0 Z \<equiv> put\<^bsub>clock\<^esub> (put\<^bsub>temp\<^esub> Z 20) 0"

subsection \<open> Slices, the scale function and the exponential test functions \<close>

lemma tc_vwb: "vwb_lens tc" by (simp add: plus_vwb_lens)

lemma tc_get [simp]:
  "get\<^bsub>temp\<^esub> (put\<^bsub>tc\<^esub> k v) = fst v" "get\<^bsub>clock\<^esub> (put\<^bsub>tc\<^esub> k v) = snd v"
  by (simp_all add: lens_plus_def split_beta lens_indep_get)

lemma tc_get_pair: "get\<^bsub>tc\<^esub> k = (get\<^bsub>temp\<^esub> k, get\<^bsub>clock\<^esub> k)"
  by (simp add: lens_plus_def)

lemma On_slice: "{v. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)} = {v. fst v < 25 \<and> snd v < T}"
  by simp

lemma Off_slice: "{v. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)} = {v. 20 < fst v \<and> snd v < T}"
  by simp

lemma tc_fst_c2: "ito_c2_on_md A (\<lambda>v::real \<times> real. fst v) (\<lambda>_. fst_blinfun) (\<lambda>_. 0)"
  using ito_c2_on_md_blinfun_affine[of A fst_blinfun 0] by simp

abbreviation "sOffd \<equiv> scale_dens decrease_rate 0.1"
abbreviation "sOffd' \<equiv> (\<lambda>y. - (2 * (y - decrease_rate) / 0.1\<^sup>2) * scale_dens decrease_rate 0.1 y)"

lemma Off_scale_c2_on:
  "ito_c2_on_md {v. 20 < fst v \<and> snd v < T} (\<lambda>v. sOff (fst v))
     (\<lambda>v. sOffd (fst v) *\<^sub>R fst_blinfun)
     (\<lambda>v. sOffd (fst v) *\<^sub>R 0 + sOffd' (fst v) *\<^sub>R (blinfun_scaleR_left fst_blinfun o\<^sub>L fst_blinfun))"
  apply (rule ito_c2_on_md_compose_real_on[where U="{20<..}"])
  using scale_fn_c2[of 20 decrease_rate "0.1"] apply simp
  using ito_c2_on_md_blinfun_affine[of "{v. 20 < fst v \<and> snd v < T}" fst_blinfun 0] apply simp
  by auto

lemma Off_scale_c2T: "sde_c2_md tc (temp > 20 \<and> clock < T)\<^sub>e (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))"
  unfolding sde_c2_md_def
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)} (\<lambda>v. sOff (get\<^bsub>temp\<^esub> (put\<^bsub>tc\<^esub> k v))) D D2"
    unfolding Off_slice tc_get using Off_scale_c2_on by blast
  show "continuous_on (closure {v. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)}) (\<lambda>v. sOff (get\<^bsub>temp\<^esub> (put\<^bsub>tc\<^esub> k v)))"
    unfolding tc_get by (rule continuous_on_compose2[OF scale_fn_cont continuous_on_fst]) (auto intro: continuous_intros)
qed

lemma Off_open: "sde_open tc (temp > 20 \<and> clock < T)\<^sub>e"
  unfolding sde_open_def Off_slice by (intro allI open_Collect_conj open_Collect_less continuous_intros)

lemma Off_scale_genT:
  "(temp > 20 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k))) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl ((temp > 20 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "20 < get\<^bsub>temp\<^esub> k \<and> get\<^bsub>clock\<^esub> k < T")
    case True
    have pg: "put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k) = k" using tc_vwb by simp
    have "app_sdl (L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) (put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k)) \<omega> =
        ereal (ito_generator_md (\<lambda>u. Off_b (put\<^bsub>tc\<^esub> k u)) (\<lambda>i u. tc_\<sigma> (put\<^bsub>tc\<^esub> k u) i)
          (\<lambda>v. sOffd (fst v) *\<^sub>R fst_blinfun)
          (\<lambda>v. sOffd (fst v) *\<^sub>R 0 + sOffd' (fst v) *\<^sub>R (blinfun_scaleR_left fst_blinfun o\<^sub>L fst_blinfun)) (get\<^bsub>tc\<^esub> k))"
      by (rule L_md_SdL_fun_slice[OF tc_vwb Off_open]) (use Off_scale_c2_on[of T] True in \<open>auto simp: tc_get_pair\<close>)
    also have "\<dots> = 0"
      by (simp add: ito_generator_md_def tc_get_pair blinfun.scaleR_left blinfun_scaleR_left.rep_eq blinfun.diff_left blinfun.minus_left blinfun_apply_blinfun_compose
          scale_dens_def field_simps power2_eq_square)
    finally have "app_sdl (L_md tc Off_b tc_\<sigma> (SdL_fun (\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)))) k \<omega> = 0"
      by (simp only: pg)
    then show ?thesis using True
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis
      by (auto simp: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

lemma ito_c2_on_exp: "ito_c2_on UNIV exp exp exp"
  by (simp add: ito_c2_on_def DERIV_exp continuous_on_exp continuous_on_id)

abbreviation "tc_lin a b \<equiv> a *\<^sub>R fst_blinfun + b *\<^sub>R (snd_blinfun :: (real \<times> real) \<Rightarrow>\<^sub>L real)"

lemma tc_lin_apply [simp]: "blinfun_apply (tc_lin a b) v = a * fst v + b * snd v"
  by (simp add: blinfun.add_left blinfun.scaleR_left)

lemma tc_exp_c2_on:
  "ito_c2_on_md A (\<lambda>v. exp (a * fst v + b * snd v + e))
     (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R tc_lin a b)
     (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R 0 + exp (a * fst v + b * snd v + e) *\<^sub>R (blinfun_scaleR_left (tc_lin a b) o\<^sub>L tc_lin a b))"
  using ito_c2_on_md_compose_real[OF ito_c2_on_exp ito_c2_on_md_blinfun_affine[of A "tc_lin a b" e]] by simp

lemma tc_exp_c2: "sde_c2_md tc H (\<lambda>s. exp (a * get\<^bsub>temp\<^esub> s + b * get\<^bsub>clock\<^esub> s + e))"
  unfolding sde_c2_md_def tc_get
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. H (put\<^bsub>tc\<^esub> k v)} (\<lambda>v. exp (a * fst v + b * snd v + e)) D D2"
    using tc_exp_c2_on by blast
  show "continuous_on (closure {v. H (put\<^bsub>tc\<^esub> k v)}) (\<lambda>v. exp (a * fst v + b * snd v + e))"
    by (intro continuous_intros)
qed

lemma tc_exp_gen:
  assumes Hop: "sde_open tc H" and Hk: "H k"
  shows "app_sdl (L_md tc bb (\<lambda>s (_::unit). (s1, s2)) (SdL_fun (\<lambda>s. exp (a * get\<^bsub>temp\<^esub> s + b * get\<^bsub>clock\<^esub> s + e)))) k \<omega>
     = ereal (exp (a * get\<^bsub>temp\<^esub> k + b * get\<^bsub>clock\<^esub> k + e) * (a * fst (bb k) + b * snd (bb k) + (a * s1 + b * s2)\<^sup>2 / 2))"
proof -
  have pg: "put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k) = k" using tc_vwb by simp
  have "app_sdl (L_md tc bb (\<lambda>s (_::unit). (s1, s2)) (SdL_fun (\<lambda>s. exp (a * get\<^bsub>temp\<^esub> s + b * get\<^bsub>clock\<^esub> s + e)))) (put\<^bsub>tc\<^esub> k (get\<^bsub>tc\<^esub> k)) \<omega>
     = ereal (ito_generator_md (\<lambda>u. bb (put\<^bsub>tc\<^esub> k u)) (\<lambda>(i::unit) u. (s1, s2))
          (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R tc_lin a b)
          (\<lambda>v. exp (a * fst v + b * snd v + e) *\<^sub>R 0 + exp (a * fst v + b * snd v + e) *\<^sub>R (blinfun_scaleR_left (tc_lin a b) o\<^sub>L tc_lin a b))
          (get\<^bsub>tc\<^esub> k))"
    by (rule L_md_SdL_fun_slice[OF tc_vwb Hop]) (use tc_exp_c2_on pg Hk in \<open>auto simp: tc_get_pair\<close>)
  also have "\<dots> = ereal (exp (a * get\<^bsub>temp\<^esub> k + b * get\<^bsub>clock\<^esub> k + e) * (a * fst (bb k) + b * snd (bb k) + (a * s1 + b * s2)\<^sup>2 / 2))"
    using pg by (simp add: ito_generator_md_def tc_get_pair blinfun.scaleR_left blinfun_scaleR_left.rep_eq
        blinfun.add_left blinfun_apply_blinfun_compose power2_eq_square algebra_simps)
  finally show ?thesis by (simp only: pg)
qed


lemma put_tc_meas: "(\<lambda>(k, v). put\<^bsub>tc\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
proof -
  have a: "(\<lambda>p. (fst p, snd (snd p :: real \<times> real))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel"
    unfolding borel_prod[symmetric] by measurable
  have b: "(\<lambda>p. put\<^bsub>clock\<^esub> (fst p) (snd (snd p :: real \<times> real))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using measurable_compose[OF a clock_put_meas] by (simp add: split_beta')
  have c: "(\<lambda>p. (put\<^bsub>clock\<^esub> (fst p) (snd (snd p :: real \<times> real)), fst (snd p))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel"
    using b unfolding borel_prod[symmetric] by measurable
  have "(\<lambda>p. put\<^bsub>temp\<^esub> (put\<^bsub>clock\<^esub> (fst p) (snd (snd p :: real \<times> real))) (fst (snd p))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using measurable_compose[OF c temp_put_meas] by (simp add: split_beta')
  then show ?thesis by (simp add: lens_plus_def split_beta')
qed

lemma On_meas_md: "sde_meas_md S tc On_b tc_\<sigma> (temp < 25 \<and> clock < T)\<^sub>e"
  unfolding sde_meas_md_def
proof (intro conjI allI)
  show "(\<lambda>(k, v). put\<^bsub>tc\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule put_tc_meas)
  show "On_b \<in> borel_measurable S" by measurable
  show "\<And>i. (\<lambda>k. tc_\<sigma> k i) \<in> borel_measurable S" by simp
  show "{k \<in> space S. (temp < 25 \<and> clock < T)\<^sub>e k} \<in> sets S" by (simp; measurable)
  show "get\<^bsub>tc\<^esub> \<in> borel_measurable S" by (simp add: lens_plus_def; measurable)
  have e: "(\<lambda>(k, v). infdist v (- {u. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k u)})) =
      (\<lambda>p. infdist (snd p) (- {u::real \<times> real. fst u < 25 \<and> snd u < T}))"
    by (simp add: split_beta')
  have "continuous_on UNIV (\<lambda>v::real \<times> real. infdist v (- {u. fst u < 25 \<and> snd u < T}))"
    by (intro continuous_intros)
  then have "(\<lambda>v::real \<times> real. infdist v (- {u. fst u < 25 \<and> snd u < T})) \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_onI)
  then show "(\<lambda>(k, v). infdist v (- {u. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    unfolding e by measurable
qed

lemma On_open: "sde_open tc (temp < 25 \<and> clock < T)\<^sub>e"
  unfolding sde_open_def On_slice by (intro allI open_Collect_conj open_Collect_less continuous_intros)

abbreviation "\<psi> \<beta> \<equiv> (\<lambda>s. exp (\<beta> * get\<^bsub>temp\<^esub> s + (- heat_rate \<beta>) * get\<^bsub>clock\<^esub> s + 0))"

lemma heat_gen:
  assumes \<beta>: "0 \<le> \<beta>"
  shows "(temp < 25 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc On_b tc_\<sigma> (SdL_fun (\<psi> \<beta>)) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl ((temp < 25 \<and> clock < T)\<^sub>e \<longrightarrow>\<^sub>S L_md tc On_b tc_\<sigma> (SdL_fun (\<psi> \<beta>))) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "get\<^bsub>temp\<^esub> k < 25 \<and> get\<^bsub>clock\<^esub> k < T")
    case True
    have g: "app_sdl (L_md tc On_b tc_\<sigma> (SdL_fun (\<psi> \<beta>))) k \<omega> =
        ereal (\<psi> \<beta> k * (\<beta> * fst (On_b k) + (- heat_rate \<beta>) * snd (On_b k) + (\<beta> * 0.1 + (- heat_rate \<beta>) * 0)\<^sup>2 / 2))"
      by (rule tc_exp_gen[OF On_open[of T]]) (use True in simp)
    have "\<beta> * (get\<^bsub>temp\<^esub> k + increase_rate) - heat_rate \<beta> + (\<beta> * 0.1)\<^sup>2 / 2 \<le> 0"
      using True \<beta> by (simp add: heat_rate_def power2_eq_square algebra_simps mult_left_mono)
    then have "\<psi> \<beta> k * (\<beta> * fst (On_b k) + (- heat_rate \<beta>) * snd (On_b k) + (\<beta> * 0.1 + (- heat_rate \<beta>) * 0)\<^sup>2 / 2) \<le> 0"
      by (simp add: mult_nonneg_nonpos)
    then show ?thesis using True g
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis by (auto simp: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

lemma heat_ville:
  assumes k: "k \<in> space S" and \<beta>: "0 \<le> \<beta>" and lv: "0 < lv"
  shows "\<P>(\<omega> in M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (k, \<omega>) ())
    \<le> \<psi> \<beta> k / lv"
proof -
  have \<psi>m: "\<psi> \<beta> \<in> borel_measurable S" by measurable
  have fe: "dfresh_end (sigma (space M) {}) (dfassign id) k" by (rule dfresh_end_assign) (simp_all add: k)
  show ?thesis unfolding dfOnT_def
  proof (rule dfresh_diff_md[OF tc_exp_c2 On_meas_md \<psi>m _ heat_gen[OF \<beta>] lv fe])
    show "\<And>s. 0 \<le> \<psi> \<beta> s" by simp
    show "app_sdl (SdL_fdia (dfassign id) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (k, \<omega>) () \<le> ereal (lv * (\<psi> \<beta> k / lv))" for \<omega>
      using lv by (simp add: dfassign_def assign SdL_fun.rep_eq)
  qed
qed

subsection \<open> Measurability, coefficients, and non-vacuity of the two SDEs \<close>

lemma Off_meas_md: "sde_meas_md S tc Off_b tc_\<sigma> (temp > 20 \<and> clock < T)\<^sub>e"
  unfolding sde_meas_md_def
proof (intro conjI allI)
  show "(\<lambda>(k, v). put\<^bsub>tc\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule put_tc_meas)
  show "Off_b \<in> borel_measurable S" by measurable
  show "\<And>i. (\<lambda>k. tc_\<sigma> k i) \<in> borel_measurable S" by simp
  show "{k \<in> space S. (temp > 20 \<and> clock < T)\<^sub>e k} \<in> sets S" by (simp; measurable)
  show "get\<^bsub>tc\<^esub> \<in> borel_measurable S" by (simp add: lens_plus_def; measurable)
  have e: "(\<lambda>(k, v). infdist v (- {u. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k u)})) =
      (\<lambda>p. infdist (snd p) (- {u::real \<times> real. 20 < fst u \<and> snd u < T}))"
    by (simp add: split_beta')
  have "continuous_on UNIV (\<lambda>v::real \<times> real. infdist v (- {u. 20 < fst u \<and> snd u < T}))"
    by (intro continuous_intros)
  then have "(\<lambda>v::real \<times> real. infdist v (- {u. 20 < fst u \<and> snd u < T})) \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_onI)
  then show "(\<lambda>(k, v). infdist v (- {u. (temp > 20 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    unfolding e by measurable
qed

lemma On_coeffs: "sde_coeffs_md tc On_b tc_\<sigma> H"
proof (rule sde_coeffs_md_global[of 1])
  fix k i
  show "1-lipschitz_on UNIV (\<lambda>v. On_b (put\<^bsub>tc\<^esub> k v))"
    by (rule lipschitz_onI) (auto simp: dist_Pair_Pair dist_real_def)
  show "1-lipschitz_on UNIV (\<lambda>v. tc_\<sigma> (put\<^bsub>tc\<^esub> k v) i)"
    by (rule lipschitz_onI) auto
qed

lemma Off_coeffs: "sde_coeffs_md tc Off_b tc_\<sigma> H"
proof (rule sde_coeffs_md_global[of 1])
  fix k i
  show "1-lipschitz_on UNIV (\<lambda>v. Off_b (put\<^bsub>tc\<^esub> k v))"
    by (rule lipschitz_onI) (auto simp: dist_Pair_Pair dist_real_def)
  show "1-lipschitz_on UNIV (\<lambda>v. tc_\<sigma> (put\<^bsub>tc\<^esub> k v) i)"
    by (rule lipschitz_onI) auto
qed

text \<open> Non-vacuity (SOUNDNESS.md, entry 41): the SDEs are admissible wherever their domain holds. \<close>

lemma On_ok_md:
  "get\<^bsub>temp\<^esub> k < 25 \<Longrightarrow> get\<^bsub>clock\<^esub> k < T \<Longrightarrow> sde_ok_md tc On_b tc_\<sigma> (temp < 25 \<and> clock < T)\<^sub>e k"
  unfolding sde_ok_md_def by (intro conjI tc_vwb On_coeffs On_open) simp

lemma Off_ok_md:
  "20 < get\<^bsub>temp\<^esub> k \<Longrightarrow> get\<^bsub>clock\<^esub> k < T \<Longrightarrow> sde_ok_md tc Off_b tc_\<sigma> (temp > 20 \<and> clock < T)\<^sub>e k"
  unfolding sde_ok_md_def by (intro conjI tc_vwb Off_coeffs Off_open) simp

subsection \<open> The state space \<close>

lemma put_tc_meas1: "k \<in> space S \<Longrightarrow> put\<^bsub>tc\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  using measurable_compose[OF measurable_Pair1'[of k S borel] put_tc_meas] by (simp add: comp_def)

lemma put_tc_space: "k \<in> space S \<Longrightarrow> put\<^bsub>tc\<^esub> k v \<in> space S"
  using measurable_space[OF put_tc_meas1, of k v] by simp

lemma put_clock_meas: "k \<in> space S \<Longrightarrow> put\<^bsub>clock\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  using measurable_compose[OF measurable_Pair1'[of k S borel] clock_put_meas] by (simp add: comp_def)

lemma put_clock_space: "k \<in> space S \<Longrightarrow> put\<^bsub>clock\<^esub> k v \<in> space S"
  using measurable_space[OF put_clock_meas, of k v] by simp

lemma Z0_space: "Z \<in> space S \<Longrightarrow> Z0 Z \<in> space S"
  by (intro put_clock_space put_temp_space)

lemma subst_clock_temp: "[temp \<leadsto> 20, clock \<leadsto> 0] = (\<lambda>k. Z0 k)"
  by (simp add: fun_eq_iff subst_upd_def subst_id_def)

lemma temp_c2T: "sde_c2_md tc H (\<lambda>k. get\<^bsub>temp\<^esub> k)"
  unfolding sde_c2_md_def tc_get
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. H (put\<^bsub>tc\<^esub> k v)} (\<lambda>v. fst v) D D2"
    using tc_fst_c2 by blast
  show "continuous_on (closure {v. H (put\<^bsub>tc\<^esub> k v)}) (\<lambda>v. fst v)"
    by (intro continuous_intros)
qed

subsection \<open> The loop body \<close>

lemma dfupd_clock [simp]: "get\<^bsub>clock\<^esub> (dfupd k) = get\<^bsub>clock\<^esub> k"
  by (simp add: dfupd_def)

lemma dfbodyT_fin_pass: "get\<^bsub>clock\<^esub> k < T \<Longrightarrow>
   tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = tr_fin (SHP_trace (dfmodeT T) (dfupd k, \<omega>) ())"
  by (simp add: dfbodyT_def dftest_def fin_dseq fin_dtest dfupdate_fin)

lemma dfbodyT_ends: "get\<^bsub>clock\<^esub> k < T \<Longrightarrow> dends (dfbodyT T) k \<omega> =
   (if get\<^bsub>temp\<^esub> k \<le> 20 then dends (dfOnT T) (dfupd k) \<omega> else dends (dfOffT T) (dfupd k) \<omega>)"
  by (simp add: dends_def dfbodyT_fin_pass dfmodeT_def SHP_cond.rep_eq dfupd_state)

lemma dfbodyT_end_state: "get\<^bsub>clock\<^esub> k < T \<Longrightarrow> dend_state (dfbodyT T) k \<omega> =
   (if get\<^bsub>temp\<^esub> k \<le> 20 then dend_state (dfOnT T) (dfupd k) \<omega> else dend_state (dfOffT T) (dfupd k) \<omega>)"
  by (simp add: dend_state_def dfbodyT_fin_pass dfmodeT_def SHP_cond.rep_eq dfupd_state)

lemma dfbodyT_not_ends: "\<not> get\<^bsub>clock\<^esub> k < T \<Longrightarrow> \<not> dends (dfbodyT T) k \<omega>"
  by (simp add: dends_def dfbodyT_def dftest_def fin_dseq fin_dtest)

lemma dfbodyT_dia: "get\<^bsub>clock\<^esub> k < T \<Longrightarrow> app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () =
   sup (ereal (get\<^bsub>temp\<^esub> k)) (if get\<^bsub>temp\<^esub> k \<le> 20 then app_sdl (SdL_fdia (dfOnT T) ftemp) (dfupd k, \<omega>) ()
                                 else app_sdl (SdL_fdia (dfOffT T) ftemp) (dfupd k, \<omega>) ())"
proof -
  assume c: "get\<^bsub>clock\<^esub> k < T"
  have le: "app_sdl ftemp (dfupd k, \<omega>) () \<le> app_sdl (SdL_fdia \<gamma> ftemp) (dfupd k, \<omega>) ()" for \<gamma>
    by (rule sdl_le_app[OF dfdia_ge])
  have e: "app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () = app_sdl (SdL_fdia (dfupdate_state ; dfmodeT T) ftemp) (k, \<omega>) ()"
    using c by (simp add: dfbodyT_def dftest_def dtest_seq)
  show ?thesis
    using c le[of "dfOnT T"] le[of "dfOffT T"] unfolding e
    by (simp add: dfmodeT_def seq_eq sup_sdl_app dfupdate_dia dfend_app
        dfupdate_fin dcond dfupd_state max.assoc max.absorb2 ftemp_app SdL_fun.rep_eq)
qed

lemma dfbodyT_blocks:
  "\<not> get\<^bsub>clock\<^esub> k < T \<Longrightarrow> tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = None \<and>
     app_sdl (SdL_fdia (dfbodyT T) f) (k, \<omega>) () = app_sdl f (k, \<omega>) ()"
  by (simp add: dfbodyT_def dftest_def dtest_seq fin_dseq fin_dtest)

lemma dfresh_meas_modeT: "dfresh_meas (dfmodeT T)"
  unfolding dfmodeT_def dfOnT_def dfOffT_def
proof (rule dfresh_meas_cond[OF _ dfresh_meas_dSDE_fresh_md[OF On_meas_md] dfresh_meas_dSDE_fresh_md[OF Off_meas_md]])
  have "{z \<in> space (S \<Otimes>\<^sub>M M). (state = On)\<^sub>e (fst z)} = fst -` {k \<in> space S. get\<^bsub>state\<^esub> k = On} \<inter> space (S \<Otimes>\<^sub>M M)"
    by (auto simp: space_pair_measure)
  then show "{z \<in> space (S \<Otimes>\<^sub>M M). (state = On)\<^sub>e (fst z)} \<in> sets (S \<Otimes>\<^sub>M M)"
    using measurable_sets[OF measurable_fst state_get_meas] by simp
qed

lemma dfresh_meas_OffT: "dfresh_meas (dfOffT T)"
  unfolding dfOffT_def by (rule dfresh_meas_dSDE_fresh_md[OF Off_meas_md])

lemma dfresh_meas_OnT: "dfresh_meas (dfOnT T)"
  unfolding dfOnT_def by (rule dfresh_meas_dSDE_fresh_md[OF On_meas_md])

lemma dfresh_meas_bodyT: "dfresh_meas (dfbodyT T)"
  unfolding dfbodyT_def dftest_def
proof (rule dfresh_meas_seq[OF dfresh_meas_test dfresh_meas_seq[OF dfresh_meas_update dfresh_meas_modeT]])
  show "{z \<in> space (S \<Otimes>\<^sub>M M). (clock < T)\<^sub>e (fst z)} \<in> sets (S \<Otimes>\<^sub>M M)"
    by (simp add: expr_defs; measurable)
qed

lemma dfresh_end_modeT: "k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P (dfmodeT T) k"
proof -
  assume k: "k \<in> space S"
  obtain P where P: "dfresh_end P (dfOnT T) k"
    using dfresh_end_dSDE_md_all[OF tc_vwb k put_tc_meas1[OF k]] unfolding dfOnT_def by fastforce
  obtain Q where Q: "dfresh_end Q (dfOffT T) k"
    using dfresh_end_dSDE_md_all[OF tc_vwb k put_tc_meas1[OF k]] unfolding dfOffT_def by fastforce
  show ?thesis unfolding dfmodeT_def
    by (rule dfresh_end_dcond_state[where B="\<lambda>k. (state = On)\<^sub>e k", OF P Q])
qed

lemma dfresh_end_bodyT: "k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P (dfbodyT T) k"
proof -
  assume k: "k \<in> space S"
  have mpos: "dfresh_meas_pos (dfupdate_state ; dfmodeT T)"
    by (rule dfresh_meas_pos[OF dfresh_meas_seq[OF dfresh_meas_update dfresh_meas_modeT]])
  have upd: "\<exists>P. dfresh_end P (dfupdate_state ; dfmodeT T) k'" if k': "k' \<in> space S" for k'
  proof -
    obtain P where P: "dfresh_end P dfupdate_state k'" using dfresh_end_update[OF k'] by blast
    define Q where "Q k'' = (SOME P. dfresh_end P (dfmodeT T) k'')" for k''
    have Q: "dfresh_end (Q k'') (dfmodeT T) k''" if "k'' \<in> space S" for k''
      using dfresh_end_modeT[OF that] unfolding Q_def by (rule someI_ex)
    show ?thesis
      using dfresh_end_seq[OF P Q dfresh_meas_pos[OF dfresh_meas_modeT]] by blast
  qed
  obtain P where P: "dfresh_end P (dftest (clock < T)\<^sub>e) k"
    unfolding dftest_def using dfresh_end_test[OF k] by blast
  define Q where "Q k'' = (SOME P. dfresh_end P (dfupdate_state ; dfmodeT T) k'')" for k''
  have Q: "dfresh_end (Q k'') (dfupdate_state ; dfmodeT T) k''" if "k'' \<in> space S" for k''
    using upd[OF that] unfolding Q_def by (rule someI_ex)
  show ?thesis unfolding dfbodyT_def
    using dfresh_end_seq[OF P Q mpos] by blast
qed

lemma dshp_rcont_bodyT: "shp_rcont (dfbodyT T) ftemp"
  unfolding dfbodyT_def dftest_def dfupdate_state_def dfmodeT_def dfOnT_def dfOffT_def dfassign_def
  by (intro dshp_rcont_seq dshp_rcont_test dshp_rcont_cond dshp_rcont_assign dshp_rcont_dSDE_fresh_md temp_c2T)

lemma dfsystemT_dia:
  "app_sdl (SdL_fdia (dfsystemT T) ftemp) (Z, \<omega>) () =
    max (max (ereal (get\<^bsub>temp\<^esub> Z)) 20) (app_sdl (SdL_fdia (SHP_star (dfbodyT T)) ftemp) (Z0 Z, \<omega>) ())"
  by (simp add: dfsystemT_def seq_eq sup_sdl_app dfassign_def assign dfend_assign subst_clock_temp
      SdL_fun.rep_eq)

lemma OnT_temp_bound:
  assumes "get\<^bsub>temp\<^esub> k < 25" "get\<^bsub>clock\<^esub> k < T"
  shows "app_sdl (SdL_fdia (dfOnT T) ftemp) (k, \<omega>) () \<le> 25"
  unfolding dfOnT_def
proof (rule dSDE_fresh_md_mon[OF tc_vwb])
  show "(temp < 25 \<and> clock < T)\<^sub>e k" using assms by simp
  fix v \<omega>' assume v: "v \<in> closure {v. (temp < 25 \<and> clock < T)\<^sub>e (put\<^bsub>tc\<^esub> k v)}"
  have cl: "closure {v :: real \<times> real. fst v < 25 \<and> snd v < T} \<subseteq> {v. fst v \<le> 25}"
    by (rule closure_minimal) (auto intro!: closed_Collect_le continuous_intros)
  show "app_sdl ftemp (put\<^bsub>tc\<^esub> k v, \<omega>') () \<le> 25" using v cl by (auto simp: On_slice SdL_fun.rep_eq)
qed

lemma Off_stepT:
  assumes k: "k \<in> space S" and t: "get\<^bsub>temp\<^esub> k \<le> 25" and c: "25 < c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfOffT T) ftemp) (k, \<omega>) ()}
    \<le> ennreal (sOff 25 / sOff c)"
proof -
  let ?\<phi> = "\<lambda>k. sOff (get\<^bsub>temp\<^esub> k)"
  let ?g = "lift_sdl (SdL_fun ?\<phi>)"
  have sc: "0 < sOff c" using c by (intro scale_fn_pos) simp
  have \<phi>m: "?\<phi> \<in> borel_measurable S"
    using measurable_compose[OF temp_get_meas borel_measurable_continuous_onI[OF scale_fn_cont]]
    by (simp add: comp_def)
  have nn: "\<And>s. 0 \<le> ?\<phi> s" by (rule scale_fn_nonneg)
  have fe: "dfresh_end (sigma (space M) {}) (dfassign id) k" by (rule dfresh_end_assign) (simp_all add: k)
  have pre: "app_sdl (SdL_fdia (dfassign id) ?g) (k, \<omega>) () \<le> ereal (sOff c * (sOff 25 / sOff c))" for \<omega>
    using sc scale_fn_mono[OF t] by (simp add: dfassign_def assign SdL_fun.rep_eq)
  have P: "\<P>(\<omega> in M. ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOffT T) ?g) (k, \<omega>) ())
      \<le> sOff 25 / sOff c"
    unfolding dfOffT_def
    by (rule dfresh_diff_md[OF Off_scale_c2T Off_meas_md \<phi>m nn Off_scale_genT sc fe pre])
  have E': "{\<omega>\<in>space M. ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOffT T) ?g) (k, \<omega>) ()} \<in> sets M"
    by (rule dfresh_dfdia_sets[OF dfresh_meas_seq[OF dfresh_meas_assign dfresh_meas_OffT] lift_fun_meas[OF \<phi>m] _ k])
      (simp_all add: dfassign_def dfOffT_def dshp_rcont_seq dshp_rcont_assign dshp_rcont_dSDE_fresh_md[OF Off_scale_c2T])
  have incl: "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfOffT T) ftemp) (k, \<omega>) ()}
      \<subseteq> {\<omega>\<in>space M. ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOffT T) ?g) (k, \<omega>) ()}"
  proof safe
    fix \<omega> assume \<omega>: "\<omega> \<in> space M" and lt: "ereal c < app_sdl (SdL_fdia (dfOffT T) ftemp) (k, \<omega>) ()"
    have "ereal (sOff c) \<le> app_sdl (SdL_fdia (dfOffT T) ?g) (k, \<omega>) ()"
    proof (rule dfdia_level_mono[OF _ lt])
      fix v assume "ereal c < app_sdl ftemp v ()"
      then show "ereal (sOff c) \<le> app_sdl ?g v ()"
        by (cases v) (simp add: SdL_fun.rep_eq scale_fn_mono)
    qed
    also have "\<dots> \<le> app_sdl (SdL_fdia (dfassign id ; dfOffT T) ?g) (k, \<omega>) ()"
      by (simp add: seq_eq sup_sdl_app dfassign_def dfend_assign)
    finally show "ereal (sOff c) \<le> app_sdl (SdL_fdia (dfassign id ; dfOffT T) ?g) (k, \<omega>) ()" .
  qed
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  show ?thesis
    by (rule order_trans[OF emeasure_mono[OF incl E']])
      (simp only: finite_measure.emeasure_eq_measure[OF fm] ennreal_leI[OF P])
qed

text \<open> The clock never decreases along a fresh SDE whose clock drift is 1 and whose clock has no
  noise. For every @{text "\<mu> > 0"}, the process @{text "exp (\<mu> (clock k - clock s))"} is a
  supermartingale (generator @{text "-\<mu> \<cdot> exp (\<dots>) \<le> 0"}), so by Ville's inequality the probability
  that the clock ever drops by @{text \<epsilon>} is at most @{text "exp (-\<mu> \<epsilon>)"}. \<close>

lemma clock_drop_null:
  assumes mm: "sde_meas_md S tc bb tc_\<sigma> H" and op: "sde_open tc H" and b1: "\<And>s. snd (bb s) = 1"
    and k: "k \<in> space S" and \<epsilon>: "0 < \<epsilon>"
  shows "emeasure M (dend_in (SDE_fresh tc bb tc_\<sigma> H) k
      {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) \<le> get\<^bsub>clock\<^esub> k - \<epsilon>}) = 0"
proof -
  define \<alpha> where "\<alpha> = SDE_fresh tc bb tc_\<sigma> H"
  define D where "D = {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) \<le> get\<^bsub>clock\<^esub> k - \<epsilon>}"
  obtain P where P: "dfresh_end P \<alpha> k"
    unfolding \<alpha>_def using dfresh_end_dSDE_md_all[OF tc_vwb k put_tc_meas1[OF k]] by blast
  have fe: "dfresh_end (sigma (space M) {}) (dfassign id) k" by (rule dfresh_end_assign) (simp_all add: k)
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have Dsets: "D \<in> sets (S \<Otimes>\<^sub>M M)" unfolding D_def by measurable
  have Es: "dend_in \<alpha> k D \<in> sets M" unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P Dsets])
  have bound: "measure M (dend_in \<alpha> k D) \<le> exp (- (\<mu> * \<epsilon>))" if \<mu>: "0 < \<mu>" for \<mu>
  proof -
    let ?\<phi> = "\<lambda>s. exp (0 * get\<^bsub>temp\<^esub> s + (- \<mu>) * get\<^bsub>clock\<^esub> s + \<mu> * get\<^bsub>clock\<^esub> k)"
    define lv where "lv = exp (\<mu> * \<epsilon>)"
    have lv: "0 < lv" by (simp add: lv_def)
    have \<phi>m: "?\<phi> \<in> borel_measurable S" by measurable
    have nn: "\<And>s. 0 \<le> ?\<phi> s" by simp
    have gen: "H \<longrightarrow>\<^sub>S L_md tc bb tc_\<sigma> (SdL_fun ?\<phi>) \<le> 0"
    proof (rule SdL_leqI)
      fix k' \<omega>'
      show "app_sdl (H \<longrightarrow>\<^sub>S L_md tc bb tc_\<sigma> (SdL_fun ?\<phi>)) k' \<omega>' \<le> app_sdl 0 k' \<omega>'"
      proof (cases "H k'")
        case True
        have g: "app_sdl (L_md tc bb tc_\<sigma> (SdL_fun ?\<phi>)) k' \<omega>' =
            ereal (?\<phi> k' * (0 * fst (bb k') + (- \<mu>) * snd (bb k') + (0 * 0.1 + (- \<mu>) * 0)\<^sup>2 / 2))"
          by (rule tc_exp_gen[OF op True])
        have "?\<phi> k' * (0 * fst (bb k') + (- \<mu>) * snd (bb k') + (0 * 0.1 + (- \<mu>) * 0)\<^sup>2 / 2) \<le> 0"
          using \<mu> by (simp add: b1 mult_nonneg_nonpos)
        then show ?thesis using True g
          by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
      next
        case False
        then show ?thesis by (auto simp: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
      qed
    qed
    have pk: "?\<phi> k = 1" by simp
    have V: "\<P>(\<omega> in M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ())
        \<le> ?\<phi> k / lv"
      unfolding \<alpha>_def
    proof (rule dfresh_diff_md[OF tc_exp_c2 mm \<phi>m nn gen lv fe])
      show "app_sdl (SdL_fdia (dfassign id) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) () \<le> ereal (lv * (?\<phi> k / lv))" for \<omega>
        using lv by (simp add: dfassign_def assign SdL_fun.rep_eq)
    qed
    have rc: "shp_rcont (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))"
      unfolding \<alpha>_def dfassign_def
      by (rule dshp_rcont_seq[OF dshp_rcont_assign dshp_rcont_dSDE_fresh_md[OF tc_exp_c2]])
    have Vs: "{\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ()} \<in> sets M"
      unfolding \<alpha>_def
      by (rule dfresh_dfdia_sets[OF dfresh_meas_seq[OF dfresh_meas_assign dfresh_meas_dSDE_fresh_md[OF mm]] lift_fun_meas[OF \<phi>m] rc[unfolded \<alpha>_def] k])
        (rule measurable_ident)
    have incl: "dend_in \<alpha> k D \<subseteq>
        {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ()}"
    proof
      fix \<omega> assume \<omega>: "\<omega> \<in> dend_in \<alpha> k D"
      then have \<omega>M: "\<omega> \<in> space M" and en: "dends \<alpha> k \<omega>"
        and Dm: "(dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> D" by (simp_all add: dend_in_def)
      have cl: "get\<^bsub>clock\<^esub> (dend_state \<alpha> k \<omega>) \<le> get\<^bsub>clock\<^esub> k - \<epsilon>" using Dm by (simp add: D_def)
      have mm1: "\<mu> * (\<epsilon> + get\<^bsub>clock\<^esub> (dend_state \<alpha> k \<omega>)) \<le> \<mu> * get\<^bsub>clock\<^esub> k"
        by (rule mult_left_mono[OF _ \<mu>[THEN less_imp_le]]) (use cl in linarith)
      have "ereal lv \<le> ereal (?\<phi> (dend_state \<alpha> k \<omega>))"
        unfolding lv_def using mm1 by (simp add: exp_le_cancel_iff algebra_simps)
      also have "\<dots> = app_sdl (lift_sdl (SdL_fun ?\<phi>)) (dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) ()"
        by (simp add: SdL_fun.rep_eq)
      also have "\<dots> \<le> app_sdl (SdL_fdia \<alpha> (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ()"
        using sdl_le_app[OF dfend_le, of \<alpha> "lift_sdl (SdL_fun ?\<phi>)" "(k, \<omega>)" "()"] en
        by (simp add: dfend_app dfin_eq)
      also have "\<dots> \<le> app_sdl (SdL_fdia (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ()"
        by (simp add: seq_eq sup_sdl_app dfassign_def dfend_assign)
      finally show "\<omega> \<in> {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ()}"
        using \<omega>M by simp
    qed
    have "measure M (dend_in \<alpha> k D) \<le> measure M {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; \<alpha>) (lift_sdl (SdL_fun ?\<phi>))) (k, \<omega>) ()}"
      by (rule finite_measure.finite_measure_mono[OF fm incl Vs])
    also have "\<dots> \<le> ?\<phi> k / lv" using V by simp
    also have "\<dots> = exp (- (\<mu> * \<epsilon>))" using pk by (simp add: lv_def exp_minus inverse_eq_divide)
    finally show ?thesis .
  qed
  define p where "p = measure M (dend_in \<alpha> k D)"
  have p1: "p \<le> 1" unfolding p_def by (rule prob_space.prob_le_1[OF sdl_prob_space])
  have p0: "p = 0"
  proof (rule ccontr)
    assume "p \<noteq> 0"
    moreover have "0 \<le> p" unfolding p_def by simp
    ultimately have pp: "0 < p" by simp
    define \<mu> where "\<mu> = ln (2 / p) / \<epsilon>"
    have "1 < 2 / p" using pp p1 by (simp add: field_simps)
    then have \<mu>: "0 < \<mu>" unfolding \<mu>_def using \<epsilon> by (simp add: ln_gt_zero)
    have me: "\<mu> * \<epsilon> = ln (2 / p)" using \<epsilon> by (simp add: \<mu>_def)
    have "exp (- (\<mu> * \<epsilon>)) = p / 2" using pp by (simp add: me exp_minus exp_ln inverse_eq_divide)
    then have "p \<le> p / 2" using bound[OF \<mu>] unfolding p_def[symmetric] by simp
    then show False using pp by simp
  qed
  show ?thesis
    unfolding \<alpha>_def[symmetric] D_def[symmetric]
    using p0 Es by (simp add: p_def finite_measure.emeasure_eq_measure[OF fm])
qed

lemma clock_mono_gen:
  assumes mm: "sde_meas_md S tc bb tc_\<sigma> H" and op: "sde_open tc H" and b1: "\<And>s. snd (bb s) = 1"
    and k: "k \<in> space S"
  shows "AE \<omega> in M. dends (SDE_fresh tc bb tc_\<sigma> H) k \<omega> \<longrightarrow>
    get\<^bsub>clock\<^esub> k \<le> get\<^bsub>clock\<^esub> (dend_state (SDE_fresh tc bb tc_\<sigma> H) k \<omega>)"
proof -
  define \<alpha> where "\<alpha> = SDE_fresh tc bb tc_\<sigma> H"
  obtain P where P: "dfresh_end P \<alpha> k"
    unfolding \<alpha>_def using dfresh_end_dSDE_md_all[OF tc_vwb k put_tc_meas1[OF k]] by blast
  define D where "D m = {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) \<le> get\<^bsub>clock\<^esub> k - 1 / (real m + 1)}" for m
  have Dsets: "\<And>m. D m \<in> sets (S \<Otimes>\<^sub>M M)" unfolding D_def by measurable
  have ae1: "\<And>m. AE \<omega> in M. \<omega> \<notin> dend_in \<alpha> k (D m)"
  proof -
    fix m
    have Es: "dend_in \<alpha> k (D m) \<in> sets M" unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P Dsets])
    have "emeasure M (dend_in \<alpha> k (D m)) = 0"
      using clock_drop_null[OF mm op b1 k, of "1 / (real m + 1)"] unfolding D_def \<alpha>_def by simp
    then have "dend_in \<alpha> k (D m) \<in> null_sets M" using Es by (simp add: null_sets_def)
    then show "AE \<omega> in M. \<omega> \<notin> dend_in \<alpha> k (D m)" by (rule AE_not_in)
  qed
  have "AE \<omega> in M. \<forall>m. \<omega> \<notin> dend_in \<alpha> k (D m)" using ae1 by (simp add: AE_all_countable)
  then show ?thesis unfolding \<alpha>_def[symmetric] using AE_space
  proof eventually_elim
    case (elim \<omega>)
    show ?case
    proof (rule impI, rule ccontr)
      assume en: "dends \<alpha> k \<omega>" and nle: "\<not> get\<^bsub>clock\<^esub> k \<le> get\<^bsub>clock\<^esub> (dend_state \<alpha> k \<omega>)"
      obtain m where m: "inverse (real (Suc m)) < get\<^bsub>clock\<^esub> k - get\<^bsub>clock\<^esub> (dend_state \<alpha> k \<omega>)"
        using reals_Archimedean[of "get\<^bsub>clock\<^esub> k - get\<^bsub>clock\<^esub> (dend_state \<alpha> k \<omega>)"] nle by auto
      have sp: "(dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
        using dfresh_end_state_space[OF P _ en] dfe_sp[OF P _ en] elim by (simp add: space_pair_measure)
      have "(dend_state \<alpha> k \<omega>, dend_outcome \<alpha> k \<omega>) \<in> D m"
        using sp m by (simp add: D_def inverse_eq_divide add.commute)
      then have "\<omega> \<in> dend_in \<alpha> k (D m)" using elim en by (simp add: dend_in_def)
      then show False using elim by blast
    qed
  qed
qed

lemma body_clock_mono:
  assumes k: "k \<in> space S"
  shows "AE \<omega> in M. dends (dfbodyT T) k \<omega> \<longrightarrow> get\<^bsub>clock\<^esub> k \<le> get\<^bsub>clock\<^esub> (dend_state (dfbodyT T) k \<omega>)"
proof (cases "get\<^bsub>clock\<^esub> k < T")
  case False
  then show ?thesis by (simp add: dfbodyT_not_ends)
next
  case True
  have uS: "dfupd k \<in> space S" using k by (rule dfupd_space)
  show ?thesis
  proof (cases "get\<^bsub>temp\<^esub> k \<le> 20")
    case t: True
    have "AE \<omega> in M. dends (dfOnT T) (dfupd k) \<omega> \<longrightarrow>
        get\<^bsub>clock\<^esub> (dfupd k) \<le> get\<^bsub>clock\<^esub> (dend_state (dfOnT T) (dfupd k) \<omega>)"
      unfolding dfOnT_def by (rule clock_mono_gen[OF On_meas_md On_open _ uS]) simp
    then show ?thesis by eventually_elim (simp add: dfbodyT_ends[OF True] dfbodyT_end_state[OF True] t)
  next
    case t: False
    have "AE \<omega> in M. dends (dfOffT T) (dfupd k) \<omega> \<longrightarrow>
        get\<^bsub>clock\<^esub> (dfupd k) \<le> get\<^bsub>clock\<^esub> (dend_state (dfOffT T) (dfupd k) \<omega>)"
      unfolding dfOffT_def by (rule clock_mono_gen[OF Off_meas_md Off_open _ uS]) simp
    then show ?thesis by eventually_elim (simp add: dfbodyT_ends[OF True] dfbodyT_end_state[OF True] t)
  qed
qed

subsection \<open> The invariant and the overshoot term \<close>

lemma IcT_sets: "IcT T n \<in> sets S"
proof (cases "even n")
  case True then show ?thesis unfolding IcT_def by (simp; measurable)
next
  case False then show ?thesis unfolding IcT_def by (simp; measurable)
qed

lemma IcT_space: "k \<in> IcT T n \<Longrightarrow> k \<in> space S"
  unfolding IcT_def by simp

lemma Z0_IcT: "Z \<in> space S \<Longrightarrow> Z0 Z \<in> IcT T 0"
  by (simp add: IcT_def Z0_space)

lemma IcT_step:
  assumes k: "k \<in> IcT T n"
  shows "AE \<omega> in M. dends (dfbodyT T) k \<omega> \<longrightarrow> dend_state (dfbodyT T) k \<omega> \<in> IcT T (Suc n)"
proof (cases "get\<^bsub>clock\<^esub> k < T")
  case False
  then show ?thesis by (simp add: dfbodyT_not_ends)
next
  case True
  have kS: "k \<in> space S" using k by (rule IcT_space)
  have uS: "dfupd k \<in> space S" using kS by (rule dfupd_space)
  show ?thesis
  proof (cases "even n")
    case ev: True
    then have t: "get\<^bsub>temp\<^esub> k \<le> 20" using k True by (simp add: IcT_def)
    have ok: "sde_ok_md tc On_b tc_\<sigma> (temp < 25 \<and> clock < T)\<^sub>e (dfupd k)"
      using t True by (intro On_ok_md) simp_all
    obtain P where P: "dfresh_end P (dfOnT T) (dfupd k)"
      using dfresh_end_dSDE_md_all[OF tc_vwb uS put_tc_meas1[OF uS]] unfolding dfOnT_def by fastforce
    show ?thesis
      using dSDE_fresh_md_end_frontier[OF ok, folded dfOnT_def] AE_space
    proof eventually_elim
      case (elim \<omega>)
      show ?case
      proof
        assume e: "dends (dfbodyT T) k \<omega>"
        then have e': "dends (dfOnT T) (dfupd k) \<omega>" using t True by (simp add: dfbodyT_ends)
        have fr: "(get\<^bsub>temp\<^esub> (dend_state (dfOnT T) (dfupd k) \<omega>), get\<^bsub>clock\<^esub> (dend_state (dfOnT T) (dfupd k) \<omega>))
            \<in> frontier {v :: real \<times> real. fst v < 25 \<and> snd v < T}"
          using elim e' by (simp add: tc_get_pair On_slice)
        have "dend_state (dfOnT T) (dfupd k) \<omega> \<in> space S"
          using dfresh_end_state_space[OF P _ e'] elim by simp
        moreover have "get\<^bsub>temp\<^esub> (dend_state (dfOnT T) (dfupd k) \<omega>) = 25 \<or>
            T \<le> get\<^bsub>clock\<^esub> (dend_state (dfOnT T) (dfupd k) \<omega>)"
          using frontier_lt_lt[OF fr] by auto
        ultimately show "dend_state (dfbodyT T) k \<omega> \<in> IcT T (Suc n)"
          using t True ev by (auto simp: dfbodyT_end_state IcT_def)
      qed
    qed
  next
    case od: False
    then have t: "get\<^bsub>temp\<^esub> k = 25" using k True by (simp add: IcT_def)
    have ok: "sde_ok_md tc Off_b tc_\<sigma> (temp > 20 \<and> clock < T)\<^sub>e (dfupd k)"
      using t True by (intro Off_ok_md) simp_all
    obtain P where P: "dfresh_end P (dfOffT T) (dfupd k)"
      using dfresh_end_dSDE_md_all[OF tc_vwb uS put_tc_meas1[OF uS]] unfolding dfOffT_def by fastforce
    show ?thesis
      using dSDE_fresh_md_end_frontier[OF ok, folded dfOffT_def] AE_space
    proof eventually_elim
      case (elim \<omega>)
      show ?case
      proof
        assume e: "dends (dfbodyT T) k \<omega>"
        then have e': "dends (dfOffT T) (dfupd k) \<omega>" using t True by (simp add: dfbodyT_ends)
        have fr: "(get\<^bsub>temp\<^esub> (dend_state (dfOffT T) (dfupd k) \<omega>), get\<^bsub>clock\<^esub> (dend_state (dfOffT T) (dfupd k) \<omega>))
            \<in> frontier {v :: real \<times> real. 20 < fst v \<and> snd v < T}"
          using elim e' by (simp add: tc_get_pair Off_slice)
        have "dend_state (dfOffT T) (dfupd k) \<omega> \<in> space S"
          using dfresh_end_state_space[OF P _ e'] elim by simp
        moreover have "get\<^bsub>temp\<^esub> (dend_state (dfOffT T) (dfupd k) \<omega>) = 20 \<or>
            T \<le> get\<^bsub>clock\<^esub> (dend_state (dfOffT T) (dfupd k) \<omega>)"
          using frontier_gt_lt[OF fr] by auto
        ultimately show "dend_state (dfbodyT T) k \<omega> \<in> IcT T (Suc n)"
          using t True od by (auto simp: dfbodyT_end_state IcT_def)
      qed
    qed
  qed
qed

lemma dia_meas:
  assumes m: "dfresh_meas \<alpha>" and r: "shp_rcont \<alpha> ftemp"
  shows "(\<lambda>z. app_sdl (SdL_fdia \<alpha> ftemp) z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
proof -
  have m': "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (SdL_fdia \<alpha> ftemp)"
    by (rule sdl_space.dfdia_sdl_measurable[OF sdl_space_unit m[unfolded dfresh_meas_def] ftemp_meas r])
  show ?thesis
    using sdl_space.sdl_measurable_comp[OF sdl_space_unit m', of "\<lambda>z. z" "S \<Otimes>\<^sub>M M" "\<lambda>_. ()"] by simp
qed

lemma dia_meas_sec:
  assumes m: "dfresh_meas \<alpha>" and r: "shp_rcont \<alpha> ftemp" and k: "k \<in> space S"
  shows "(\<lambda>\<omega>. app_sdl (SdL_fdia \<alpha> ftemp) (k, \<omega>) ()) \<in> borel_measurable M"
proof -
  have "(\<lambda>\<omega>. (k, \<omega>)) \<in> M \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M" using k by (rule measurable_Pair1')
  from measurable_compose[OF this dia_meas[OF m r]] show ?thesis by (simp add: comp_def)
qed

lemma ftemp_fst_meas: "(\<lambda>z. app_sdl ftemp z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
proof -
  have eq: "app_sdl ftemp z () = ereal (get\<^bsub>temp\<^esub> (fst z))" for z
    by (cases z) (simp add: SdL_fun.rep_eq)
  show ?thesis by (simp add: eq; measurable)
qed

lemma Dover_sets: "Dover T c \<in> sets (S \<Otimes>\<^sub>M M)"
proof -
  note [measurable] = dia_meas[OF dfresh_meas_bodyT dshp_rcont_bodyT] ftemp_fst_meas
  show ?thesis unfolding Dover_def by measurable
qed

lemma overshoot_bound:
  assumes Z: "Z \<in> space S" and c: "25 < c"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow (2 * n) (dfbodyT T)) ftemp) (Z0 Z, \<omega>) ()}
    \<le> of_nat n * ennreal (sOff 25 / sOff c)"
proof -
  let ?q = "\<lambda>i. if even i then (0 :: ennreal) else ennreal (sOff 25 / sOff c)"
  have Z': "Z0 Z \<in> space S" using Z by (rule Z0_space)
  have sec: "emeasure M (Pair k -` Dover T c \<inter> space M) \<le> ?q i" if k: "k \<in> IcT T i" for k i
  proof -
    have kS: "k \<in> space S" using k by (rule IcT_space)
    have eq: "Pair k -` Dover T c \<inter> space M =
        {\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<and> get\<^bsub>temp\<^esub> k \<le> c}"
      using kS by (auto simp: Dover_def space_pair_measure SdL_fun.rep_eq)
    show ?thesis
    proof (cases "get\<^bsub>clock\<^esub> k < T")
      case False
      have E: "{\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<and> get\<^bsub>temp\<^esub> k \<le> c} = {}"
      proof (rule equals0I)
        fix \<omega> assume "\<omega> \<in> {\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<and> get\<^bsub>temp\<^esub> k \<le> c}"
        then have "ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) ()" "get\<^bsub>temp\<^esub> k \<le> c" by simp_all
        then show False using dfbodyT_blocks[OF False, where f=ftemp and \<omega>=\<omega>] by (simp add: SdL_fun.rep_eq)
      qed
      show ?thesis unfolding eq E by simp
    next
      case True
      have uS: "dfupd k \<in> space S" using kS by (rule dfupd_space)
      show ?thesis
      proof (cases "even i")
        case ev: True
        then have t: "get\<^bsub>temp\<^esub> k \<le> 20" using k True by (simp add: IcT_def)
        have "app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<le> ereal c" for \<omega>
        proof -
          have "app_sdl (SdL_fdia (dfOnT T) ftemp) (dfupd k, \<omega>) () \<le> 25"
            by (rule OnT_temp_bound) (use t True in simp_all)
          also have "(25 :: ereal) \<le> ereal c" using c by simp
          finally have "app_sdl (SdL_fdia (dfOnT T) ftemp) (dfupd k, \<omega>) () \<le> ereal c" .
          moreover have "ereal (get\<^bsub>temp\<^esub> k) \<le> ereal c" using t c by simp
          ultimately show ?thesis using t by (simp add: dfbodyT_dia[OF True])
        qed
        then have E: "{\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<and> get\<^bsub>temp\<^esub> k \<le> c} = {}"
          by (intro equals0I) (force dest: leD)
        show ?thesis unfolding eq E using ev by simp
      next
        case od: False
        then have t: "get\<^bsub>temp\<^esub> k = 25" using k True by (simp add: IcT_def)
        let ?B = "{\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfOffT T) ftemp) (dfupd k, \<omega>) ()}"
        have Bs: "?B \<in> sets M"
          by (rule measurable_sets_Collect[where f="\<lambda>\<omega>. app_sdl (SdL_fdia (dfOffT T) ftemp) (dfupd k, \<omega>) ()" and N=borel])
             (rule dia_meas_sec[OF dfresh_meas_OffT _ uS], unfold dfOffT_def, rule dshp_rcont_dSDE_fresh_md[OF temp_c2T], simp)
        have incl: "{\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<and> get\<^bsub>temp\<^esub> k \<le> c} \<subseteq> ?B"
          using t c by (auto simp: dfbodyT_dia[OF True] less_max_iff_disj SdL_fun.rep_eq)
        have "emeasure M {\<omega> \<in> space M. ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) (k, \<omega>) () \<and> get\<^bsub>temp\<^esub> k \<le> c} \<le> emeasure M ?B"
          by (rule emeasure_mono[OF incl Bs])
        also have "emeasure M ?B \<le> ennreal (sOff 25 / sOff c)"
          by (rule Off_stepT[OF uS _ c]) (use t in simp)
        finally show ?thesis unfolding eq using od by simp
      qed
    qed
  qed
  have "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow (2 * n) (dfbodyT T)) ftemp) (Z0 Z, \<omega>) ()} \<le> (\<Sum>i<2 * n. ?q i)"
  proof (rule dfresh_pow_bound_first[where I="IcT T" and D="Dover T c" and q="?q"])
    show "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P (dfbodyT T) k" by (rule dfresh_end_bodyT)
    show "dfresh_meas_pos (dfbodyT T)" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
    show "Z0 Z \<in> space S" by (rule Z')
    show "\<And>n. IcT T n \<in> sets S" by (rule IcT_sets)
    show "Z0 Z \<in> IcT T 0" using Z by (rule Z0_IcT)
    show "\<And>n k. k \<in> IcT T n \<Longrightarrow> AE \<omega> in M. dends (dfbodyT T) k \<omega> \<longrightarrow> dend_state (dfbodyT T) k \<omega> \<in> IcT T (Suc n)"
      by (rule IcT_step)
    show "Dover T c \<in> sets (S \<Otimes>\<^sub>M M)" by (rule Dover_sets)
    show "\<And>z. z \<in> space (S \<Otimes>\<^sub>M M) \<Longrightarrow> ereal c < app_sdl (SdL_fdia (dfbodyT T) ftemp) z () \<Longrightarrow>
        app_sdl ftemp z () \<le> ereal c \<Longrightarrow> z \<in> Dover T c" by (simp add: Dover_def)
    show "\<And>n k. k \<in> IcT T n \<Longrightarrow> emeasure M (Pair k -` Dover T c \<inter> space M) \<le> ?q n" by (rule sec)
    show "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> app_sdl ftemp (Z0 Z, \<omega>) () \<le> ereal c" using c by (simp add: SdL_fun.rep_eq)
  qed
  also have "(\<Sum>i<2 * n. ?q i) = of_nat n * ennreal (sOff 25 / sOff c)"
    by (induction n) (auto simp: distrib_right)
  finally show ?thesis .
qed

subsection \<open> The many-phases term \<close>

text \<open> The events @{term "Dfast T u"} and @{term "Dback T"} are measurable because the finish of the
  body is a measurable function of the start (@{text dmp_fin}). \<close>

lemma Dfast_sets: "Dfast T u \<in> sets (S \<Otimes>\<^sub>M M)"
proof -
  have mb: "dfresh_meas_pos (dfbodyT T)" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  define g where "g z = (case tr_fin (SHP_trace (dfbodyT T) z ()) of None \<Rightarrow> False
      | Some z' \<Rightarrow> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and> get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> (fst z) + u)" for z
  have gm: "g \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    unfolding g_def
  proof (rule measurable_case_option_measure[OF dmp_fin[OF mb]])
    show "(\<lambda>(v, x). 25 \<le> get\<^bsub>temp\<^esub> (fst v) \<and> get\<^bsub>clock\<^esub> (fst v) < get\<^bsub>clock\<^esub> (fst x) + u)
        \<in> (S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M count_space UNIV"
      by (simp add: case_prod_unfold) measurable
  qed simp
  have "Dfast T u = {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>temp\<^esub> (fst z) \<le> 20 \<and> g z}"
    by (auto simp: Dfast_def g_def split: option.splits)
  also have "\<dots> \<in> sets (S \<Otimes>\<^sub>M M)" using gm by measurable
  finally show ?thesis .
qed

lemma Dback_sets: "Dback T \<in> sets (S \<Otimes>\<^sub>M M)"
proof -
  have mb: "dfresh_meas_pos (dfbodyT T)" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  define g where "g z = (case tr_fin (SHP_trace (dfbodyT T) z ()) of None \<Rightarrow> False
      | Some z' \<Rightarrow> get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> (fst z))" for z
  have gm: "g \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    unfolding g_def
  proof (rule measurable_case_option_measure[OF dmp_fin[OF mb]])
    show "(\<lambda>(v, x). get\<^bsub>clock\<^esub> (fst v) < get\<^bsub>clock\<^esub> (fst x))
        \<in> (S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M count_space UNIV"
      by (simp add: case_prod_unfold) measurable
  qed simp
  have "Dback T = {z \<in> space (S \<Otimes>\<^sub>M M). g z}"
    by (auto simp: Dback_def g_def split: option.splits)
  also have "\<dots> \<in> sets (S \<Otimes>\<^sub>M M)" using gm by measurable
  finally show ?thesis .
qed

lemma Dfast_section:
  assumes k: "k \<in> space S" and \<beta>: "0 \<le> \<beta>" and u: "0 \<le> u"
  shows "emeasure M (Pair k -` Dfast T u \<inter> space M) \<le> ennreal (exp (heat_rate \<beta> * u - 5 * \<beta>))"
proof -
  define l where "l = heat_rate \<beta>"
  have l0: "0 \<le> l" using \<beta> inc_pos by (simp add: l_def heat_rate_def add_nonneg_nonneg)
  have eq: "Pair k -` Dfast T u \<inter> space M = {\<omega> \<in> space M. get\<^bsub>temp\<^esub> k \<le> 20 \<and>
      (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
        get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k + u)}"
    unfolding Dfast_def
    apply (rule set_eqI)
    apply (simp only: vimage_eq mem_Collect_eq Int_iff space_pair_measure mem_Times_iff fst_conv snd_conv)
    using k by blast
  show ?thesis
  proof (cases "get\<^bsub>clock\<^esub> k < T \<and> get\<^bsub>temp\<^esub> k \<le> 20")
    case False
    have E: "{\<omega> \<in> space M. get\<^bsub>temp\<^esub> k \<le> 20 \<and>
      (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
        get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k + u)} = {}"
      using False dfbodyT_blocks by fastforce
    show ?thesis unfolding eq E by simp
  next
    case True
    then have kT: "get\<^bsub>clock\<^esub> k < T" and kt: "get\<^bsub>temp\<^esub> k \<le> 20" by simp_all
    have uS: "dfupd k \<in> space S" using k by (rule dfupd_space)
    define lv where "lv = exp (\<beta> * 25 - l * (get\<^bsub>clock\<^esub> k + u))"
    have lv: "0 < lv" by (simp add: lv_def)
    have V: "\<P>(\<omega> in M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ())
        \<le> \<psi> \<beta> (dfupd k) / lv"
      by (rule heat_ville[OF uS \<beta> lv, where T=T])
    have \<psi>m: "\<psi> \<beta> \<in> borel_measurable S" by measurable
    have rc: "shp_rcont (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))"
      unfolding dfOnT_def dfassign_def
      by (rule dshp_rcont_seq[OF dshp_rcont_assign dshp_rcont_dSDE_fresh_md[OF tc_exp_c2]])
    have Vs: "{\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()} \<in> sets M"
      by (rule dfresh_dfdia_sets[OF dfresh_meas_seq[OF dfresh_meas_assign dfresh_meas_OnT] lift_fun_meas[OF \<psi>m] rc uS])
        (rule measurable_ident)
    have incl: "{\<omega> \<in> space M. get\<^bsub>temp\<^esub> k \<le> 20 \<and>
      (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
        get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k + u)} \<subseteq>
        {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()}"
    proof
      fix \<omega> assume "\<omega> \<in> {\<omega> \<in> space M. get\<^bsub>temp\<^esub> k \<le> 20 \<and>
        (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
          get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k + u)}"
      then obtain z' where \<omega>M: "\<omega> \<in> space M" and z': "tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z'"
        and t': "25 \<le> get\<^bsub>temp\<^esub> (fst z')" and c': "get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k + u" by blast
      have en: "dends (dfbodyT T) k \<omega>" and zeq: "z' = (dend_state (dfbodyT T) k \<omega>, dend_outcome (dfbodyT T) k \<omega>)"
        using z' by (simp_all add: dfin_eq split: if_splits)
      have en': "dends (dfOnT T) (dfupd k) \<omega>" using en kt kT by (simp add: dfbodyT_ends)
      have es: "dend_state (dfbodyT T) k \<omega> = dend_state (dfOnT T) (dfupd k) \<omega>" using kt kT by (simp add: dfbodyT_end_state)
      define e where "e = dend_state (dfOnT T) (dfupd k) \<omega>"
      have te: "25 \<le> get\<^bsub>temp\<^esub> e" and ce: "get\<^bsub>clock\<^esub> e < get\<^bsub>clock\<^esub> k + u"
        using t' c' zeq es by (simp_all add: e_def)
      have h1: "\<beta> * 25 \<le> \<beta> * get\<^bsub>temp\<^esub> e" by (rule mult_left_mono[OF te \<beta>])
      have h2: "l * get\<^bsub>clock\<^esub> e \<le> l * (get\<^bsub>clock\<^esub> k + u)" by (rule mult_left_mono[OF ce[THEN less_imp_le] l0])
      have "ereal lv \<le> ereal (\<psi> \<beta> e)"
        unfolding lv_def using h1 h2 by (simp add: l_def[symmetric] exp_le_cancel_iff)
      also have "\<dots> = app_sdl (lift_sdl (SdL_fun (\<psi> \<beta>))) (e, dend_outcome (dfOnT T) (dfupd k) \<omega>) ()"
        by (simp add: SdL_fun.rep_eq)
      also have "\<dots> \<le> app_sdl (SdL_fdia (dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()"
        using sdl_le_app[OF dfend_le, of "dfOnT T" "lift_sdl (SdL_fun (\<psi> \<beta>))" "(dfupd k, \<omega>)" "()"] en'
        by (simp add: dfend_app dfin_eq e_def)
      also have "\<dots> \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()"
        by (simp add: seq_eq sup_sdl_app dfassign_def dfend_assign)
      finally show "\<omega> \<in> {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()}"
        using \<omega>M by simp
    qed
    have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
    have "\<psi> \<beta> (dfupd k) / lv \<le> exp (l * u - 5 * \<beta>)"
    proof -
      have "\<psi> \<beta> (dfupd k) / lv = exp (\<beta> * get\<^bsub>temp\<^esub> k - l * get\<^bsub>clock\<^esub> k - (\<beta> * 25 - l * (get\<^bsub>clock\<^esub> k + u)))"
        by (simp add: lv_def l_def exp_diff[symmetric] algebra_simps)
      also have "\<dots> \<le> exp (l * u - 5 * \<beta>)"
      proof -
        have "\<beta> * get\<^bsub>temp\<^esub> k \<le> \<beta> * 20" by (rule mult_left_mono[OF kt \<beta>])
        then show ?thesis by (simp add: exp_le_cancel_iff algebra_simps)
      qed
      finally show ?thesis .
    qed
    then have mV: "measure M {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()}
        \<le> exp (l * u - 5 * \<beta>)" using V by simp
    have "emeasure M {\<omega> \<in> space M. get\<^bsub>temp\<^esub> k \<le> 20 \<and>
      (\<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> 25 \<le> get\<^bsub>temp\<^esub> (fst z') \<and>
        get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k + u)} \<le>
        emeasure M {\<omega>\<in>space M. ereal lv \<le> app_sdl (SdL_fdia (dfassign id ; dfOnT T) (lift_sdl (SdL_fun (\<psi> \<beta>)))) (dfupd k, \<omega>) ()}"
      by (rule emeasure_mono[OF incl Vs])
    also have "\<dots> \<le> ennreal (exp (l * u - 5 * \<beta>))"
      using mV by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_leI)
    finally show ?thesis unfolding eq by (simp add: l_def)
  qed
qed

lemma Dback_section: "k \<in> space S \<Longrightarrow> emeasure M (Pair k -` Dback T \<inter> space M) \<le> 0"
proof -
  assume k: "k \<in> space S"
  have eq: "Pair k -` Dback T \<inter> space M =
      {\<omega> \<in> space M. \<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k}"
    using k by (auto simp: Dback_def space_pair_measure)
  have "emeasure M {\<omega> \<in> space M. \<exists>z'. tr_fin (SHP_trace (dfbodyT T) (k, \<omega>) ()) = Some z' \<and> get\<^bsub>clock\<^esub> (fst z') < get\<^bsub>clock\<^esub> k} = 0"
    by (rule emeasure_eq_0_AE)
       (use body_clock_mono[OF k, of T] in \<open>eventually_elim, auto simp: dfin_eq split: if_splits\<close>)
  then show ?thesis unfolding eq by simp
qed

lemma good_inv:
  assumes Z: "Z \<in> space S"
  shows "AE \<omega> in M. \<forall>i. dends (SHP_pow i (dfbodyT T)) (Z0 Z) \<omega> \<longrightarrow>
    dend_state (SHP_pow i (dfbodyT T)) (Z0 Z) \<omega> \<in> IcT T i"
  by (rule AE_all_countable[THEN iffD2, OF allI,
        OF dfresh_pow_inv[OF dfresh_end_bodyT dfresh_meas_pos[OF dfresh_meas_bodyT] Z0_space[OF Z] IcT_sets Z0_IcT[OF Z] IcT_step]])

lemma good_mono:
  assumes Z: "Z \<in> space S"
  shows "AE \<omega> in M. \<forall>i. \<omega> \<notin> dend_in (SHP_pow i (dfbodyT T)) (Z0 Z) (Dback T)"
proof -
  have Z': "Z0 Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P (dfbodyT T) k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos (dfbodyT T)" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  have invS: "AE \<omega> in M. dends (dfbodyT T) k \<omega> \<longrightarrow> dend_state (dfbodyT T) k \<omega> \<in> space S" if kS: "k \<in> space S" for k
  proof -
    obtain P where P: "dfresh_end P (dfbodyT T) k" using fb[OF kS] by blast
    show ?thesis using AE_space by eventually_elim (use dfresh_end_state_space[OF P] in blast)
  qed
  have "AE \<omega> in M. \<omega> \<notin> dend_in (SHP_pow i (dfbodyT T)) (Z0 Z) (Dback T)" for i
  proof -
    note hit = dfresh_pow_hit[where I="\<lambda>_. space S" and q="\<lambda>_. 0" and n=i, OF fb mb Z' _ Z' invS Dback_sets
        Dback_section]
    have "dend_in (SHP_pow i (dfbodyT T)) (Z0 Z) (Dback T) \<in> null_sets M" using hit(1) hit(2) by (simp add: null_sets_def)
    then show ?thesis by (rule AE_not_in)
  qed
  then show ?thesis by (simp add: AE_all_countable)
qed

lemma count_incl:
  assumes Z: "Z \<in> space S" and u: "0 < u" and \<omega>: "\<omega> \<in> space M"
    and g1: "\<forall>i. dends (SHP_pow i (dfbodyT T)) (Z0 Z) \<omega> \<longrightarrow> dend_state (SHP_pow i (dfbodyT T)) (Z0 Z) \<omega> \<in> IcT T i"
    and g2: "\<forall>i. \<omega> \<notin> dend_in (SHP_pow i (dfbodyT T)) (Z0 Z) (Dback T)"
    and A: "\<omega> \<in> dend_in (SHP_pow (2 * n) (dfbodyT T)) (Z0 Z) {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T}"
  shows "real n - T / u < (\<Sum>j<n. indicator (dend_in (SHP_pow (2 * j) (dfbodyT T)) (Z0 Z) (Dfast T u)) \<omega>)"
proof -
  let ?\<beta> = "dfbodyT T" and ?Z = "Z0 Z"
  let ?F = "\<lambda>j. dend_in (SHP_pow (2 * j) ?\<beta>) ?Z (Dfast T u)"
  define C where "C i = get\<^bsub>clock\<^esub> (dend_state (SHP_pow i ?\<beta>) ?Z \<omega>)" for i
  have Z': "?Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P ?\<beta> k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos ?\<beta>" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  have enN: "dends (SHP_pow (2 * n) ?\<beta>) ?Z \<omega>" and CT: "C (2 * n) < T"
    using A by (simp_all add: dend_in_def C_def)
  have en: "dends (SHP_pow i ?\<beta>) ?Z \<omega>" if "i \<le> 2 * n" for i by (rule dends_pow_le[OF that enN])
  have sp: "(dend_state (SHP_pow i ?\<beta>) ?Z \<omega>, dend_outcome (SHP_pow i ?\<beta>) ?Z \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
    if "i \<le> 2 * n" for i
  proof -
    obtain P where P: "dfresh_end P (SHP_pow i ?\<beta>) ?Z" using dfresh_end_pow[OF fb mb Z'] by blast
    show ?thesis using dfresh_end_state_space[OF P \<omega> en[OF that]] dfe_sp[OF P \<omega> en[OF that]]
      by (simp add: space_pair_measure)
  qed
  have step: "tr_fin (SHP_trace ?\<beta> (dend_state (SHP_pow i ?\<beta>) ?Z \<omega>, dend_outcome (SHP_pow i ?\<beta>) ?Z \<omega>) ()) =
      Some (dend_state (SHP_pow (Suc i) ?\<beta>) ?Z \<omega>, dend_outcome (SHP_pow (Suc i) ?\<beta>) ?Z \<omega>)" if "i < 2 * n" for i
    using dend_pow_Suc en[of "Suc i"] that by simp
  have mono: "C i \<le> C (Suc i)" if i: "i < 2 * n" for i
  proof (rule ccontr)
    assume "\<not> C i \<le> C (Suc i)"
    then have "(dend_state (SHP_pow i ?\<beta>) ?Z \<omega>, dend_outcome (SHP_pow i ?\<beta>) ?Z \<omega>) \<in> Dback T"
      using sp[of i] step[OF i] i by (auto simp: Dback_def C_def)
    then have "\<omega> \<in> dend_in (SHP_pow i ?\<beta>) ?Z (Dback T)" using \<omega> en[of i] i by (simp add: dend_in_def)
    then show False using g2 by blast
  qed
  have C0: "C 0 = 0" by (simp add: C_def dend_state_def SHP_test.rep_eq)
  have Cle: "C i \<le> C (2 * n)" if "i \<le> 2 * n" for i
    using that
  proof (induction "2 * n - i" arbitrary: i)
    case 0 then show ?case by simp
  next
    case (Suc d)
    have i: "i < 2 * n" using Suc.hyps(2) by simp
    have "C (Suc i) \<le> C (2 * n)" using Suc.hyps(2) i by (intro Suc.hyps) simp_all
    then show ?case using mono[OF i] by simp
  qed
  define Sh where "Sh = {j. j < n \<and> C (Suc (2 * j)) - C (2 * j) < u}"
  have card: "real n - T / u < real (card Sh)"
    unfolding Sh_def by (rule card_short_steps[where C=C and n=n, OF mono _ u]) (use CT C0 in simp_all)
  have inF: "\<omega> \<in> ?F j" if j: "j \<in> Sh" for j
  proof -
    have jn: "j < n" and short: "C (Suc (2 * j)) - C (2 * j) < u" using j by (simp_all add: Sh_def)
    have i1: "2 * j \<le> 2 * n" "Suc (2 * j) \<le> 2 * n" using jn by simp_all
    have I0: "dend_state (SHP_pow (2 * j) ?\<beta>) ?Z \<omega> \<in> IcT T (2 * j)" using g1 en[OF i1(1)] by blast
    have I1: "dend_state (SHP_pow (Suc (2 * j)) ?\<beta>) ?Z \<omega> \<in> IcT T (Suc (2 * j))" using g1 en[OF i1(2)] by blast
    have c0: "C (2 * j) < T" and c1: "C (Suc (2 * j)) < T" using Cle[OF i1(1)] Cle[OF i1(2)] CT by simp_all
    have t0: "get\<^bsub>temp\<^esub> (dend_state (SHP_pow (2 * j) ?\<beta>) ?Z \<omega>) \<le> 20" using I0 c0 by (simp add: IcT_def C_def)
    have t1: "get\<^bsub>temp\<^esub> (dend_state (SHP_pow (Suc (2 * j)) ?\<beta>) ?Z \<omega>) = 25" using I1 c1 by (simp add: IcT_def C_def)
    have "(dend_state (SHP_pow (2 * j) ?\<beta>) ?Z \<omega>, dend_outcome (SHP_pow (2 * j) ?\<beta>) ?Z \<omega>) \<in> Dfast T u"
      unfolding Dfast_def using sp[OF i1(1)] t0 step[of "2 * j"] jn t1 short by (auto simp: C_def)
    then show ?thesis using \<omega> en[OF i1(1)] by (simp add: dend_in_def)
  qed
  have "real (card Sh) = (\<Sum>j\<in>Sh. indicator (?F j) \<omega> :: real)" using inF by simp
  also have "\<dots> \<le> (\<Sum>j<n. indicator (?F j) \<omega>)" by (rule sum_mono2) (auto simp: Sh_def)
  finally show ?thesis using card by simp
qed

lemma many_phases_bound:
  assumes Z: "Z \<in> space S" and \<beta>: "0 \<le> \<beta>" and u: "0 < u" and n: "T < real n * u"
  shows "emeasure M (dend_in (SHP_pow (2 * n) (dfbodyT T)) (Z0 Z) {z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T})
    \<le> ennreal (real n * exp (heat_rate \<beta> * u - 5 * \<beta>) / (real n - T / u))"
proof -
  let ?\<beta> = "dfbodyT T" and ?Z = "Z0 Z" and ?p = "exp (heat_rate \<beta> * u - 5 * \<beta>)"
  let ?G = "{z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T}"
  let ?A = "dend_in (SHP_pow (2 * n) ?\<beta>) ?Z ?G"
  let ?F = "\<lambda>j. dend_in (SHP_pow (2 * j) ?\<beta>) ?Z (Dfast T u)"
  define K where "K = real n - T / u"
  have K: "0 < K" using n u by (simp add: K_def field_simps)
  have Z': "?Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P ?\<beta> k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos ?\<beta>" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  have invS: "AE \<omega> in M. dends ?\<beta> k \<omega> \<longrightarrow> dend_state ?\<beta> k \<omega> \<in> space S" if kS: "k \<in> space S" for k
  proof -
    obtain P where P: "dfresh_end P ?\<beta> k" using fb[OF kS] by blast
    show ?thesis using AE_space by eventually_elim (use dfresh_end_state_space[OF P] in blast)
  qed
  note hitF = dfresh_pow_hit[where I="\<lambda>_. space S" and q="\<lambda>_. ennreal ?p", OF fb mb Z' _ Z' invS Dfast_sets
      Dfast_section[OF _ \<beta> order_less_imp_le[OF u]]]
  have Fs: "\<And>j. ?F j \<in> sets M" using hitF(1) by simp
  have FP: "\<And>j. emeasure M (?F j) \<le> ennreal ?p" using hitF(2) by simp
  define C where "C = {\<omega>\<in>space M. K \<le> (\<Sum>j<n. indicator (?F j) \<omega> :: real)}"
  have Cs: "C \<in> sets M" unfolding C_def using Fs by measurable
  have AE_incl: "AE \<omega> in M. \<omega> \<in> ?A \<longrightarrow> \<omega> \<in> C"
    using good_inv[OF Z, where T=T] good_mono[OF Z, where T=T] AE_space
  proof eventually_elim
    case (elim \<omega>)
    show ?case
    proof
      assume A: "\<omega> \<in> ?A"
      have "real n - T / u < (\<Sum>j<n. indicator (?F j) \<omega>)"
        by (rule count_incl[OF Z u elim(3) elim(1) elim(2) A])
      then show "\<omega> \<in> C" using elim(3) by (simp add: C_def K_def)
    qed
  qed
  have As: "?A \<in> sets M"
  proof -
    obtain P where P: "dfresh_end P (SHP_pow (2 * n) ?\<beta>) ?Z" using dfresh_end_pow[OF fb mb Z'] by blast
    show ?thesis unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P]) measurable
  qed
  have "emeasure M ?A \<le> emeasure M C" by (rule emeasure_mono_AE[OF AE_incl Cs])
  also have "\<dots> \<le> (\<Sum>j<n. emeasure M (?F j)) / ennreal K"
    unfolding C_def by (rule emeasure_count_ge[OF Fs K])
  also have "\<dots> \<le> (\<Sum>j<n. ennreal ?p) / ennreal K"
    by (intro divide_right_mono_ennreal sum_mono FP)
  also have "\<dots> = ennreal (real n * ?p / K)"
    using K by (simp add: ennreal_of_nat_eq_real_of_nat divide_ennreal ennreal_mult[symmetric])
  finally show ?thesis by (simp add: K_def)
qed

theorem dfsystemT_bound:
  assumes Z: "Z \<in> space S" and Zc: "get\<^bsub>temp\<^esub> Z \<le> c" and c: "25 < c"
    and \<beta>: "0 \<le> \<beta>" and u: "0 < u" and n: "T < real n * u"
  shows "emeasure M {\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfsystemT T) ftemp) (Z, \<omega>) ()}
    \<le> of_nat n * ennreal (sOff 25 / sOff c) + ennreal (real n * exp (heat_rate \<beta> * u - 5 * \<beta>) / (real n - T / u))"
proof -
  let ?\<beta> = "dfbodyT T" and ?Z = "Z0 Z"
  let ?E = "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfsystemT T) ftemp) (Z, \<omega>) ()}"
  let ?X = "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()}"
  let ?G = "{z \<in> space (S \<Otimes>\<^sub>M M). get\<^bsub>clock\<^esub> (fst z) < T}"
  let ?A = "dend_in (SHP_pow (2 * n) ?\<beta>) ?Z ?G"
  have Z': "?Z \<in> space S" using Z by (rule Z0_space)
  have fb: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. dfresh_end P ?\<beta> k" by (rule dfresh_end_bodyT)
  have mb: "dfresh_meas_pos ?\<beta>" by (rule dfresh_meas_pos[OF dfresh_meas_bodyT])
  obtain P where P: "dfresh_end P (SHP_pow (2 * n) ?\<beta>) ?Z" using dfresh_end_pow[OF fb mb Z'] by blast
  have Gs: "?G \<in> sets (S \<Otimes>\<^sub>M M)" by measurable
  have As: "?A \<in> sets M" unfolding dend_in_def by (rule dfresh_end_pair_sets[OF P Gs])
  have Xs: "?X \<in> sets M"
  proof -
    have "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (SHP_pow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()} =
        space M - {\<omega>\<in>space M. app_sdl (SdL_fdia (SHP_pow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) () \<le> ereal c}" by auto
    moreover have "(\<lambda>\<omega>. app_sdl (SdL_fdia (SHP_pow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()) \<in> borel_measurable M"
    proof -
      have m: "sdl_space.sdl_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) (SdL_fdia (SHP_pow (2 * n) ?\<beta>) ftemp)"
        by (rule sdl_space.dfdia_sdl_measurable[OF sdl_space_unit
              dfresh_meas_pow[OF dfresh_meas_bodyT, unfolded dfresh_meas_def] ftemp_meas dshp_rcont_pow[OF dshp_rcont_bodyT]])
      show ?thesis using sdl_space.sdl_measurable_comp[OF sdl_space_unit m, of "\<lambda>\<omega>. (?Z, \<omega>)" M "\<lambda>_. ()"] Z' by simp
    qed
    ultimately show ?thesis by simp
  qed
  have incl: "?E \<subseteq> ?X \<union> ?A"
  proof
    fix \<omega> assume \<omega>: "\<omega> \<in> ?E"
    then have \<omega>M: "\<omega> \<in> space M" by simp
    have lt: "ereal c < app_sdl (SdL_fdia (SHP_star ?\<beta>) ftemp) (?Z, \<omega>) ()"
      using \<omega> Zc c by (auto simp: dfsystemT_dia less_max_iff_disj)
    from dfdia_star_horizon[where G="\<lambda>k. get\<^bsub>clock\<^esub> k < T", OF dfbodyT_blocks lt, of "2 * n"]
    show "\<omega> \<in> ?X \<union> ?A"
    proof
      assume "ereal c < app_sdl (SdL_fdia (SHP_pow (2 * n) ?\<beta>) ftemp) (?Z, \<omega>) ()" then show ?thesis using \<omega>M by blast
    next
      assume h: "dends (SHP_pow (2 * n) ?\<beta>) ?Z \<omega> \<and> get\<^bsub>clock\<^esub> (dend_state (SHP_pow (2 * n) ?\<beta>) ?Z \<omega>) < T"
      have "(dend_state (SHP_pow (2 * n) ?\<beta>) ?Z \<omega>, dend_outcome (SHP_pow (2 * n) ?\<beta>) ?Z \<omega>) \<in> space (S \<Otimes>\<^sub>M M)"
        using dfresh_end_state_space[OF P \<omega>M] dfe_sp[OF P \<omega>M] h by (simp add: space_pair_measure)
      then show ?thesis using h \<omega>M by (simp add: dend_in_def)
    qed
  qed
  have "emeasure M ?E \<le> emeasure M (?X \<union> ?A)" by (rule emeasure_mono[OF incl]) (use Xs As in auto)
  also have "\<dots> \<le> emeasure M ?X + emeasure M ?A" by (rule emeasure_subadditive[OF Xs As])
  also have "\<dots> \<le> of_nat n * ennreal (sOff 25 / sOff c) + ennreal (real n * exp (heat_rate \<beta> * u - 5 * \<beta>) / (real n - T / u))"
    by (intro add_mono overshoot_bound[OF Z c] many_phases_bound[OF Z \<beta> u n])
  finally show ?thesis .
qed

corollary dfsystemT_bound_explicit:
  assumes Z: "Z \<in> space S" and Zc: "get\<^bsub>temp\<^esub> Z \<le> c" and c: "25 < c" and \<beta>: "0 < \<beta>"
  shows "\<P>(\<omega> in M. ereal c < app_sdl (SdL_fdia (dfsystemT T) ftemp) (Z, \<omega>) ())
    \<le> real (nat \<lceil>2 * heat_rate \<beta> * T\<rceil> + 1) * (sOff 25 / sOff c) + 2 * exp (1 - 5 * \<beta>)"
proof -
  let ?l = "heat_rate \<beta>" and ?q = "sOff 25 / sOff c"
  let ?n = "nat \<lceil>2 * heat_rate \<beta> * T\<rceil> + 1"
  let ?E = "{\<omega>\<in>space M. ereal c < app_sdl (SdL_fdia (dfsystemT T) ftemp) (Z, \<omega>) ()}"
  have l: "0 < ?l" using \<beta> inc_pos by (simp add: heat_rate_def add_pos_nonneg)
  have q: "0 \<le> ?q" by (simp add: scale_fn_nonneg)
  have n2: "2 * ?l * T < real ?n" by linarith
  have u: "0 < 1 / ?l" using l by simp
  have nT: "T < real ?n * (1 / ?l)"
  proof -
    have "?l * T < real ?n"
    proof (cases "0 \<le> T")
      case True then have "?l * T \<le> 2 * ?l * T" using l by simp
      then show ?thesis using n2 by linarith
    next
      case False then have "?l * T < 0" using l by (simp add: mult_pos_neg)
      then show ?thesis by (metis of_nat_0_le_iff order_less_le_trans)
    qed
    then show ?thesis using l by (simp add: field_simps)
  qed
  have k: "real ?n - T / (1 / ?l) = real ?n - ?l * T" by simp
  have pos: "0 < real ?n - ?l * T" using nT l by (simp add: field_simps)
  have ratio: "real ?n * exp (?l * (1 / ?l) - 5 * \<beta>) / (real ?n - ?l * T) \<le> 2 * exp (1 - 5 * \<beta>)"
  proof -
    have e2: "2 * ?l * T = 2 * (?l * T)" by simp
    have "real ?n \<le> 2 * (real ?n - ?l * T)"
    proof -
      obtain N x where N: "N = real ?n" and x: "x = ?l * T" by blast
      have "2 * x < N" using n2 unfolding e2 N x .
      then have "N \<le> 2 * (N - x)" by simp
      then show ?thesis unfolding N x .
    qed
    then have "real ?n / (real ?n - ?l * T) \<le> 2" using pos by (simp add: divide_le_eq)
    then have "real ?n / (real ?n - ?l * T) * exp (1 - 5 * \<beta>) \<le> 2 * exp (1 - 5 * \<beta>)"
      by (rule mult_right_mono) simp
    then show ?thesis using l by (simp add: field_simps)
  qed
  have "emeasure M ?E \<le> of_nat ?n * ennreal ?q + ennreal (real ?n * exp (?l * (1 / ?l) - 5 * \<beta>) / (real ?n - T / (1 / ?l)))"
    by (rule dfsystemT_bound[OF Z Zc c order_less_imp_le[OF \<beta>] u nT])
  also have "\<dots> \<le> ennreal (real ?n * ?q) + ennreal (2 * exp (1 - 5 * \<beta>))"
  proof (rule add_mono)
    show "of_nat ?n * ennreal ?q \<le> ennreal (real ?n * ?q)"
      using q by (simp only: ennreal_of_nat_eq_real_of_nat ennreal_mult[OF of_nat_0_le_iff q] order_refl)
    show "ennreal (real ?n * exp (?l * (1 / ?l) - 5 * \<beta>) / (real ?n - T / (1 / ?l))) \<le> ennreal (2 * exp (1 - 5 * \<beta>))"
      unfolding k by (rule ennreal_leI[OF ratio])
  qed
  also have "\<dots> = ennreal (real ?n * ?q + 2 * exp (1 - 5 * \<beta>))"
    using q by (intro ennreal_plus[symmetric]) (simp_all add: scale_fn_nonneg)
  finally have bnd: "emeasure M ?E \<le> ennreal (real ?n * ?q + 2 * exp (1 - 5 * \<beta>))" .
  then show ?thesis
  proof -
    have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
    have "0 \<le> real ?n * ?q + 2 * exp (1 - 5 * \<beta>)" using q by (intro add_nonneg_nonneg mult_nonneg_nonneg) simp_all
    then show ?thesis using bnd
      by (simp add: finite_measure.emeasure_eq_measure[OF fm] ennreal_le_iff)
  qed
qed

end

end

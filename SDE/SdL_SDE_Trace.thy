theory SdL_SDE_Trace
  imports "SdL_Superdense.SdL_measurable" SdL_SDE_Scalar
begin

section \<open> SDEs for superdense programs \<close>

text \<open> The SDE of the trace semantics is the embedding @{text SDE} of the time-only SDE
  (@{text SDE_time}, the instance @{text "'i = unit"} of the program of
  @{text SdL_SDE_Sem_MD}), whose diamond is the time diamond for
  non-negative formulas (@{text dfdia_dSDE}). So Ville's inequality, the exit
  analysis and the regularity of the paths are reused unchanged; only the prefix changes.

  Premises that change with respect to @{text diff} and @{text diff_random}: none in
  their text. What changes is their content. The bound @{text "\<langle>\<alpha>\<rangle>\<phi> Z \<le> k p"} on the
  prefix now covers every state of the prefix trace, so also the initial state @{text Z}
  and the intermediate zero-time states (in the old semantics the bound only covered the
  states at the times of the process). The old premise @{text "SHP_det_end \<alpha> Z Z'"} (every
  end state is @{text Z'}) is stated on @{const tr_fin}: every end state of the run is
  @{text Z'}. Likewise @{text diff_random}: the end state is @{text "put x Z' (R \<omega>)"} on
  @{text A} and absent off @{text A}.

  The generic embedding inherits joint measurability from the time-only program.
  For the SDE, measurable data discharge that condition (see
  @{text dshp_measurable_dSDE_meas} and @{text dshp_measurable_dSDE_md_meas}).
  Right-continuity uses continuity of the formula on each state slice. \<close>

subsection \<open> Pathwise lemmas for the prefix \<close>

text \<open> The value at an end state is below the diamond. \<close>

lemma dfdia_fin_le:
  assumes "tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z''"
  shows "app_sdl f Z'' \<omega> \<le> app_sdl (SdL_fdia \<alpha> f) Z \<omega>"
  unfolding dfdia_app by (rule SUP_upper[OF wf_trace_fin[OF wf_dtr assms]])

text \<open> If the diamond of a sequence reaches a level that the prefix does not reach, the
  prefix ends in a state from which the continuation reaches it (@{thm [source] seq_eq}). \<close>

lemma dseq_event:
  assumes a: "app_sdl (SdL_fdia \<alpha> f) Z \<omega> < ereal k"
    and le: "ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) Z \<omega>"
  shows "\<exists>Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<and> ereal k \<le> app_sdl (SdL_fdia \<beta> f) Z'' \<omega>"
proof -
  have "ereal k \<le> sup (app_sdl (SdL_fdia \<alpha> f) Z \<omega>) (app_sdl (dfend \<alpha> (SdL_fdia \<beta> f)) Z \<omega>)"
    using le by (simp add: seq_eq sup_sdl_app)
  then have "ereal k \<le> app_sdl (dfend \<alpha> (SdL_fdia \<beta> f)) Z \<omega>" using a by (auto simp: le_sup_iff dest: leD)
  then show ?thesis by (cases "tr_fin (SHP_trace \<alpha> Z \<omega>)") (auto simp: dfend_app bot_ereal_def)
qed

context sdl_multi_brownian
begin

definition SDE :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
  "SDE x b \<sigma> H = dflow (SDE_time x b \<sigma> H)"

lemma dfdia_dSDE_md: "0 \<le> f \<Longrightarrow> SdL_fdia (SDE x b \<sigma> H) f = \<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f"
  unfolding SDE_def by (rule dfdia_dflow[OF SDE_md_starts])

lemma dSDE_md_mon:
  assumes x: "vwb_lens x" and Hk: "H k"
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "app_sdl (SdL_fdia (SDE x b \<sigma> H) f) k \<omega> \<le> l"
  unfolding dfdia_app SDE_def states_dflow[OF SDE_md_starts]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE_time x b \<sigma> H) k t \<omega> = Some v"
  obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v = put\<^bsub>x\<^esub> k u"
    using SDE_md_process_closure[OF x Hk t(2)] by blast
  then show "app_sdl f v \<omega> \<le> l" using f by simp
qed

end

context sdl_brownian
begin

text \<open> The SDE is the embedding of the one-driver instance of the Euclidean SDE of @{text SdL_SDE_Sem_MD}: one segment, which
  ends at the exit time when the path has a left limit there. \<close>

abbreviation SDE1 :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
  "SDE1 x b \<sigma> H \<equiv> SDE x b (\<lambda>k _. \<sigma> k) H"

lemma dfdia_dSDE: "vwb_lens x \<Longrightarrow> 0 \<le> f \<Longrightarrow> SdL_fdia (SDE1 x b \<sigma> H) f = \<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T f"
  by (rule dfdia_dSDE_md)

text \<open> @{text "mon'"} without the condition on the sign of the bound: undefined times no
  longer contribute 0. The states are those of the SDE path up to the exit
  (@{thm [source] states_dflow}), all in the closure of the slice (as in
  @{thm [source] SDE_md_mon}); a start outside the domain is the only state. \<close>

lemma dSDE_mon:
  assumes "vwb_lens x" "sde_open x H" "H k"
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "app_sdl (SdL_fdia (SDE1 x b \<sigma> H) f) k \<omega> \<le> l"
  by (rule dSDE_md_mon[where x = x and H = H and k = k, OF assms(1,3)]) (rule f)

text \<open> The differential rule @{text ddiff} and its random-end version follow below. \<close>

subsection \<open> Ville's inequality for the embedded SDE \<close>

lemma dSDE_ville_aux:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k" and vw: "vwb_lens x"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> app_sdl (SdL_fdia (SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B
      \<and> c * measure M B \<le> \<phi> Z"
proof -
  have nn': "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)" using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis using SDE1_ville_aux[OF ok c2 c nn gen] unfolding dfdia_dSDE[OF vw nn'] by simp
qed

lemma dSDE_ville:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k" and vw: "vwb_lens x"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "c * \<P>(\<omega> in M. ereal c \<le> app_sdl (SdL_fdia (SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> \<phi> Z"
proof -
  have nn': "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)" using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis using SDE1_ville[OF ok c2 c nn gen] unfolding dfdia_dSDE[OF vw nn'] by simp
qed

lemma dSDE_ville_random_aux:
  assumes x: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H"
    and c2: "sde_c2 x H \<phi>" and c: "0 < c" and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)"
    and A: "A \<in> sets (ito_augment M F 0)" and AH: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R \<omega>))"
    and bnd: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<le> B"
  shows "\<exists>E\<in>sets M. {\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> app_sdl (SdL_fdia (SDE1 x b \<sigma> H) (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<partial>M)"
proof -
  have nn': "0 \<le> (SdL_fun \<phi> :: ('a, 's) sdl)" using nn by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis using SDE1_ville_random_aux[OF x co op c2 c nn gen R A AH bnd] unfolding dfdia_dSDE[OF x nn'] by simp
qed

end

context sdl_filtered
begin

theorem ddiff_gen:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using fnn0 by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  have fnn: "0 \<le> ?f" using nn' by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have dia0: "0 \<le> app_sdl (SdL_fdia \<alpha> ?f) Z w0"
  proof -
    have "0 \<le> SdL_fdia \<alpha> ?f" by (rule pos[OF fnn])
    then show ?thesis by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 bd[of w0] by (rule order_trans)
    then show ?thesis using k0 by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 k0 by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>}"
    have inE: "tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z' \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>" by simp
      have a1: "app_sdl (SdL_fdia \<alpha> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF bd]) (simp add: kp)
      from dseq_event[OF a1 le] obtain Z'' where Z'': "tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z''"
        "ereal k \<le> app_sdl (SdL_fdia (dflow \<beta>) ?f) Z'' \<omega>" by blast
      have "Z'' = Z'" using de Z''(1) by blast
      moreover have "app_sdl (SdL_fdia (dflow \<beta>) ?f) Z' \<omega> = (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>"
        by (simp add: dfdia_dflow[OF st fnn])
      ultimately show ?thesis using Z'' by simp
    qed
    show ?thesis
    proof (cases "?E = {}")
      case True
      have e: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>} = {}" using True by blast
      show ?thesis by (simp only: e) (simp add: p0)
    next
      case False
      then obtain w1 where w1: "w1 \<in> ?E" by blast
      have e1: "tr_fin (SHP_trace \<alpha> Z w1) = Some Z'" using inE[OF w1] by blast
      have fZ': "\<phi> Z' \<le> k * p"
      proof -
        have "ereal (\<phi> Z') \<le> app_sdl (SdL_fdia \<alpha> ?f) Z w1"
          using dfdia_fin_le[OF e1, of ?f] by (simp add: SdL_fun.rep_eq)
        also have "\<dots> \<le> ereal (k * p)" by (rule bd)
        finally show ?thesis by simp
      qed
      obtain B where B: "B \<in> sets M"
        "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>} \<subseteq> B" "k * measure M B \<le> \<phi> Z'"
        using va[unfolded ville_at_def, rule_format, OF k0] by blast
      have "?E \<subseteq> B" using inE B(2) by auto
      then have "measure M ?E \<le> measure M B" by (rule finite_measure.finite_measure_mono[OF fm _ B(1)])
      moreover have "k * measure M B \<le> k * p" using B(3) fZ' by linarith
      ultimately show ?thesis using k0 by (simp add: mult_le_cancel_left_pos)
    qed
  qed
qed


text \<open> The cover form of @{text ddiff_gen}: a measurable event containing the diamond event, of measure at
  most @{text p}. It needs no measurability of the diamond event itself. \<close>

lemma ddiff_gen_cover:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B
    \<and> measure M B \<le> p"
proof -
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  let ?E = "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>}"
  have nn': "0 \<le> \<phi> s" for s
    using fnn0 by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  have fnn: "0 \<le> ?f" using nn' by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> SdL_fdia \<alpha> ?f" by (rule pos[OF fnn])
    then have "0 \<le> app_sdl (SdL_fdia \<alpha> ?f) Z w0" by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def)
    then have "0 \<le> ereal (k * p)" using bd[of w0] by (rule order_trans)
    then show ?thesis using k0 by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    then show ?thesis
      using prob_space.prob_space[OF sdl_prob_space] by (intro bexI[of _ "space M"]) auto
  next
    case False
    then have kp: "k * p < k" using k0 by simp
    have inE: "tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z' \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>" by simp
      have a1: "app_sdl (SdL_fdia \<alpha> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF bd]) (simp add: kp)
      from dseq_event[OF a1 le] obtain Z'' where Z'': "tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z''"
        "ereal k \<le> app_sdl (SdL_fdia (dflow \<beta>) ?f) Z'' \<omega>" by blast
      then show ?thesis using de[OF Z''(1)] by (simp add: dfdia_dflow[OF st fnn])
    qed
    show ?thesis
    proof (cases "?E = {}")
      case True
      then show ?thesis using p0 by (intro bexI[of _ "{}"]) auto
    next
      case False
      then obtain w1 where w1: "w1 \<in> ?E" by blast
      have fZ': "\<phi> Z' \<le> k * p"
      proof -
        have "ereal (\<phi> Z') \<le> app_sdl (SdL_fdia \<alpha> ?f) Z w1"
          using dfdia_fin_le[OF conjunct1[OF inE[OF w1]], of ?f] by (simp add: SdL_fun.rep_eq)
        also have "\<dots> \<le> ereal (k * p)" by (rule bd)
        finally show ?thesis by simp
      qed
      obtain B where B: "B \<in> sets M"
        "{\<omega>\<in>space M. ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z' \<omega>} \<subseteq> B" "k * measure M B \<le> \<phi> Z'"
        using va[unfolded ville_at_def, rule_format, OF k0] by blast
      have "?E \<subseteq> B" using inE B(2) by auto
      moreover have "measure M B \<le> p"
      proof -
        have "k * measure M B \<le> k * p" using B(3) fZ' by linarith
        then show ?thesis using k0 by (simp add: mult_le_cancel_left_pos)
      qed
      ultimately show ?thesis using B(1) by blast
    qed
  qed
qed

end

context sdl_brownian
begin

end

context sdl_filtered
begin

text \<open> Generic version of @{text ddiff_random}, from Ville's property at a random start. \<close>

theorem ddiff_random_gen:
  assumes st: "SHP_starts_time \<beta>" and vr: "ville_random \<beta> x \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  let ?f = "SdL_fun \<phi> :: ('a, 's) sdl"
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have nn': "0 \<le> \<phi> s" for s
    using fnn0 by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  have fnn: "0 \<le> ?f" using nn' by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  obtain w0 where w0: "w0 \<in> space M"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by fastforce
  have dia0: "0 \<le> app_sdl (SdL_fdia \<alpha> ?f) Z w0"
  proof -
    have "0 \<le> SdL_fdia \<alpha> ?f" by (rule pos[OF fnn])
    then show ?thesis by (simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def)
  qed
  have p0: "0 \<le> p"
  proof -
    have "0 \<le> ereal (k * p)" using dia0 bd[of w0] by (rule order_trans)
    then show ?thesis using k0 by (simp add: zero_le_mult_iff)
  qed
  show ?thesis
  proof (cases "1 \<le> p")
    case True
    have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>) \<le> 1"
      by (rule prob_space.prob_le_1[OF sdl_prob_space])
    also have "\<dots> \<le> p" using True .
    finally show ?thesis .
  next
    case False
    then have p1: "p < 1" by simp
    have kp: "k * p < k" using p1 k0 by simp
    let ?E = "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>}"
    have inE: "\<omega> \<in> A \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>" if "\<omega> \<in> ?E" for \<omega>
    proof -
      from that have le: "ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) ?f) Z \<omega>" by simp
      have a1: "app_sdl (SdL_fdia \<alpha> ?f) Z \<omega> < ereal k"
        by (rule le_less_trans[OF bd]) (simp add: kp)
      from dseq_event[OF a1 le] obtain Z'' where Z'': "tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z''"
        "ereal k \<le> app_sdl (SdL_fdia (dflow \<beta>) ?f) Z'' \<omega>" by blast
      have "\<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)" using ends Z''(1) by blast
      moreover have "app_sdl (SdL_fdia (dflow \<beta>) ?f) Z'' \<omega> = (\<langle>\<beta>\<rangle>\<^sub>T ?f) Z'' \<omega>"
        by (simp add: dfdia_dflow[OF st fnn])
      ultimately show ?thesis using Z'' by auto
    qed
    have fA: "\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<le> k * p" if "\<omega> \<in> A" for \<omega>
    proof -
      have "ereal (\<phi> (put\<^bsub>x\<^esub> Z' (R \<omega>))) \<le> app_sdl (SdL_fdia \<alpha> ?f) Z \<omega>"
        using dfdia_fin_le[of \<alpha> Z \<omega> "put\<^bsub>x\<^esub> Z' (R \<omega>)" ?f] ends that by (simp add: SdL_fun.rep_eq)
      also have "\<dots> \<le> ereal (k * p)" by (rule bd)
      finally show ?thesis by simp
    qed
    have kp0: "0 \<le> k * p" using p0 k0 by simp
    have AM: "A \<in> sets M"
      using A Aug.subalgebra_F unfolding subalgebra_def by blast
    obtain E where E: "E \<in> sets M"
      "{\<omega>\<in>space M. \<omega> \<in> A \<and> ereal k \<le> (\<langle>\<beta>\<rangle>\<^sub>T ?f) (put\<^bsub>x\<^esub> Z' (R \<omega>)) \<omega>} \<subseteq> E"
      "k * measure M E \<le> (k * p) * measure M A"
      using vr[unfolded ville_random_def, rule_format, OF k0 kp0 kp R A fA] by blast
    have sub: "?E \<subseteq> E" using inE E(2) by auto
    have mle: "measure M ?E \<le> measure M E" by (rule finite_measure.finite_measure_mono[OF fm sub E(1)])
    have mA: "measure M A \<le> 1" by (rule prob_space.prob_le_1[OF sdl_prob_space])
    have "(k * p) * measure M A \<le> (k * p) * 1" by (rule mult_left_mono[OF mA kp0])
    then have "k * measure M ?E \<le> k * p"
      using E(3) mult_left_mono[OF mle k0[THEN less_imp_le]] by linarith
    then show ?thesis using k0 by (simp add: mult_le_cancel_left_pos)
  qed
qed

end

context sdl_brownian
begin

subsection \<open> The differential rule \<close>

text \<open> The differential rule after a prefix with a deterministic end state. Same text as
  @{thm [source] diff}; the premise on the prefix bounds the diamond, which now includes
  the initial and the zero-time states. \<close>

theorem ddiff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule ddiff_gen[OF SDE_md_starts SDE1_ville_at[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7,9)])
qed

text \<open> The differential rule when the prefix ends, on an initial event @{term A}, at a
  random point @{term "put\<^bsub>x\<^esub> Z' (R \<omega>)"} of one slice, and does not end otherwise. Derived
  from @{thm [source] seq_eq}, as @{thm [source] ddiff}. \<close>

theorem ddiff_random:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule ddiff_random_gen[OF SDE_md_starts SDE1_ville_random[OF assms(1,3,4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7) R A ends])
qed

subsection \<open> Right-continuity and measurability of the embedded SDE \<close>

text \<open> The SDE trajectory is defined on the whole interval before the stop time, so the
  premise of @{thm [source] dshp_rcont_dflow} holds. \<close>

lemma SDE_defined_before_stop:
  assumes "0 \<le> s" "ereal s < SHP_time (SDE1_time x b \<sigma> H) k \<omega>"
  shows "SHP_process (SDE1_time x b \<sigma> H) k s \<omega> \<noteq> None"
  using assms by (rule SDE_md_defined_before_stop)

lemma dshp_rcont_dSDE:
  assumes f: "\<And>k \<omega>. H k \<Longrightarrow> continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)"
  shows "shp_rcont (SDE1 x b \<sigma> H) f"
  unfolding SDE_def by (rule dshp_rcont_dflow[OF SDE_md_rcont[OF f] SDE_md_defined_before_stop])

text \<open> The embedding of a jointly measurable SDE is measurable. With data measurable in the
  state the SDE is jointly measurable in time, initial state and outcome
  (@{thm [source] SDE_md_measurable}). \<close>

lemma dshp_measurable_dSDE:
  assumes "vwb_lens x" "shp_time_measurable (SDE1_time x b \<sigma> H)"
  shows "shp_measurable (SDE1 x b \<sigma> H)"
  unfolding SDE_def by (rule dshp_measurable_dflow[OF SDE_md_starts assms(2)])

lemma dshp_measurable_dSDE_meas:
  assumes "vwb_lens x" "sde_meas S x b \<sigma> H"
  shows "shp_measurable (SDE1 x b \<sigma> H)"
  by (rule dshp_measurable_dSDE[OF assms(1) SDE_md_measurable[OF sde_meas_md_real[THEN iffD2, OF assms(2)]]])

end

end

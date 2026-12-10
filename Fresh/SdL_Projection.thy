theory SdL_Projection
  imports "SdL_Superdense.SdL" SHP_Time_Iteration
begin

section \<open> Projection to the time-only semantics \<close>

text \<open> The projection sends a trace program to the time-only program of @{text SHP_Time}
  that agrees with it at each time in the last micro-step started by then, and at the total
  duration in the end state. It is a homomorphism up to agreement @{text dagree}, and the
  time diamond is a lower bound for the trace diamond (@{text dproj_le}). The hypotheses
  are the ones of the time-only rules: a zero-time run of a body that blocks must block at
  once (@{text dproj_star}). \<close>

text \<open> The last segment that has started by time t. \<close>

definition tr_last_at :: "'s trace \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
"tr_last_at \<tau> t j \<longleftrightarrow> enat j \<le> tr_len \<tau> \<and> tr_start \<tau> j \<le> ereal t \<and>
   (\<forall>i. enat i \<le> tr_len \<tau> \<longrightarrow> tr_start \<tau> i \<le> ereal t \<longrightarrow> i \<le> j)"

text \<open> The projection keeps, at each time, the state at the last micro-step, and at the
  total duration the end state. This is the time-only semantics of @{text SHP_Time}. \<close>

definition proj_trace :: "'s trace \<Rightarrow> (real \<Rightarrow> 's option) \<times> ereal" where
"proj_trace \<tau> = ((\<lambda>t. if ereal t = tr_total \<tau> then tr_fin \<tau>
    else if \<exists>j. tr_last_at \<tau> t j
    then tr_seg \<tau> (THE j. tr_last_at \<tau> t j) (t - real_of_ereal (tr_start \<tau> (THE j. tr_last_at \<tau> t j)))
    else None), tr_total \<tau>)"

definition dproj :: "('a, 's) shp \<Rightarrow> ('a, 's) shp_time" where
"dproj \<alpha> = mk_SHP_time (\<lambda>k \<omega>. proj_trace (SHP_trace \<alpha> k \<omega>))"

text \<open> Agreement up to the stop time (as @{text SHP_agree} of @{text SHP_Time_Iteration}). \<close>

definition dagree :: "('a, 's) shp_time \<Rightarrow> ('a, 's) shp_time \<Rightarrow> bool" where
"dagree \<alpha> \<beta> \<longleftrightarrow> (\<forall>k \<omega>. SHP_time \<alpha> k \<omega> = SHP_time \<beta> k \<omega> \<and>
   (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time \<alpha> k \<omega> \<longrightarrow> SHP_process \<alpha> k t \<omega> = SHP_process \<beta> k t \<omega>))"

text \<open> The projection is a homomorphism up to agreement, and the old diamond is a lower bound
  for non-negative formulas: it sees only the last micro-step at each time, and counts
  undefined times as 0. Sketches: unfold @{const proj_trace}; for sequencing, positions of the
  second run start at the first run's total duration; for the star, a zero-time run of the
  body that blocks must block at once, since otherwise the old loop ends where the new one is
  stuck (for example the body x := 1 followed by a failing test). \<close>

lemma dproj_rep: "dest_SHP_time (dproj \<alpha>) = (\<lambda>k \<omega>. proj_trace (SHP_trace \<alpha> k \<omega>))"
  unfolding dproj_def
proof (rule mk_SHP_time_inverse, simp, rule wb_SHP_I)
  fix k \<omega>
  show "0 \<le> snd (proj_trace (SHP_trace \<alpha> k \<omega>))"
    by (simp add: proj_trace_def tr_total_nonneg[OF wf_dtr])
qed

lemma SHP_process_dproj: "SHP_process (dproj \<alpha>) k t \<omega> = fst (proj_trace (SHP_trace \<alpha> k \<omega>)) t"
  by (simp add: SHP_process.rep_eq dproj_rep)

lemma SHP_time_dproj: "SHP_time (dproj \<alpha>) k \<omega> = tr_total (SHP_trace \<alpha> k \<omega>)"
  by (simp add: SHP_time.rep_eq dproj_rep proj_trace_def)

text \<open> A trace of zero duration projects to its end state. \<close>

lemma proj_zero:
  assumes wf: "wf_trace k \<tau>" and z: "\<forall>j. tr_dur \<tau> j = 0"
  shows "tr_total \<tau> = 0" "fst (proj_trace \<tau>) 0 = tr_fin \<tau>"
proof -
  have s0: "tr_start \<tau> j = 0" for j using z by (simp add: tr_start_def)
  have ne: "{j. enat j \<le> tr_len \<tau>} \<noteq> {}" by (auto intro!: exI[of _ 0] simp: zero_enat_def[symmetric])
  show "tr_total \<tau> = 0" using z s0 ne by (simp add: tr_total_def)
  then show "fst (proj_trace \<tau>) 0 = tr_fin \<tau>" by (simp add: proj_trace_def zero_ereal_def)
qed

lemma dproj_discrete: "dagree (dproj (discrete_SHP P)) (discrete_SHP_time P)"
  unfolding dagree_def
proof (intro allI conjI impI)
  fix k \<omega>
  have z: "\<forall>j. tr_dur (SHP_trace (discrete_SHP P) k \<omega>) j = 0" by (simp add: discrete_SHP.rep_eq)
  note pz = proj_zero[OF wf_dtr z]
  show "SHP_time (dproj (discrete_SHP P)) k \<omega> = SHP_time (discrete_SHP_time P) k \<omega>"
    by (simp add: SHP_time_dproj pz(1))
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (dproj (discrete_SHP P)) k \<omega>"
  then have "t = 0" by (simp add: SHP_time_dproj pz(1) zero_ereal_def)
  then show "SHP_process (dproj (discrete_SHP P)) k t \<omega> = SHP_process (discrete_SHP_time P) k t \<omega>"
    by (simp add: SHP_process_dproj pz(2) fin_ddiscrete)
qed

lemma dproj_test: "dagree (dproj (SHP_test H)) (SHP_test_time H)"
  unfolding dagree_def SHP_test_time_def
proof (intro allI conjI impI)
  fix k \<omega>
  have z: "\<forall>j. tr_dur (SHP_trace (SHP_test H) k \<omega>) j = 0" by (simp add: SHP_test.rep_eq)
  note pz = proj_zero[OF wf_dtr z]
  show "SHP_time (dproj (SHP_test H)) k \<omega> = SHP_time (discrete_SHP_time (\<lambda>x \<omega>. if H x then Some x else None)) k \<omega>"
    by (simp add: SHP_time_dproj pz(1))
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (dproj (SHP_test H)) k \<omega>"
  then have "t = 0" by (simp add: SHP_time_dproj pz(1) zero_ereal_def)
  then show "SHP_process (dproj (SHP_test H)) k t \<omega> = SHP_process (discrete_SHP_time (\<lambda>x \<omega>. if H x then Some x else None)) k t \<omega>"
    by (simp add: SHP_process_dproj pz(2) fin_dtest)
qed

lemma dproj_dflow: "SHP_starts_time \<alpha> \<Longrightarrow> dagree (dproj (dflow \<alpha>)) \<alpha>"
  unfolding dagree_def
proof (intro allI conjI impI)
  assume st: "SHP_starts_time \<alpha>"
  fix k \<omega>
  have p0: "SHP_process \<alpha> k 0 \<omega> = Some k" using st by (simp add: SHP_starts_time_def)
  have tr: "SHP_trace (dflow \<alpha>) k \<omega> = Trace (\<lambda>j s. if j = 0 then SHP_process \<alpha> k s \<omega> else None)
              (\<lambda>j. if j = 0 then SHP_time \<alpha> k \<omega> else 0) 0
              (if SHP_time \<alpha> k \<omega> = \<infinity> then None
               else SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>)"
    using p0 by (simp add: dflow.rep_eq flow_trace_def)
  have tot: "tr_total (SHP_trace (dflow \<alpha>) k \<omega>) = SHP_time \<alpha> k \<omega>"
    by (subst tr_total_fin[OF wf_dtr[of k "dflow \<alpha>" \<omega>], of 0]) (simp_all add: tr zero_enat_def[symmetric])
  show "SHP_time (dproj (dflow \<alpha>)) k \<omega> = SHP_time \<alpha> k \<omega>" by (simp add: SHP_time_dproj tot)
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> SHP_time (dproj (dflow \<alpha>)) k \<omega>"
  have tT: "ereal t \<le> SHP_time \<alpha> k \<omega>" using t(2) by (simp add: SHP_time_dproj tot)
  show "SHP_process (dproj (dflow \<alpha>)) k t \<omega> = SHP_process \<alpha> k t \<omega>"
  proof (cases "ereal t = SHP_time \<alpha> k \<omega>")
    case True
    then have Teq: "SHP_time \<alpha> k \<omega> = ereal t" by simp
    have eqt: "ereal t = tr_total (SHP_trace (dflow \<alpha>) k \<omega>)" using tot Teq by simp
    have fin: "tr_fin (SHP_trace (dflow \<alpha>) k \<omega>) = SHP_process \<alpha> k t \<omega>" by (simp add: tr Teq)
    show ?thesis by (simp add: SHP_process_dproj proj_trace_def eqt[symmetric] fin)
  next
    case False
    have la: "tr_last_at (SHP_trace (dflow \<alpha>) k \<omega>) t j \<longleftrightarrow> j = 0" for j
      using t(1) by (auto simp: tr tr_last_at_def zero_enat_def)
    have the: "(THE j. tr_last_at (SHP_trace (dflow \<alpha>) k \<omega>) t j) = 0" unfolding la by simp
    have ne: "ereal t \<noteq> tr_total (SHP_trace (dflow \<alpha>) k \<omega>)" using False tot by simp
    have ex: "\<exists>j. tr_last_at (SHP_trace (dflow \<alpha>) k \<omega>) t j" using la by blast
    have sg: "tr_seg (SHP_trace (dflow \<alpha>) k \<omega>) 0 s = SHP_process \<alpha> k s \<omega>" for s by (simp add: tr)
    show ?thesis using ne ex by (simp add: SHP_process_dproj proj_trace_def the sg)
  qed
qed

subsection \<open> Projection of sequential composition \<close>

lemma ereal_add_le_iff_real: "0 \<le> x \<Longrightarrow> ereal r + x \<le> ereal t \<longleftrightarrow> x \<le> ereal (t - r)"
  by (cases x) auto

text \<open> Before the end of the first run the composite has the same last segments. \<close>

lemma seq_last_at_lt:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and t: "ereal t < tr_total \<tau>"
  shows "tr_last_at (seq_trace \<tau> R) t = tr_last_at \<tau> t"
proof -
  have wf': "wf_trace k (seq_trace \<tau> R)" by (rule wf_seq_trace[OF wf wR])
  have d': "\<forall>j. 0 \<le> tr_dur (seq_trace \<tau> R) j" using wf' unfolding wf_trace_def by blast
  have T: "tr_start (seq_trace \<tau> R) (Suc n) = tr_total \<tau>"
    using seq_start_le[OF wf fin n, of "Suc n" R] by (simp add: tr_total_fin[OF wf n] tr_start_Suc)
  have big: "i \<le> n" if "tr_start (seq_trace \<tau> R) i \<le> ereal t" for i
  proof (rule ccontr)
    assume "\<not> i \<le> n"
    then have "tr_start (seq_trace \<tau> R) (Suc n) \<le> tr_start (seq_trace \<tau> R) i"
      by (intro tr_start_mono[OF d']) simp
    then have "tr_total \<tau> \<le> ereal t" using T that by (metis order_trans)
    with t show False by (simp add: not_le[symmetric])
  qed
  have lenle: "i \<le> n \<Longrightarrow> enat i \<le> tr_len (seq_trace \<tau> R)" for i
    unfolding seq_trace_fields(3)[OF wf fin n] by (cases "tr_len (R k')") auto
  have ss: "i \<le> n \<Longrightarrow> tr_start (seq_trace \<tau> R) i = tr_start \<tau> i" for i
    by (rule seq_start_le[OF wf fin n]) simp
  show ?thesis
  proof (intro ext iffI)
    fix j assume L: "tr_last_at (seq_trace \<tau> R) t j"
    then have sj: "tr_start (seq_trace \<tau> R) j \<le> ereal t" unfolding tr_last_at_def by blast
    have jn: "j \<le> n" by (rule big[OF sj])
    have mx: "\<And>i. enat i \<le> tr_len (seq_trace \<tau> R) \<Longrightarrow> tr_start (seq_trace \<tau> R) i \<le> ereal t \<Longrightarrow> i \<le> j"
      using L unfolding tr_last_at_def by blast
    have "\<And>i. enat i \<le> tr_len \<tau> \<Longrightarrow> tr_start \<tau> i \<le> ereal t \<Longrightarrow> i \<le> j"
    proof -
      fix i assume a: "enat i \<le> tr_len \<tau>" and b: "tr_start \<tau> i \<le> ereal t"
      have in': "i \<le> n" using a n by simp
      show "i \<le> j" by (rule mx[OF lenle[OF in']]) (use b ss[OF in'] in simp)
    qed
    then show "tr_last_at \<tau> t j"
      using jn sj ss[OF jn] unfolding tr_last_at_def by (simp add: n)
  next
    fix j assume L: "tr_last_at \<tau> t j"
    then have jn: "j \<le> n" and sj: "tr_start \<tau> j \<le> ereal t" unfolding tr_last_at_def by (simp_all add: n)
    have mx: "\<And>i. enat i \<le> tr_len \<tau> \<Longrightarrow> tr_start \<tau> i \<le> ereal t \<Longrightarrow> i \<le> j"
      using L unfolding tr_last_at_def by blast
    have "\<And>i. enat i \<le> tr_len (seq_trace \<tau> R) \<Longrightarrow> tr_start (seq_trace \<tau> R) i \<le> ereal t \<Longrightarrow> i \<le> j"
    proof -
      fix i assume a: "enat i \<le> tr_len (seq_trace \<tau> R)" and b: "tr_start (seq_trace \<tau> R) i \<le> ereal t"
      have in': "i \<le> n" by (rule big[OF b])
      show "i \<le> j" by (rule mx) (use in' n b ss[OF in'] in simp_all)
    qed
    then show "tr_last_at (seq_trace \<tau> R) t j"
      using jn sj ss[OF jn] lenle[OF jn] unfolding tr_last_at_def by simp
  qed
qed

text \<open> From the end of the first run on, the last segments of the composite are those of the
  second run, shifted. \<close>

lemma seq_last_at_ge:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and T: "tr_total \<tau> = ereal r" and rt: "r \<le> t"
  shows "tr_last_at (seq_trace \<tau> R) t j \<longleftrightarrow> (\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i)"
proof -
  have wf': "wf_trace k (seq_trace \<tau> R)" by (rule wf_seq_trace[OF wf wR])
  have dR: "\<forall>j. 0 \<le> tr_dur (R k') j" using wR[of k'] unfolding wf_trace_def by blast
  have pos: "enat (Suc n + i) \<le> tr_len (seq_trace \<tau> R) \<longleftrightarrow> enat i \<le> tr_len (R k')" for i
    unfolding seq_trace_fields(3)[OF wf fin n] by (cases "tr_len (R k')") auto
  have st: "tr_start (seq_trace \<tau> R) (Suc n + i) \<le> ereal t \<longleftrightarrow> tr_start (R k') i \<le> ereal (t - r)" for i
    by (subst seq_start_shift[OF wf fin n]) (simp add: T ereal_add_le_iff_real tr_start_nonneg[OF dR])
  have sn: "enat (Suc n) \<le> tr_len (seq_trace \<tau> R)" using pos[of 0] by (simp add: zero_enat_def[symmetric])
  have sns: "tr_start (seq_trace \<tau> R) (Suc n) \<le> ereal t"
  proof -
    have "tr_start (seq_trace \<tau> R) (Suc n) = tr_total \<tau>"
      using seq_start_le[OF wf fin n, of "Suc n" R] by (simp add: tr_total_fin[OF wf n] tr_start_Suc)
    then show ?thesis using T rt by simp
  qed
  show ?thesis
  proof
    assume L: "tr_last_at (seq_trace \<tau> R) t j"
    have mx: "\<And>i. enat i \<le> tr_len (seq_trace \<tau> R) \<Longrightarrow> tr_start (seq_trace \<tau> R) i \<le> ereal t \<Longrightarrow> i \<le> j"
      using L unfolding tr_last_at_def by blast
    have "Suc n \<le> j" by (rule mx[OF sn sns])
    then obtain i where i: "j = Suc n + i" by (auto dest: le_Suc_ex)
    have "tr_last_at (R k') (t - r) i"
      unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat i \<le> tr_len (R k')" using L i pos unfolding tr_last_at_def by blast
      show "tr_start (R k') i \<le> ereal (t - r)" using L i st unfolding tr_last_at_def by blast
      fix i' assume a: "enat i' \<le> tr_len (R k')" and b: "tr_start (R k') i' \<le> ereal (t - r)"
      have "Suc n + i' \<le> j" by (rule mx) (use a b pos st in simp_all)
      then show "i' \<le> i" using i by simp
    qed
    then show "\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i" using i by blast
  next
    assume "\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i"
    then obtain i where i: "j = Suc n + i" and L: "tr_last_at (R k') (t - r) i" by blast
    have mx: "\<And>i'. enat i' \<le> tr_len (R k') \<Longrightarrow> tr_start (R k') i' \<le> ereal (t - r) \<Longrightarrow> i' \<le> i"
      using L unfolding tr_last_at_def by blast
    show "tr_last_at (seq_trace \<tau> R) t j"
      unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat j \<le> tr_len (seq_trace \<tau> R)" using L i pos unfolding tr_last_at_def by blast
      show "tr_start (seq_trace \<tau> R) j \<le> ereal t" using L i st unfolding tr_last_at_def by blast
      fix i' assume a: "enat i' \<le> tr_len (seq_trace \<tau> R)" and b: "tr_start (seq_trace \<tau> R) i' \<le> ereal t"
      show "i' \<le> j"
      proof (cases "i' \<le> n")
        case True
        then show ?thesis using i by simp
      next
        case False
        then obtain i'' where i'': "i' = Suc n + i''" by (metis Suc_le_eq le_Suc_ex nat_le_linear not_less_eq_eq)
        have "i'' \<le> i" by (rule mx) (use a b pos st i'' in simp_all)
        then show ?thesis using i i'' by simp
      qed
    qed
  qed
qed

lemma proj_none:
  assumes "ereal t \<noteq> tr_total \<tau>" "\<not> Ex (tr_last_at \<tau> t)"
  shows "fst (proj_trace \<tau>) t = None"
  using assms unfolding proj_trace_def fst_conv
  by (simp only: if_not_P[of "ereal t = tr_total \<tau>"] if_not_P[of "Ex (tr_last_at \<tau> t)"] if_False)

lemma proj_seq_lt:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and t: "0 \<le> t" "ereal t < tr_total \<tau>"
  shows "fst (proj_trace (seq_trace \<tau> R)) t = fst (proj_trace \<tau>) t"
proof -
  have la: "tr_last_at (seq_trace \<tau> R) t = tr_last_at \<tau> t" by (rule seq_last_at_lt[OF assms(1-4) t(2)])
  have tot: "tr_total \<tau> \<le> tr_total (seq_trace \<tau> R)"
    by (simp add: seq_total[OF wf fin n wR] add_increasing2 tr_total_nonneg[OF wR])
  have ne1: "ereal t \<noteq> tr_total \<tau>" using t(2) by simp
  have ne2: "ereal t \<noteq> tr_total (seq_trace \<tau> R)" using t(2) tot by (metis leD)
  show ?thesis
  proof (cases "\<exists>j. tr_last_at \<tau> t j")
    case True
    then obtain j where L: "tr_last_at \<tau> t j" by blast
    have jn: "j \<le> n" using L unfolding tr_last_at_def by (simp add: n)
    have ss: "tr_start (seq_trace \<tau> R) j = tr_start \<tau> j" by (rule seq_start_le[OF wf fin n]) (rule le_SucI[OF jn])
    have uniq: "tr_last_at \<tau> t i \<Longrightarrow> i = j" for i
      using L unfolding tr_last_at_def by (meson antisym)
    have the: "The (tr_last_at \<tau> t) = j" by (rule the_equality[of "tr_last_at \<tau> t" j, OF L uniq])
    show ?thesis
      using ne1 ne2 True L jn la ss seq_trace_fields(1)[OF wf fin n]
      by (simp add: proj_trace_def the)
  next
    case False
    then have nex: "\<not> Ex (tr_last_at \<tau> t)" by blast
    have nex': "\<not> Ex (tr_last_at (seq_trace \<tau> R) t)" using nex la by simp
    have "fst (proj_trace \<tau>) t = None" "fst (proj_trace (seq_trace \<tau> R)) t = None"
      using ne1 ne2 nex nex' unfolding proj_trace_def fst_conv
      by (simp_all only: if_not_P[of "ereal t = tr_total \<tau>"] if_not_P[of "Ex (tr_last_at \<tau> t)"]
          if_not_P[of "ereal t = tr_total (seq_trace \<tau> R)"] if_not_P[of "Ex (tr_last_at (seq_trace \<tau> R) t)"] if_False)
    then show ?thesis by simp
  qed
qed

lemma proj_seq_ge:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and T: "tr_total \<tau> = ereal r" and rt: "r \<le> t"
  shows "fst (proj_trace (seq_trace \<tau> R)) t = fst (proj_trace (R k')) (t - r)"
proof -
  have dR: "\<forall>j. 0 \<le> tr_dur (R k') j" using wR[of k'] unfolding wf_trace_def by blast
  have tt: "tr_total (seq_trace \<tau> R) = ereal r + tr_total (R k')"
    by (simp add: seq_total[OF wf fin n wR] T)
  have eqiff: "ereal t = tr_total (seq_trace \<tau> R) \<longleftrightarrow> ereal (t - r) = tr_total (R k')"
  proof (cases "tr_total (R k')")
    case (real a)
    then show ?thesis using tt by auto
  next
    case PInf
    then show ?thesis using tt by simp
  next
    case MInf
    then show ?thesis using tr_total_nonneg[OF wR[of k']] by simp
  qed
  have la: "\<And>j. tr_last_at (seq_trace \<tau> R) t j \<longleftrightarrow> (\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i)"
    by (rule seq_last_at_ge[OF assms])
  show ?thesis
  proof (cases "ereal (t - r) = tr_total (R k')")
    case True
    then show ?thesis using eqiff seq_trace_fields(4)[OF wf fin n] by (simp add: proj_trace_def)
  next
    case False note nf = this
    then have ne: "ereal t \<noteq> tr_total (seq_trace \<tau> R)" using eqiff by simp
    show ?thesis
    proof (cases "\<exists>i. tr_last_at (R k') (t - r) i")
      case True
      then obtain i where L: "tr_last_at (R k') (t - r) i" by blast
      have Lj: "tr_last_at (seq_trace \<tau> R) t (Suc n + i)" using la L by blast
      have uniq: "tr_last_at (R k') (t - r) i' \<Longrightarrow> i' = i" for i'
        using L unfolding tr_last_at_def by (meson antisym)
      have uniq2: "tr_last_at (seq_trace \<tau> R) t j \<Longrightarrow> j = Suc n + i" for j
        using la uniq by blast
      have the1: "The (tr_last_at (seq_trace \<tau> R) t) = Suc n + i"
        by (rule the_equality[of "tr_last_at (seq_trace \<tau> R) t" "Suc n + i", OF Lj uniq2])
      have the2: "The (tr_last_at (R k') (t - r)) = i"
        by (rule the_equality[of "tr_last_at (R k') (t - r)" i, OF L uniq])
      have sti: "tr_start (R k') i \<le> ereal (t - r)" using L unfolding tr_last_at_def by blast
      obtain a where a: "tr_start (R k') i = ereal a" using sti tr_start_nonneg[OF dR, of i]
        by (cases "tr_start (R k') i") auto
      have e1: "fst (proj_trace (seq_trace \<tau> R)) t =
          tr_seg (seq_trace \<tau> R) (Suc n + i) (t - real_of_ereal (tr_start (seq_trace \<tau> R) (Suc n + i)))"
      proof -
        have exj: "Ex (tr_last_at (seq_trace \<tau> R) t)" using Lj by (rule exI)
        have "\<not> (ereal t = tr_total (seq_trace \<tau> R))" using ne by simp
        then show ?thesis unfolding proj_trace_def fst_conv
          by (simp only: if_not_P if_P[OF exj] the1 if_False)
      qed
      have e2: "fst (proj_trace (R k')) (t - r) = tr_seg (R k') i (t - r - real_of_ereal (tr_start (R k') i))"
      proof -
        have exj: "Ex (tr_last_at (R k') (t - r))" using L by (rule exI)
        have "\<not> (ereal (t - r) = tr_total (R k'))" using nf by simp
        then show ?thesis unfolding proj_trace_def fst_conv
          by (simp only: if_not_P if_P[OF exj] the2 if_False)
      qed
      have e3: "tr_start (seq_trace \<tau> R) (Suc n + i) = ereal (r + a)"
        by (subst seq_start_shift[OF wf fin n]) (simp add: T a)
      have e4: "\<And>s. tr_seg (seq_trace \<tau> R) (Suc n + i) s = tr_seg (R k') i s"
        by (simp add: seq_trace_fields(1)[OF wf fin n] del: add_Suc)
      show ?thesis unfolding e1 e2 e3 e4 by (simp add: a algebra_simps)
    next
      case False
      then have "\<not> Ex (tr_last_at (seq_trace \<tau> R) t)" using la by blast
      moreover have "\<not> Ex (tr_last_at (R k') (t - r))" using False by blast
      ultimately show ?thesis using nf ne by (simp add: proj_none)
    qed
  qed
qed

lemma ereal_PInf_add_nonneg: "0 \<le> x \<Longrightarrow> (\<infinity> :: ereal) + x = \<infinity>"
  by (cases x) auto

text \<open> The projection of a composition, in the form of the definition of the composition of
  the time-only semantics. \<close>

lemma proj_seq_trace:
  assumes wf: "wf_trace k \<tau>" and wR: "\<And>k'. wf_trace k' (R k')"
  shows "tr_total (seq_trace \<tau> R) = tr_total \<tau> +
      (case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> 0 | Some k' \<Rightarrow> tr_total (R k'))"
    "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> tr_total (seq_trace \<tau> R) \<Longrightarrow>
      fst (proj_trace (seq_trace \<tau> R)) t =
      (if ereal t < tr_total \<tau> then fst (proj_trace \<tau>) t
       else case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> None
            | Some k' \<Rightarrow> fst (proj_trace (R k')) (t - real_of_ereal (tr_total \<tau>)))"
proof -
  have T0: "0 \<le> tr_total \<tau>" by (rule tr_total_nonneg[OF wf])
  have x0: "0 \<le> (case fst (proj_trace \<tau>) s of None \<Rightarrow> (0 :: ereal) | Some k' \<Rightarrow> tr_total (R k'))" for s
    by (cases "fst (proj_trace \<tau>) s") (auto simp: tr_total_nonneg[OF wR])
  show "tr_total (seq_trace \<tau> R) = tr_total \<tau> +
      (case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> 0 | Some k' \<Rightarrow> tr_total (R k'))"
  proof (cases "tr_fin \<tau>")
    case None
    then have s: "seq_trace \<tau> R = \<tau>" by (simp add: seq_trace_def)
    show ?thesis
    proof (cases "tr_total \<tau>")
      case (real r)
      then show ?thesis using None s by (simp add: proj_trace_def)
    next
      case PInf
      then show ?thesis using s ereal_PInf_add_nonneg[OF x0] by simp
    next
      case MInf
      then show ?thesis using T0 by simp
    qed
  next
    case (Some k')
    from wf have "\<exists>n. tr_len \<tau> = enat n" using Some unfolding wf_trace_def by blast
    then obtain n where n: "tr_len \<tau> = enat n" by blast
    show ?thesis
    proof (cases "tr_total \<tau>")
      case (real r)
      then show ?thesis using seq_total[OF wf Some n wR] Some by (simp add: proj_trace_def)
    next
      case PInf
      then show ?thesis using seq_total[OF wf Some n wR] ereal_PInf_add_nonneg[OF x0] by simp
    next
      case MInf
      then show ?thesis using T0 by simp
    qed
  qed
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> tr_total (seq_trace \<tau> R)"
  show "fst (proj_trace (seq_trace \<tau> R)) t =
      (if ereal t < tr_total \<tau> then fst (proj_trace \<tau>) t
       else case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> None
            | Some k' \<Rightarrow> fst (proj_trace (R k')) (t - real_of_ereal (tr_total \<tau>)))"
  proof (cases "tr_fin \<tau>")
    case None
    then have s: "seq_trace \<tau> R = \<tau>" by (simp add: seq_trace_def)
    show ?thesis
    proof (cases "ereal t < tr_total \<tau>")
      case True
      then show ?thesis using s by simp
    next
      case False
      then have "ereal t = tr_total \<tau>" using t s by simp
      then show ?thesis using False s None by (cases "tr_total \<tau>") (simp_all add: proj_trace_def)
    qed
  next
    case (Some k')
    from wf have "\<exists>n. tr_len \<tau> = enat n" using Some unfolding wf_trace_def by blast
    then obtain n where n: "tr_len \<tau> = enat n" by blast
    show ?thesis
    proof (cases "ereal t < tr_total \<tau>")
      case True
      then show ?thesis using proj_seq_lt[OF wf Some n wR t(1)] by simp
    next
      case False
      show ?thesis
      proof (cases "tr_total \<tau>")
        case (real r)
        have rt: "r \<le> t" using False real by simp
        have "fst (proj_trace \<tau>) r = Some k'" using Some real by (simp add: proj_trace_def)
        then show ?thesis using False real proj_seq_ge[OF wf Some n wR real rt] by simp
      next
        case PInf
        then show ?thesis using False by simp
      next
        case MInf
        then show ?thesis using T0 by simp
      qed
    qed
  qed
qed

lemma dproj_seq: "dagree (dproj (\<alpha> ; \<beta>)) (dproj \<alpha> ;\<^sub>T dproj \<beta>)"
  unfolding dagree_def
proof (intro allI conjI impI)
  fix k \<omega>
  have comp: "SHP_trace (\<alpha> ; \<beta>) k \<omega> = seq_trace (SHP_trace \<alpha> k \<omega>) (\<lambda>k'. SHP_trace \<beta> k' \<omega>)" by (simp add: SHP_seq.rep_eq)
  note P = proj_seq_trace[OF wf_dtr[of k \<alpha> \<omega>] wf_dtr[of _ \<beta> \<omega>]]
  show "SHP_time (dproj (\<alpha> ; \<beta>)) k \<omega> = SHP_time (dproj \<alpha> ;\<^sub>T dproj \<beta>) k \<omega>"
    by (simp add: SHP_time_seq SHP_time_dproj SHP_process_dproj comp P(1) cong: option.case_cong)
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> SHP_time (dproj (\<alpha> ; \<beta>)) k \<omega>"
  then show "SHP_process (dproj (\<alpha> ; \<beta>)) k t \<omega> = SHP_process (dproj \<alpha> ;\<^sub>T dproj \<beta>) k t \<omega>"
    by (simp add: SHP_process_seq SHP_time_dproj SHP_process_dproj comp P(2) cong: option.case_cong)
qed

lemma dproj_cond: "dproj (SHP_cond b \<alpha> \<beta>) = SHP_cond_time b (dproj \<alpha>) (dproj \<beta>)"
  by (rule dest_SHP_time_inject[THEN iffD1]) (auto simp: fun_eq_iff dproj_rep SHP_cond_time.rep_eq SHP_cond.rep_eq)

subsection \<open> Projection of iteration \<close>

lemma proj_prefix:
  assumes ws: "wf_trace k \<sigma>" and wt: "wf_trace k' \<tau>" and pre: "tr_prefix \<sigma> \<tau>"
    and t: "0 \<le> t" "ereal t < tr_total \<sigma>"
  shows "fst (proj_trace \<tau>) t = fst (proj_trace \<sigma>) t"
proof -
  have lenP: "\<And>j. enat j \<le> tr_len \<sigma> \<Longrightarrow> tr_seg \<tau> j = tr_seg \<sigma> j \<and> tr_dur \<tau> j = tr_dur \<sigma> j"
    using pre unfolding tr_prefix_def by blast
  have lenle: "tr_len \<sigma> \<le> tr_len \<tau>" using pre unfolding tr_prefix_def by blast
  have st: "tr_total \<sigma> \<le> tr_total \<tau>" by (rule tr_prefix_total[OF ws wt pre])
  have ne1: "ereal t \<noteq> tr_total \<sigma>" using t(2) by simp
  have ne2: "ereal t \<noteq> tr_total \<tau>" using t(2) st by (metis order.strict_trans1 less_irrefl)
  have La: "tr_last_at \<tau> t j \<longleftrightarrow> tr_last_at \<sigma> t j" for j
  proof
    assume L: "tr_last_at \<tau> t j"
    have jl: "enat j \<le> tr_len \<sigma>"
    proof (rule ccontr)
      assume "\<not> enat j \<le> tr_len \<sigma>"
      from tr_prefix_beyond[OF ws wt pre this] L t(2) show False unfolding tr_last_at_def
        by (meson leD order_less_le_trans order_trans)
    qed
    show "tr_last_at \<sigma> t j" unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat j \<le> tr_len \<sigma>" by (rule jl)
      show "tr_start \<sigma> j \<le> ereal t" using L tr_prefix_start[OF pre jl] unfolding tr_last_at_def by simp
      fix i assume i: "enat i \<le> tr_len \<sigma>" "tr_start \<sigma> i \<le> ereal t"
      have "enat i \<le> tr_len \<tau>" using i(1) lenle by (meson order_trans)
      moreover have "tr_start \<tau> i \<le> ereal t" using i(2) tr_prefix_start[OF pre i(1)] by simp
      ultimately show "i \<le> j" using L unfolding tr_last_at_def by blast
    qed
  next
    assume L: "tr_last_at \<sigma> t j"
    then have jl: "enat j \<le> tr_len \<sigma>" unfolding tr_last_at_def by blast
    show "tr_last_at \<tau> t j" unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat j \<le> tr_len \<tau>" using jl lenle by (meson order_trans)
      show "tr_start \<tau> j \<le> ereal t" using L tr_prefix_start[OF pre jl] unfolding tr_last_at_def by simp
      fix i assume i: "enat i \<le> tr_len \<tau>" "tr_start \<tau> i \<le> ereal t"
      have il: "enat i \<le> tr_len \<sigma>"
      proof (rule ccontr)
        assume "\<not> enat i \<le> tr_len \<sigma>"
        from tr_prefix_beyond[OF ws wt pre this] i(2) t(2) show False
          by (meson leD order_less_le_trans order_trans)
      qed
      show "i \<le> j" using L il i(2) tr_prefix_start[OF pre il] unfolding tr_last_at_def by simp
    qed
  qed
  have eqP: "tr_last_at \<tau> t = tr_last_at \<sigma> t" using La by (rule ext)
  show ?thesis
  proof (cases "\<exists>j. tr_last_at \<sigma> t j")
    case True
    then obtain j where L: "tr_last_at \<sigma> t j" by blast
    have uniq: "\<And>i. tr_last_at \<sigma> t i \<Longrightarrow> i = j" using L unfolding tr_last_at_def by (meson antisym)
    have the: "The (tr_last_at \<sigma> t) = j" by (rule the_equality[of "tr_last_at \<sigma> t" j, OF L uniq])
    have jl: "enat j \<le> tr_len \<sigma>" using L unfolding tr_last_at_def by blast
    show ?thesis using ne1 ne2 True eqP the lenP[OF jl] tr_prefix_start[OF pre jl]
      by (simp add: proj_trace_def)
  next
    case False
    then have F: "tr_last_at \<sigma> t = (\<lambda>_. False)" by (intro ext) blast
    show ?thesis using ne1 ne2 eqP F by (simp add: proj_trace_def)
  qed
qed

lemma dagree_eq: "dagree = SHP_agree"
  by (simp add: fun_eq_iff dagree_def SHP_agree_def)

lemma SHP_agree_sym: "SHP_agree \<alpha> \<beta> \<Longrightarrow> SHP_agree \<beta> \<alpha>"
  by (simp add: SHP_agree_def)

lemma dagree_pow: "dagree (dproj (SHP_pow n \<alpha>)) (SHP_pow_time n (dproj \<alpha>))"
proof (induction n)
  case 0
  show ?case using dproj_test[of "\<lambda>_. True"] by simp
next
  case (Suc n)
  have a1: "SHP_agree (dproj (SHP_pow n \<alpha> ; \<alpha>)) (dproj (SHP_pow n \<alpha>) ;\<^sub>T dproj \<alpha>)"
    using dproj_seq[of "SHP_pow n \<alpha>" \<alpha>] by (simp add: dagree_eq)
  have a2: "SHP_agree (dproj (SHP_pow n \<alpha>) ;\<^sub>T dproj \<alpha>) (SHP_pow_time n (dproj \<alpha>) ;\<^sub>T dproj \<alpha>)"
    by (rule SHP_agree_seq[OF Suc.IH[unfolded dagree_eq] SHP_agree_refl])
  have a3: "SHP_agree (SHP_pow_time n (dproj \<alpha>) ;\<^sub>T dproj \<alpha>) (SHP_pow_time (Suc n) (dproj \<alpha>))"
    by (rule SHP_agree_sym[OF SHP_pow_snoc])
  show ?case unfolding dagree_eq SHP_pow.simps
    by (rule SHP_agree_trans[OF a1 SHP_agree_trans[OF a2 a3]])
qed

text \<open> If a power ends and the next power still ends at the same instant without a state, the
  body blocked there: this is where the hypothesis of the projection lemma enters. \<close>

lemma dlast_of_stuck:
  assumes hyp: "\<And>k \<omega>. tr_fin (SHP_trace \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (SHP_trace \<alpha> k \<omega>) = 0 \<Longrightarrow> SHP_blocks \<alpha> k \<omega>"
    and f: "tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = Some k'" and fn: "tr_fin (SHP_trace (SHP_pow (Suc n) \<alpha>) k \<omega>) = None"
    and fin: "tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<noteq> \<infinity>"
    and tot: "tr_total (SHP_trace (SHP_pow (Suc n) \<alpha>) k \<omega>) \<le> tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
  shows "dlast \<alpha> k \<omega> n"
proof -
  obtain L where L: "tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = enat L"
    using wf_dtr[of k "SHP_pow n \<alpha>" \<omega>] f unfolding wf_trace_def by blast
  have s: "tr_total (SHP_trace (SHP_pow (Suc n) \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) + tr_total (SHP_trace \<alpha> k' \<omega>)"
    unfolding dtr_pow_Suc
    by (rule seq_total[where R="\<lambda>k'. SHP_trace \<alpha> k' \<omega>", OF wf_dtr[of k "SHP_pow n \<alpha>" \<omega>] f L wf_dtr])
  have x0: "0 \<le> tr_total (SHP_trace \<alpha> k' \<omega>)" by (rule tr_total_nonneg[OF wf_dtr])
  have "tr_total (SHP_trace \<alpha> k' \<omega>) = 0"
  proof (cases "tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>)")
    case (real r)
    with s tot x0 show ?thesis
      by (cases "tr_total (SHP_trace \<alpha> k' \<omega>)") (auto simp: zero_ereal_def)
  next
    case PInf
    then show ?thesis using fin by simp
  next
    case MInf
    then show ?thesis using tr_total_nonneg[OF wf_dtr[of k "SHP_pow n \<alpha>" \<omega>]] by simp
  qed
  moreover have "tr_fin (SHP_trace \<alpha> k' \<omega>) = None" using fn f by (simp add: fin_dseq)
  ultimately have "SHP_blocks \<alpha> k' \<omega>" by (rule hyp[rotated])
  then show ?thesis using f unfolding dlast_def by blast
qed

lemma dproj_star:
  "(\<And>k \<omega>. tr_fin (SHP_trace \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (SHP_trace \<alpha> k \<omega>) = 0 \<Longrightarrow> SHP_blocks \<alpha> k \<omega>) \<Longrightarrow>
   (\<And>k \<omega>. \<not> SHP_idles \<alpha> k \<omega>) \<Longrightarrow>
   dagree (dproj (SHP_star \<alpha>)) (SHP_star_time (dproj \<alpha>))"
proof -
  assume hyp: "\<And>k \<omega>. tr_fin (SHP_trace \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (SHP_trace \<alpha> k \<omega>) = 0 \<Longrightarrow> SHP_blocks \<alpha> k \<omega>"
    and nidle: "\<And>k \<omega>. \<not> SHP_idles \<alpha> k \<omega>"
  show ?thesis unfolding dagree_def
  proof (intro allI)
    fix k \<omega>
    define \<tau> where "\<tau> n = SHP_trace (SHP_pow n \<alpha>) k \<omega>" for n
    define T where "T n = tr_total (\<tau> n)" for n
    define P where "P n t = fst (proj_trace (\<tau> n)) t" for n t
    define \<Lambda> where "\<Lambda> = star_trace \<alpha> k \<omega>"
    have wf\<tau>: "\<And>n. wf_trace k (\<tau> n)" by (simp add: \<tau>_def wf_dtr)
    have wf\<Lambda>: "wf_trace k \<Lambda>" by (simp add: \<Lambda>_def wf_star_trace)
    have monoT: "\<And>m n. m \<le> n \<Longrightarrow> T m \<le> T n" unfolding T_def \<tau>_def by (rule total_pow_mono)
    have eqT: "SHP_time (SHP_pow_time n (dproj \<alpha>)) k \<omega> = T n" for n
      using dagree_pow[of n \<alpha>] unfolding dagree_def by (simp add: SHP_time_dproj T_def \<tau>_def)
    have eqP: "0 \<le> t \<Longrightarrow> ereal t \<le> T n \<Longrightarrow> SHP_process (SHP_pow_time n (dproj \<alpha>)) k t \<omega> = P n t" for n t
      using dagree_pow[of n \<alpha>] unfolding dagree_def by (simp add: SHP_time_dproj SHP_process_dproj T_def P_def \<tau>_def)
    have LLeq: "\<And>t n. 0 \<le> t \<Longrightarrow> loop_last_time (dproj \<alpha>) k \<omega> t n \<longleftrightarrow>
        (ereal t \<le> T n \<and> P n t \<noteq> None \<and> ereal t \<le> T (Suc n) \<and> P (Suc n) t = None)"
      unfolding loop_last_time_def eqT by (auto simp: eqP simp del: SHP_pow_time.simps)
    have tfin: "\<And>n t. 0 \<le> t \<Longrightarrow> ereal t = T n \<Longrightarrow> P n t = tr_fin (\<tau> n)"
      by (simp add: P_def T_def proj_trace_def)
    have LLd: "\<And>t n. 0 \<le> t \<Longrightarrow> loop_last_time (dproj \<alpha>) k \<omega> t n \<Longrightarrow> \<not> ereal t < T (Suc n) \<Longrightarrow> dlast \<alpha> k \<omega> n"
    proof -
      fix t n assume t0: "0 \<le> t" and ll: "loop_last_time (dproj \<alpha>) k \<omega> t n" and nl: "\<not> ereal t < T (Suc n)"
      from ll[unfolded LLeq[OF t0]] have a: "ereal t \<le> T n" "P n t \<noteq> None" "ereal t \<le> T (Suc n)" "P (Suc n) t = None"
        by blast+
      have e1: "ereal t = T (Suc n)" using a(3) nl by simp
      have e0: "ereal t = T n" using a(1) monoT[of n "Suc n", simplified] e1 by (metis order_antisym)
      have f0: "tr_fin (\<tau> n) \<noteq> None" using a(2) tfin[OF t0 e0] by simp
      have f1: "tr_fin (\<tau> (Suc n)) = None" using a(4) tfin[OF t0 e1] by simp
      obtain k' where k': "tr_fin (\<tau> n) = Some k'" using f0 by blast
      have fin: "T n \<noteq> \<infinity>" by (simp add: e0[symmetric])
      show "dlast \<alpha> k \<omega> n"
        by (rule dlast_of_stuck[OF hyp, of n k \<omega> k'])
           (use k' f1 e0 e1 fin in \<open>simp_all add: \<tau>_def T_def\<close>)
    qed
    have star_eq: "SHP_process (SHP_star_time (dproj \<alpha>)) k t \<omega> =
        (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
         else if \<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last_time (dproj \<alpha>) k \<omega> t n) t
         else None)" if t0: "0 \<le> t" for t
    proof (cases "\<exists>n. ereal t < T n")
      case True
      define m where "m = (LEAST n. ereal t < T n)"
      have m1: "ereal t < T m" unfolding m_def by (rule LeastI_ex[OF True])
      have m2: "ereal t \<le> T m" by (rule less_imp_le[OF m1])
      show ?thesis using True by (simp add: SHP_process_star eqT m_def[symmetric] eqP[OF t0 m2])
    next
      case False
      show ?thesis
      proof (cases "\<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n")
        case True
        define m where "m = (LEAST n. loop_last_time (dproj \<alpha>) k \<omega> t n)"
        have m1: "loop_last_time (dproj \<alpha>) k \<omega> t m" unfolding m_def by (rule LeastI_ex[OF True])
        have m2: "ereal t \<le> T m" using m1 LLeq[OF t0] by blast
        show ?thesis using True False by (simp add: SHP_process_star eqT m_def[symmetric] eqP[OF t0 m2])
      next
        case F2: False
        have F3: "loop_last_time (dproj \<alpha>) k \<omega> t = (\<lambda>_. False)" using F2 by (intro ext) blast
        show ?thesis using False F3 by (simp add: SHP_process_star eqT)
      qed
    qed
    have main: "tr_total \<Lambda> = (\<Squnion>n. T n) \<and> (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> (\<Squnion>n. T n) \<longrightarrow>
        fst (proj_trace \<Lambda>) t =
        (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
         else if \<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last_time (dproj \<alpha>) k \<omega> t n) t
         else None))"
    proof (cases "\<exists>N. dlast \<alpha> k \<omega> N")
      case True
      define N where "N = (LEAST N. dlast \<alpha> k \<omega> N)"
      have N: "dlast \<alpha> k \<omega> N" unfolding N_def by (rule LeastI_ex[OF True])
      have Nle: "\<And>n. dlast \<alpha> k \<omega> n \<Longrightarrow> N \<le> n"
        unfolding N_def by (rule Least_le[of "\<lambda>n. dlast \<alpha> k \<omega> n"])
      have \<Lambda>N: "\<Lambda> = \<tau> N" using True by (simp add: \<Lambda>_def star_trace_def dstop_no_idle[OF nidle] \<tau>_def N_def)
      have TNeq: "\<And>n. N \<le> n \<Longrightarrow> T n = T N"
        unfolding T_def \<tau>_def by (rule pow_after_last(1)[OF N])
      have TN: "\<And>n. T n \<le> T N"
        by (metis TNeq monoT linorder_le_cases order_refl)
      have SUP: "(\<Squnion>n. T n) = T N" by (rule antisym) (auto intro: SUP_least TN SUP_upper)
      obtain k' where k': "tr_fin (\<tau> N) = Some k'" using N unfolding dlast_def \<tau>_def by blast
      have fnone: "\<And>n. N < n \<Longrightarrow> tr_fin (\<tau> n) = None" using pow_after_last(2)[OF N] by (simp add: \<tau>_def less_imp_le)
      show ?thesis unfolding SUP
      proof (intro conjI allI impI)
        show "tr_total \<Lambda> = T N" by (simp add: \<Lambda>N T_def)
        fix t :: real assume t0: "0 \<le> t" and tle: "ereal t \<le> T N"
        show "fst (proj_trace \<Lambda>) t = (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
            else if \<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last_time (dproj \<alpha>) k \<omega> t n) t else None)"
        proof (cases "\<exists>n. ereal t < T n")
          case True
          define m where "m = (LEAST n. ereal t < T n)"
          have m1: "ereal t < T m" unfolding m_def by (rule LeastI_ex[OF True])
          have mN: "m \<le> N"
          proof -
            have "ereal t < T N" using m1 TN[of m] by simp
            then show ?thesis unfolding m_def by (rule Least_le[of "\<lambda>n. ereal t < T n"])
          qed
          have "fst (proj_trace (\<tau> N)) t = fst (proj_trace (\<tau> m)) t"
            by (rule proj_prefix[OF wf\<tau> wf\<tau> _ t0 m1[unfolded T_def]]) (simp add: \<tau>_def pow_tr_prefix[OF mN])
          then show ?thesis using True by (simp add: \<Lambda>N P_def m_def[symmetric])
        next
          case False
          then have eN: "ereal t = T N" using tle by (metis linorder_not_less order_antisym)
          have a1: "ereal t \<le> T N" using eN by simp
          have TS: "T (Suc N) = T N" by (rule TNeq) simp
          have llN: "loop_last_time (dproj \<alpha>) k \<omega> t N"
            unfolding LLeq[OF t0]
            using a1 TS eN tfin[OF t0 eN] tfin[OF t0 TS[symmetric, folded eN]] k' fnone[of "Suc N"] by simp
          have lleast: "(LEAST n. loop_last_time (dproj \<alpha>) k \<omega> t n) = N"
          proof (rule Least_equality[of "loop_last_time (dproj \<alpha>) k \<omega> t" N, OF llN])
            fix y assume ly: "loop_last_time (dproj \<alpha>) k \<omega> t y"
            have "\<not> ereal t < T (Suc y)" using False by blast
            then show "N \<le> y" by (rule Nle[OF LLd[OF t0 ly]])
          qed
          have ex: "\<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n" using llN by blast
          show ?thesis
            by (subst if_not_P[OF False], subst if_P[OF ex], subst lleast) (simp add: \<Lambda>N P_def)
        qed
      qed
    next
      case False
      have nl: "\<not> (\<exists>n. dlast \<alpha> k \<omega> n)" using False by blast
      have nl': "\<not> (\<exists>n. dstop \<alpha> k \<omega> n)" using nl by (simp add: dstop_no_idle[OF nidle])
      have tot: "tr_total \<Lambda> = (\<Squnion>n. T n)" using star_trace_total[OF nl'] by (simp add: \<Lambda>_def T_def \<tau>_def)
      have pre: "\<And>m. tr_prefix (\<tau> m) \<Lambda>" using star_trace_prefix[OF nl'] by (simp add: \<Lambda>_def \<tau>_def)
      have fL: "tr_fin \<Lambda> = None" using nl by (simp add: \<Lambda>_def star_trace_def dstop_no_idle[OF nidle])
      show ?thesis
      proof (intro conjI allI impI)
        show "tr_total \<Lambda> = (\<Squnion>n. T n)" by (rule tot)
        fix t :: real assume t0: "0 \<le> t" and tle: "ereal t \<le> (\<Squnion>n. T n)"
        show "fst (proj_trace \<Lambda>) t = (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
            else if \<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last_time (dproj \<alpha>) k \<omega> t n) t else None)"
        proof (cases "\<exists>n. ereal t < T n")
          case True
          define m where "m = (LEAST n. ereal t < T n)"
          have m1: "ereal t < T m" unfolding m_def by (rule LeastI_ex[OF True])
          have "fst (proj_trace \<Lambda>) t = fst (proj_trace (\<tau> m)) t"
            by (rule proj_prefix[OF wf\<tau> wf\<Lambda> pre t0 m1[unfolded T_def]])
          then show ?thesis using True by (simp add: P_def m_def[symmetric])
        next
          case F1: False
          then have "ereal t = (\<Squnion>n. T n)" using tle by (simp add: not_less SUP_least le_SUP_iff antisym)
          then have p: "fst (proj_trace \<Lambda>) t = None" using tot fL by (simp add: proj_trace_def)
          have nll: "\<not> (\<exists>n. loop_last_time (dproj \<alpha>) k \<omega> t n)"
            using LLd[OF t0] F1 nl by blast
          show ?thesis by (subst if_not_P[OF F1], subst if_not_P[OF nll]) (rule p)
        qed
      qed
    qed
    have "SHP_time (dproj (SHP_star \<alpha>)) k \<omega> = tr_total \<Lambda>" by (simp add: SHP_time_dproj dstar_rep \<Lambda>_def)
    moreover have "SHP_time (SHP_star_time (dproj \<alpha>)) k \<omega> = (\<Squnion>n. T n)" by (simp add: SHP_time_star eqT)
    ultimately show "SHP_time (dproj (SHP_star \<alpha>)) k \<omega> = SHP_time (SHP_star_time (dproj \<alpha>)) k \<omega> \<and>
      (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time (dproj (SHP_star \<alpha>)) k \<omega> \<longrightarrow>
         SHP_process (dproj (SHP_star \<alpha>)) k t \<omega> = SHP_process (SHP_star_time (dproj \<alpha>)) k t \<omega>)"
      using main star_eq by (auto simp: SHP_process_dproj dstar_rep \<Lambda>_def[symmetric])
  qed
qed

text \<open> A state of the projection is a state of the trace. \<close>

lemma proj_states:
  assumes wf: "wf_trace k \<tau>" and t: "0 \<le> t" "ereal t \<le> tr_total \<tau>"
    and v: "fst (proj_trace \<tau>) t = Some v"
  shows "v \<in> tr_states \<tau>"
proof (cases "ereal t = tr_total \<tau>")
  case True
  then show ?thesis using v wf_trace_fin[OF wf] by (simp add: proj_trace_def)
next
  case False
  have d: "\<forall>j. 0 \<le> tr_dur \<tau> j" using wf unfolding wf_trace_def by blast
  have ex: "\<exists>j. tr_last_at \<tau> t j" using v False by (auto simp: proj_trace_def)
  then obtain j where L: "tr_last_at \<tau> t j" by blast
  have uniq: "tr_last_at \<tau> t i \<Longrightarrow> i = j" for i
    using L unfolding tr_last_at_def by (meson antisym)
  have the: "The (tr_last_at \<tau> t) = j" by (rule the_equality[of "tr_last_at \<tau> t" j, OF L uniq])
  have sg: "tr_seg \<tau> j (t - real_of_ereal (tr_start \<tau> j)) = Some v"
    using v False the ex by (simp add: proj_trace_def)
  have jl: "enat j \<le> tr_len \<tau>" and sj: "tr_start \<tau> j \<le> ereal t" using L unfolding tr_last_at_def by blast+
  obtain a where a: "tr_start \<tau> j = ereal a"
    using sj tr_start_nonneg[OF d, of j] by (cases "tr_start \<tau> j") auto
  have a_le: "a \<le> t" using sj a by simp
  have bound: "ereal t \<le> tr_start \<tau> j + tr_dur \<tau> j"
  proof (cases "enat (Suc j) \<le> tr_len \<tau>")
    case True
    have "\<not> tr_start \<tau> (Suc j) \<le> ereal t"
      using L True unfolding tr_last_at_def by (meson Suc_n_not_le_n)
    then show ?thesis by (simp add: tr_start_Suc)
  next
    case False
    obtain m where m: "tr_len \<tau> = enat m" using jl False by (cases "tr_len \<tau>") auto
    then have "j = m" using jl False by (simp add: Suc_ile_eq)
    then have "tr_total \<tau> = tr_start \<tau> j + tr_dur \<tau> j" using tr_total_fin[OF wf m] by simp
    then show ?thesis using t(2) by simp
  qed
  have "ereal (t - a) \<le> tr_dur \<tau> j"
  proof (cases "tr_dur \<tau> j")
    case (real r)
    then have "t \<le> a + r" using bound a by simp
    then show ?thesis using real by simp
  next
    case PInf
    then show ?thesis by simp
  next
    case MInf
    then show ?thesis using d[rule_format, of j] by simp
  qed
  then have "tr_pos \<tau> j (t - a)" using jl a_le unfolding tr_pos_def by simp
  moreover have "tr_seg \<tau> j (t - a) = Some v" using sg a by simp
  ultimately show ?thesis unfolding tr_states_def by blast
qed

lemma dproj_le: "0 \<le> f \<Longrightarrow> SdL_fdia_time (dproj \<alpha>) f \<le> SdL_fdia \<alpha> f"
proof (rule SdL_leqI)
  fix k \<omega>
  assume f0: "0 \<le> f"
  define A where "A = {(case fst (dest_SHP_time (dproj \<alpha>) k \<omega>) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP_time (dproj \<alpha>) k \<omega>)}"
  have old: "app_sdl (SdL_fdia_time (dproj \<alpha>) f) k \<omega> = \<Squnion>A" unfolding A_def by (rule fdia_app)
  have kin: "k \<in> tr_states (SHP_trace \<alpha> k \<omega>)" by (rule wf_trace_start[OF wf_dtr])
  have fk: "0 \<le> app_sdl f k \<omega>" using sdl_le_app[OF f0] by (simp add: zero_sdl.rep_eq)
  show "app_sdl (SdL_fdia_time (dproj \<alpha>) f) k \<omega> \<le> app_sdl (SdL_fdia \<alpha> f) k \<omega>"
    unfolding old dfdia_app
  proof (rule Sup_least)
    fix x assume "x \<in> A"
    then obtain t where t: "0 \<le> t" "ereal t \<le> tr_total (SHP_trace \<alpha> k \<omega>)"
      and x: "x = (case fst (proj_trace (SHP_trace \<alpha> k \<omega>)) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)"
      by (auto simp: A_def dproj_rep proj_trace_def)
    show "x \<le> (\<Squnion>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega>)"
    proof (cases "fst (proj_trace (SHP_trace \<alpha> k \<omega>)) t")
      case None
      then show ?thesis using x fk by (auto intro: SUP_upper2[OF kin])
    next
      case (Some v)
      then show ?thesis using x proj_states[OF wf_dtr t Some] by (auto intro: SUP_upper)
    qed
  qed
qed

end

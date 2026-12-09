theory SHP_Fresh_Time
  imports "SdL_SDE.SdL_SDE_Scalar" "Ito_Integral.Shift_Strong_Markov"
begin

section \<open> Fresh randomness in the time-only semantics \<close>

text \<open> The skew product of PLAN.md, Decision 9 (SOUNDNESS.md entries 14 and 17).

  A fresh program runs on the extended state of a program state and the remaining
  outcome: a skew product, as for random dynamical systems. Each primitive that uses
  randomness also says what remains of the outcome afterwards. An SDE that runs for
  time t leaves the time-shifted outcome, and a draw leaves the draw-shifted outcome.
  Sequencing then needs no shift of its own: the second program starts from the
  state and the remaining outcome in which the first ended.

  A fresh time-only program has type \<^verbatim>\<open>shp_time\<close> over the state type
  \<^verbatim>\<open>'s \<times> 'a\<close>, with the trivial outer outcome type \<^verbatim>\<open>unit\<close>. The operators of
  @{text SHP_Time} and the pathwise rules of @{text SdL_Time} are polymorphic, so they apply
  unchanged, for every outcome. \<close>

type_synonym ('a, 's) fshp_time = "(unit, 's \<times> 'a) shp_time"
type_synonym ('a, 's) fsdl = "(unit, 's \<times> 'a) sdl"

subsection \<open> The pathwise rules survive by instantiation \<close>

lemma fresh_seq:
  fixes \<alpha> \<beta> :: "('a, 's) fshp_time" and f :: "('a, 's) fsdl"
  shows "\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T (f \<squnion> \<langle>\<beta>\<rangle>\<^sub>T f)"
  by (rule seq_time)

lemma fresh_seq_starts:
  fixes \<alpha> \<beta> :: "('a, 's) fshp_time" and f :: "('a, 's) fsdl"
  shows "SHP_starts_time \<beta> \<Longrightarrow> \<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T (\<langle>\<beta>\<rangle>\<^sub>T f)"
  by (rule seq_starts)

lemma fresh_ind:
  fixes \<alpha> :: "('a, 's) fshp_time" and g :: "('a, 's) fsdl"
  shows "0 \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle>\<^sub>T g \<le> g \<Longrightarrow> \<langle>SHP_star_time \<alpha>\<rangle>\<^sub>T g \<le> g"
  by (rule ind_time)

lemma fresh_mon:
  fixes \<alpha> :: "('a, 's) fshp_time" and f g :: "('a, 's) fsdl"
  shows "f \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T g"
  by (rule mon_time)

lemma fresh_scale:
  fixes \<alpha> :: "('a, 's) fshp_time" and f :: "('a, 's) fsdl"
  shows "0 \<le> s \<Longrightarrow> \<langle>\<alpha>\<rangle>\<^sub>T (s *\<^sub>R f) = s *\<^sub>R \<langle>\<alpha>\<rangle>\<^sub>T f"
  by (rule scale_time)

subsection \<open> Embedding the current semantics \<close>

text \<open> A formula of the current semantics reads the outcome; as a fresh formula it reads
  the remaining outcome. \<close>

definition lift_sdl :: "('a, 's) sdl \<Rightarrow> ('a, 's) fsdl" where
"lift_sdl f = mk_sdl (\<lambda>(k, \<omega>) _. app_sdl f k \<omega>)"

lemma app_lift_sdl [simp]: "app_sdl (lift_sdl f) (k, \<omega>) u = app_sdl f k \<omega>"
  by (simp add: lift_sdl_def mk_sdl_inverse)

text \<open> @{term "clocked \<theta> \<alpha>"} runs a program of the current semantics under the outcome it
  starts with, and at time t leaves the outcome shifted by @{term "\<theta> t"}. With the
  constant shift @{term "\<lambda>_ \<omega>. \<omega>"} it is the current semantics (@{term freeze}). \<close>

lift_definition clocked :: "(real \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('a, 's) shp_time \<Rightarrow> ('a, 's) fshp_time" is
"\<lambda>\<theta> \<alpha> k\<omega> _. (\<lambda>t. map_option (\<lambda>k'. (k', \<theta> t (snd k\<omega>))) (fst (\<alpha> (fst k\<omega>) (snd k\<omega>)) t),
              snd (\<alpha> (fst k\<omega>) (snd k\<omega>)))"
  by (auto simp: wb_SHP_def)

definition freeze :: "('a, 's) shp_time \<Rightarrow> ('a, 's) fshp_time" where
"freeze = clocked (\<lambda>_ \<omega>. \<omega>)"

lemma SHP_process_clocked:
  "SHP_process (clocked \<theta> \<alpha>) (k, \<omega>) t u = map_option (\<lambda>k'. (k', \<theta> t \<omega>)) (SHP_process \<alpha> k t \<omega>)"
  by (simp add: SHP_process.rep_eq clocked.rep_eq)

lemma SHP_time_clocked [simp]: "SHP_time (clocked \<theta> \<alpha>) (k, \<omega>) u = SHP_time \<alpha> k \<omega>"
  by (simp add: SHP_time.rep_eq clocked.rep_eq)

text \<open> Formulas that do not read the outcome cannot tell the clock apart. \<close>

definition outcome_indep :: "('a, 's) sdl \<Rightarrow> bool" where
"outcome_indep f \<longleftrightarrow> (\<forall>k \<omega> \<omega>'. app_sdl f k \<omega> = app_sdl f k \<omega>')"

lemma outcome_indep_SdL_fun: "outcome_indep (SdL_fun h)"
  by (simp add: outcome_indep_def SdL_fun.rep_eq)

lemma fdia_clocked_app:
  assumes "outcome_indep f \<or> (\<forall>t \<omega>. \<theta> t \<omega> = \<omega>)"
  shows "app_sdl (\<langle>clocked \<theta> \<alpha>\<rangle>\<^sub>T (lift_sdl f)) (k, \<omega>) u = app_sdl (\<langle>\<alpha>\<rangle>\<^sub>T f) k \<omega>"
proof -
  have "(case map_option (\<lambda>k'. (k', \<theta> t \<omega>)) (fst (dest_SHP_time \<alpha> k \<omega>) t) of
           Some v \<Rightarrow> app_sdl (lift_sdl f) v () | None \<Rightarrow> 0) =
        (case fst (dest_SHP_time \<alpha> k \<omega>) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)" for t
    using assms by (auto simp: outcome_indep_def split: option.split)
  then show ?thesis by (cases u) (simp add: fdia_app clocked.rep_eq)
qed

lemma fdia_freeze:
  "\<langle>freeze \<alpha>\<rangle>\<^sub>T (lift_sdl f) = lift_sdl (\<langle>\<alpha>\<rangle>\<^sub>T f)"
  by (rule app_sdl_inject[THEN iffD1])
     (auto simp: fun_eq_iff freeze_def fdia_clocked_app)

lemma fdia_clocked:
  "outcome_indep f \<Longrightarrow> \<langle>clocked \<theta> \<alpha>\<rangle>\<^sub>T (lift_sdl f) = lift_sdl (\<langle>\<alpha>\<rangle>\<^sub>T f)"
  by (rule app_sdl_inject[THEN iffD1])
     (auto simp: fun_eq_iff fdia_clocked_app)

text \<open> @{term freeze} is a homomorphism for the outcome-blind operators, so the current
  semantics is the frozen fragment of the fresh one. \<close>

lemma freeze_seq: "freeze (\<alpha> ;\<^sub>T \<beta>) = freeze \<alpha> ;\<^sub>T freeze \<beta>"
  by (rule dest_SHP_time_inject[THEN iffD1])
     (auto simp: freeze_def clocked.rep_eq SHP_seq_time.rep_eq case_prod_beta fun_eq_iff
           split: option.split)

lemma freeze_cond: "freeze (SHP_cond_time b \<alpha> \<beta>) = SHP_cond_time (b \<circ> fst) (freeze \<alpha>) (freeze \<beta>)"
  by (rule dest_SHP_time_inject[THEN iffD1])
     (auto simp: freeze_def clocked.rep_eq SHP_cond_time.rep_eq fun_eq_iff)

lemma freeze_discrete:
  "freeze (discrete_SHP_time P) = discrete_SHP_time (\<lambda>k\<omega> _. map_option (\<lambda>k'. (k', snd k\<omega>)) (P (fst k\<omega>) (snd k\<omega>)))"
  by (rule dest_SHP_time_inject[THEN iffD1])
     (auto simp: freeze_def clocked.rep_eq discrete_SHP_time.rep_eq fun_eq_iff)

lemma freeze_pow: "freeze (SHP_pow_time n \<alpha>) = SHP_pow_time n (freeze \<alpha>)"
proof (induction n)
  case 0
  show ?case by (simp add: SHP_test_time_def freeze_discrete)
next
  case (Suc n)
  then show ?case by (simp add: freeze_seq)
qed

lemma freeze_star_app:
  "dest_SHP_time (freeze (SHP_star_time \<alpha>)) (k, \<omega>) u = dest_SHP_time (SHP_star_time (freeze \<alpha>)) (k, \<omega>) u"
proof -
  have T: "SHP_time (SHP_pow_time n (freeze \<alpha>)) (k, \<omega>) () = SHP_time (SHP_pow_time n \<alpha>) k \<omega>" for n
    by (simp only: freeze_pow[symmetric]) (simp add: freeze_def)
  have P: "SHP_process (SHP_pow_time n (freeze \<alpha>)) (k, \<omega>) t () =
           map_option (\<lambda>k'. (k', \<omega>)) (SHP_process (SHP_pow_time n \<alpha>) k t \<omega>)" for n t
    by (simp only: freeze_pow[symmetric]) (simp add: freeze_def SHP_process_clocked)
  have LL: "loop_last_time (clocked (\<lambda>_ \<omega>. \<omega>) \<alpha>) (k, \<omega>) () t = loop_last_time \<alpha> k \<omega> t" for t
    unfolding fun_eq_iff loop_last_time_def T[unfolded freeze_def] P[unfolded freeze_def] by simp
  show ?thesis
    by (cases u) (auto simp: SHP_star_rep T[unfolded freeze_def] P[unfolded freeze_def] freeze_def LL
                     clocked.rep_eq SHP_process_star SHP_time_star fun_eq_iff)
qed

lemma freeze_star: "freeze (SHP_star_time \<alpha>) = SHP_star_time (freeze \<alpha>)"
  apply (rule dest_SHP_time_inject[THEN iffD1])
  apply (intro ext)
  apply (rename_tac k\<omega> u)
  apply (case_tac k\<omega>)
  apply (simp only: freeze_star_app)
  done

subsection \<open> Outcome shifts \<close>

text \<open> The pathwise structure: a time shift @{term \<theta>}, a semigroup over the non-negative
  reals, and a draw shift @{term \<delta>} commuting with it; @{term U} is the current draw.
  The model is the product of Wiener space and a stream of uniforms, with
  @{text "\<theta> t (w, u) = (w (t + _) - w t, u)"}, @{text "\<delta> (w, u) = (w, u \<circ> Suc)"} and
  @{text "U (w, u) = u 0"}. \<close>

locale fresh_outcome =
  fixes \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a" and U :: "'a \<Rightarrow> real"
  assumes \<theta>_0: "\<theta> 0 \<omega> = \<omega>"
    and \<theta>_add: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<theta> t (\<theta> s \<omega>) = \<theta> (s + t) \<omega>"
    and \<theta>_\<delta>: "\<theta> t (\<delta> \<omega>) = \<delta> (\<theta> t \<omega>)"
begin

text \<open> The outcome after running for time @{term t} and consuming @{term n} draws. \<close>

definition consume :: "real \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a" where
"consume t n \<omega> = \<theta> t ((\<delta> ^^ n) \<omega>)"

lemma \<theta>_\<delta>_pow: "\<theta> t ((\<delta> ^^ n) \<omega>) = (\<delta> ^^ n) (\<theta> t \<omega>)"
  by (induction n) (simp_all add: \<theta>_\<delta>)

lemma consume_consume:
  assumes "0 \<le> s" "0 \<le> t"
  shows "consume t m (consume s n \<omega>) = consume (s + t) (m + n) \<omega>"
  using assms by (simp add: consume_def \<theta>_\<delta>_pow \<theta>_add funpow_add)

subsubsection \<open> Primitives \<close>

text \<open> A draw consumes one uniform. Probabilistic choice reads the current draw and
  consumes it; so does random assignment, which pushes the uniform through
  @{term X} (every law on a standard Borel space is of this form). \<close>

definition draw :: "('a, 's) fshp_time" where
"draw = discrete_SHP_time (\<lambda>k\<omega> _. Some (fst k\<omega>, \<delta> (snd k\<omega>)))"

definition foplus :: "real \<Rightarrow> ('a, 's) fshp_time \<Rightarrow> ('a, 's) fshp_time \<Rightarrow> ('a, 's) fshp_time" where
"foplus p \<alpha> \<beta> = SHP_cond_time (\<lambda>k\<omega>. U (snd k\<omega>) \<le> p) (draw ;\<^sub>T \<alpha>) (draw ;\<^sub>T \<beta>)"

definition frand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> (real \<Rightarrow> 'b) \<Rightarrow> ('a, 's) fshp_time" where
"frand_assign l X = discrete_SHP_time (\<lambda>k\<omega> _. Some (put\<^bsub>l\<^esub> (fst k\<omega>) (X (U (snd k\<omega>))), \<delta> (snd k\<omega>)))"

lemma fdia_seq_discrete_fresh:
  "SdL_fdia_time (SHP_seq_time (discrete_SHP_time P) \<beta>) f k \<omega>
    = (case P k \<omega> of None \<Rightarrow> 0 | Some k' \<Rightarrow> SdL_fdia_time \<beta> f k' \<omega>)"
  apply (cases "P k \<omega>")
   apply (auto simp: SdL_fdia_time.rep_eq SHP_seq_time.rep_eq discrete_SHP_time.rep_eq case_prod_beta)
   apply (rule Sup_eqI)
    apply auto
  apply (rule arg_cong[where f=Sup])
  apply (auto simp: not_less)
  done

text \<open> Each choice uses its own draw; the branches continue with the rest. \<close>

lemma fdia_foplus:
  "app_sdl (\<langle>foplus p \<alpha> \<beta>\<rangle>\<^sub>T f) (k, \<omega>) u =
   (if U \<omega> \<le> p then app_sdl (\<langle>\<alpha>\<rangle>\<^sub>T f) (k, \<delta> \<omega>) u else app_sdl (\<langle>\<beta>\<rangle>\<^sub>T f) (k, \<delta> \<omega>) u)"
  by (simp add: foplus_def draw_def SdL_fdia_time.rep_eq SHP_cond_time.rep_eq
                fdia_seq_discrete_fresh[unfolded SdL_fdia_time.rep_eq])

lemma fdia_frand_assign:
  "app_sdl (\<langle>frand_assign l X\<rangle>\<^sub>T f) (k, \<omega>) u = app_sdl f (put\<^bsub>l\<^esub> k (X (U \<omega>)), \<delta> \<omega>) u"
  by (simp add: frand_assign_def fdia_discrete_app)

subsubsection \<open> Programs that consume their randomness \<close>

text \<open> A program consumes its randomness if, whenever it is in some state at time
  @{term t} within its run, the remaining outcome is the initial one after running for
  time @{term t} and consuming some number of draws. This is the pathwise half of
  freshness. It fails for the frozen SDE (the current semantics), which keeps the initial
  outcome while time passes. \<close>

definition consumes :: "('a, 's) fshp_time \<Rightarrow> bool" where
"consumes \<alpha> \<longleftrightarrow> (\<forall>k \<omega> t k' \<omega>' u. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time \<alpha> (k, \<omega>) u \<longrightarrow>
    SHP_process \<alpha> (k, \<omega>) t u = Some (k', \<omega>') \<longrightarrow> (\<exists>n. \<omega>' = consume t n \<omega>))"

lemma consumesD:
  "consumes \<alpha> \<Longrightarrow> 0 \<le> t \<Longrightarrow> ereal t \<le> SHP_time \<alpha> (k, \<omega>) u \<Longrightarrow>
   SHP_process \<alpha> (k, \<omega>) t u = Some (k', \<omega>') \<Longrightarrow> \<exists>n. \<omega>' = consume t n \<omega>"
  unfolding consumes_def by blast

lemma consumes_clocked: "consumes (clocked \<theta> \<alpha>)"
  by (auto simp: consumes_def SHP_process_clocked consume_def intro: exI[of _ 0])

lemma consumes_discrete:
  assumes "\<And>k \<omega> k' \<omega>'. P (k, \<omega>) () = Some (k', \<omega>') \<Longrightarrow> \<exists>n. \<omega>' = (\<delta> ^^ n) \<omega>"
  shows "consumes (discrete_SHP_time P)"
  using assms by (fastforce simp: consumes_def consume_def \<theta>_0 SHP_process.rep_eq discrete_SHP_time.rep_eq)

lemma consumes_draw: "consumes draw"
  unfolding draw_def by (rule consumes_discrete) (auto intro: exI[of _ 1])

lemma consumes_frand_assign: "consumes (frand_assign l X)"
  unfolding frand_assign_def by (rule consumes_discrete) (auto intro: exI[of _ 1])

lemma consumes_test: "consumes (SHP_test_time H)"
  unfolding SHP_test_time_def by (rule consumes_discrete) (auto split: if_splits intro: exI[of _ 0])

lemma consumes_cond: "consumes \<alpha> \<Longrightarrow> consumes \<beta> \<Longrightarrow> consumes (SHP_cond_time b \<alpha> \<beta>)"
  by (auto simp: consumes_def SHP_process.rep_eq SHP_time.rep_eq SHP_cond_time.rep_eq split: if_splits)

lemma consumes_seq:
  assumes A: "consumes \<alpha>" and B: "consumes \<beta>"
  shows "consumes (\<alpha> ;\<^sub>T \<beta>)"
  unfolding consumes_def
proof (intro allI impI)
  fix k \<omega> t k' \<omega>' u
  assume t: "0 \<le> t" and tle: "ereal t \<le> SHP_time (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) u"
    and st: "SHP_process (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) t u = Some (k', \<omega>')"
  define s where "s = SHP_time \<alpha> (k, \<omega>) u"
  show "\<exists>n. \<omega>' = consume t n \<omega>"
  proof (cases "ereal t < s")
    case True
    then have "SHP_process \<alpha> (k, \<omega>) t u = Some (k', \<omega>')"
      using st by (simp add: SHP_process.rep_eq SHP_seq_time.rep_eq case_prod_beta s_def SHP_time.rep_eq)
    with True t show ?thesis by (intro consumesD[OF A]) (auto simp: s_def)
  next
    case False
    then have sfin: "s \<noteq> \<infinity>" by auto
    have s0: "0 \<le> s" by (simp add: s_def)
    obtain r where r: "s = ereal r" using sfin s0 by (cases s) auto
    have r0: "0 \<le> r" using s0 r by simp
    have rt: "r \<le> t" using False r by simp
    obtain k1 \<omega>1 where e: "SHP_process \<alpha> (k, \<omega>) r u = Some (k1, \<omega>1)"
      using st False r
      by (cases "SHP_process \<alpha> (k, \<omega>) r u")
         (auto simp: SHP_process.rep_eq SHP_seq_time.rep_eq case_prod_beta s_def SHP_time.rep_eq)
    obtain n where n: "\<omega>1 = consume r n \<omega>"
      using consumesD[OF A r0 _ e] r by (auto simp: s_def)
    have st2: "SHP_process \<beta> (k1, \<omega>1) (t - r) u = Some (k', \<omega>')"
      using st False r e
      by (auto simp: SHP_process.rep_eq SHP_seq_time.rep_eq case_prod_beta s_def SHP_time.rep_eq)
    have tot: "SHP_time (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) u = s + SHP_time \<beta> (k1, \<omega>1) u"
      using e r by (simp add: SHP_time.rep_eq SHP_process.rep_eq SHP_seq_time.rep_eq case_prod_beta s_def)
    have "ereal (t - r) \<le> SHP_time \<beta> (k1, \<omega>1) u"
    proof -
      have "ereal t \<le> ereal r + SHP_time \<beta> (k1, \<omega>1) u" using tle tot r by simp
      then show ?thesis
        by (cases "SHP_time \<beta> (k1, \<omega>1) u") auto
    qed
    then obtain m where m: "\<omega>' = consume (t - r) m \<omega>1"
      using consumesD[OF B _ _ st2] rt by auto
    have "\<omega>' = consume t (m + n) \<omega>"
      using m n consume_consume[OF r0, of "t - r" m n \<omega>] rt by simp
    then show ?thesis ..
  qed
qed

lemma consumes_pow: "consumes \<alpha> \<Longrightarrow> consumes (SHP_pow_time n \<alpha>)"
  by (induction n) (simp_all add: consumes_test consumes_seq)

lemma consumes_star:
  assumes A: "consumes \<alpha>"
  shows "consumes (SHP_star_time \<alpha>)"
  unfolding consumes_def
proof (intro allI impI)
  fix k \<omega> t k' \<omega>' u
  assume t: "0 \<le> t" and st: "SHP_process (SHP_star_time \<alpha>) (k, \<omega>) t u = Some (k', \<omega>')"
  from SHP_process_star_cases[of \<alpha> "(k, \<omega>)" t u] st obtain n where
    "ereal t \<le> SHP_time (SHP_pow_time n \<alpha>) (k, \<omega>) u"
    "SHP_process (SHP_pow_time n \<alpha>) (k, \<omega>) t u = Some (k', \<omega>')" by auto
  then show "\<exists>n. \<omega>' = consume t n \<omega>" by (rule consumesD[OF consumes_pow[OF A] t])
qed

lemma consumes_foplus: "consumes \<alpha> \<Longrightarrow> consumes \<beta> \<Longrightarrow> consumes (foplus p \<alpha> \<beta>)"
  by (simp add: foplus_def consumes_cond consumes_seq consumes_draw)

end

subsection \<open> Measure-theoretic helpers \<close>

text \<open> Measurability on an event, through the restricted space. \<close>

lemma measurable_restrict_spaceI':
  assumes E: "E \<in> sets N"
    and sp: "\<And>\<omega>. \<omega> \<in> E \<Longrightarrow> f \<omega> \<in> space K"
    and C: "\<And>C. C \<in> sets K \<Longrightarrow> {\<omega> \<in> E. f \<omega> \<in> C} \<in> sets N"
  shows "f \<in> restrict_space N E \<rightarrow>\<^sub>M K"
proof (rule measurableI)
  have EN: "E \<subseteq> space N" using E by (rule sets.sets_into_space)
  have Esp: "E \<inter> space N \<in> sets N" using E EN by (simp add: Int_absorb2)
  show "\<omega> \<in> space (restrict_space N E) \<Longrightarrow> f \<omega> \<in> space K" for \<omega>
    using sp by (auto simp: space_restrict_space)
  fix C assume "C \<in> sets K"
  moreover have "f -` C \<inter> space (restrict_space N E) = {\<omega> \<in> E. f \<omega> \<in> C}"
    using EN by (auto simp: space_restrict_space)
  ultimately show "f -` C \<inter> space (restrict_space N E) \<in> sets (restrict_space N E)"
    using C by (simp add: sets_restrict_space_iff[OF Esp])
qed

lemma measurable_restrict_spaceD':
  assumes f: "f \<in> restrict_space N E \<rightarrow>\<^sub>M K" and E: "E \<in> sets N" and C: "C \<in> sets K"
  shows "{\<omega> \<in> E. f \<omega> \<in> C} \<in> sets N"
proof -
  have EN: "E \<subseteq> space N" using E by (rule sets.sets_into_space)
  have Esp: "E \<inter> space N \<in> sets N" using E EN by (simp add: Int_absorb2)
  have "f -` C \<inter> space (restrict_space N E) = {\<omega> \<in> E. f \<omega> \<in> C}"
    using EN by (auto simp: space_restrict_space)
  then show ?thesis
    using measurable_sets[OF f C] by (simp add: sets_restrict_space_iff[OF Esp])
qed

lemma measurable_map_option_measure:
  assumes "f \<in> A \<rightarrow>\<^sub>M B"
  shows "map_option f \<in> option_measure A \<rightarrow>\<^sub>M option_measure B"
proof -
  have "(\<lambda>x. case x of None \<Rightarrow> None | Some v \<Rightarrow> Some (f v)) \<in> option_measure A \<rightarrow>\<^sub>M option_measure B"
    by (rule measurable_case_option_measure[OF measurable_ident_sets[OF refl]])
       (auto intro: measurable_compose[OF measurable_compose[OF measurable_fst assms]
                    measurable_Some_option_measure] simp: split_def)
  moreover have "(\<lambda>x. case x of None \<Rightarrow> None | Some v \<Rightarrow> Some (f v)) = map_option f"
    by (auto split: option.splits)
  ultimately show ?thesis by simp
qed

text \<open> Dynkin's argument for independence on an event: an identity of the form
  @{text "P(A \<inter> H) = P(A \<inter> E) c"}, with @{term "H \<subseteq> E"} fixed, extends from an
  intersection-stable generator containing the whole space to the generated sigma-algebra. \<close>

lemma indep_event_sigma:
  assumes fN: "finite_measure N"
    and G: "Int_stable \<G>" "\<G> \<subseteq> sets N" "space N \<in> \<G>"
    and H: "H \<in> sets N" and E: "E \<in> sets N"
    and eq: "\<And>A. A \<in> \<G> \<Longrightarrow> measure N (A \<inter> H) = measure N (A \<inter> E) * c"
    and A: "A \<in> sigma_sets (space N) \<G>"
  shows "measure N (A \<inter> H) = measure N (A \<inter> E) * c"
proof -
  have GP: "\<G> \<subseteq> Pow (space N)" using G(2) sets.sets_into_space by blast
  have ss: "sigma_sets (space N) \<G> \<subseteq> sets N"
    using G(2) by (rule sets.sigma_sets_subset)
  show ?thesis
  proof (rule sigma_sets_induct_disjoint[OF G(1) GP A])
    show "measure N (A \<inter> H) = measure N (A \<inter> E) * c" if "A \<in> \<G>" for A
      using that by (rule eq)
    show "measure N ({} \<inter> H) = measure N ({} \<inter> E) * c" by simp
  next
    fix A assume A: "A \<in> sigma_sets (space N) \<G>"
      and IH: "measure N (A \<inter> H) = measure N (A \<inter> E) * c"
    have AN: "A \<in> sets N" using A ss by blast
    have top: "measure N H = measure N E * c"
      using eq[OF G(3)] H E sets.sets_into_space by (simp add: Int_absorb1)
    have "(space N - A) \<inter> H = H - (A \<inter> H)" using H sets.sets_into_space by blast
    moreover have "(space N - A) \<inter> E = E - (A \<inter> E)" using E sets.sets_into_space by blast
    ultimately show "measure N ((space N - A) \<inter> H) = measure N ((space N - A) \<inter> E) * c"
      using AN H E IH top
      by (simp add: finite_measure.finite_measure_Diff[OF fN] left_diff_distrib)
  next
    fix A :: "nat \<Rightarrow> _" assume df: "disjoint_family A" and A: "range A \<subseteq> sigma_sets (space N) \<G>"
      and IH: "\<And>i. measure N (A i \<inter> H) = measure N (A i \<inter> E) * c"
    have AN: "range A \<subseteq> sets N" using A ss by blast
    have 1: "(\<lambda>i. measure N (A i \<inter> H)) sums measure N (\<Union>i. A i \<inter> H)"
      using AN H df by (intro finite_measure.finite_measure_UNION[OF fN])
         (auto simp: disjoint_family_on_def)
    have 2: "(\<lambda>i. measure N (A i \<inter> E) * c) sums (measure N (\<Union>i. A i \<inter> E) * c)"
      using AN E df by (intro sums_mult2 finite_measure.finite_measure_UNION[OF fN])
         (auto simp: disjoint_family_on_def)
    show "measure N ((\<Union>i. A i) \<inter> H) = measure N ((\<Union>i. A i) \<inter> E) * c"
      using sums_unique2[OF 1[unfolded IH] 2] by (simp add: Int_UN_distrib2)
  qed
qed

text \<open> The trivial outcome space, for the measurability layer at the fresh type. \<close>

lemma sdl_space_unit: "sdl_space (count_space (UNIV :: unit set))"
  unfolding sdl_space_def by (rule prob_spaceI) simp

subsection \<open> The probabilistic setting \<close>

text \<open> The Brownian setting extended by the outcome shifts. The assumptions are the
  simple Markov property of the shift: @{term W} seen through @{term "\<theta> s"} is the
  increment process after @{term s}; @{term "\<theta> s"} preserves @{term M} and is independent
  of @{term "F s"}; the current draw is uniform, unaffected by time shifts and
  independent of the rest of the stream. The last assumption is a right-continuity of the
  shift: the events are generated by real functions that are right-continuous along every
  orbit of the shift (on Wiener space, the path evaluations and the draws). With it, the
  simple Markov property of the shift gives the strong one
  (@{thm [source] ito_strong_markov.shift_strong_markov}). They hold in the canonical model (Wiener
  measure times the uniform stream, with the natural filtration of the path). \<close>

locale sdl_fresh_base = sdl_filtered M F S + fresh_outcome \<theta> \<delta> U
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure" and \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a"
    and U :: "'a \<Rightarrow> real" +
  assumes \<theta>_measurable: "(\<lambda>p. \<theta> (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M"
    and \<theta>_preserving: "0 \<le> t \<Longrightarrow> distr M M (\<theta> t) = M"
    and \<theta>_indep_past: "0 \<le> s \<Longrightarrow>
        prob_space.indep_set M (sets (F s)) (sets (vimage_algebra (space M) (\<theta> s) M))"
    and \<delta>_measurable: "\<delta> \<in> M \<rightarrow>\<^sub>M M"
    and \<delta>_preserving: "distr M M \<delta> = M"
    and U_measurable: "U \<in> borel_measurable M"
    and U_uniform: "distr M borel U = uniform_measure lborel {0..1}"
    and U_\<theta>: "U (\<theta> t \<omega>) = U \<omega>"
    and U_indep: "prob_space.indep_set M (sets (vimage_algebra (space M) U borel))
        (sets (vimage_algebra (space M) \<delta> M))"
    and \<theta>_generated: "\<exists>\<F> :: ('a \<Rightarrow> real) set. (\<forall>f\<in>\<F>. f \<in> borel_measurable M) \<and>
        sets M \<subseteq> sigma_sets (space M) {f -` V \<inter> space M | f V. f \<in> \<F> \<and> V \<in> sets borel} \<and>
        (\<forall>f\<in>\<F>. \<forall>\<omega>\<in>space M. \<forall>t\<ge>0. continuous (at_right t) (\<lambda>s. f (\<theta> s \<omega>)))"

locale sdl_multi_fresh = sdl_multi_brownian M F W S + sdl_fresh_base M F S \<theta> \<delta> U
  for M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "'i::finite \<Rightarrow> (real, 'a, real) stochastic_process"
    and S :: "'s measure" and \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a"
    and U :: "'a \<Rightarrow> real" +
  assumes W_\<theta>: "\<And>i s t \<omega>. 0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow>
        process (W i) t (\<theta> s \<omega>) = process (W i) (s + t) \<omega> - process (W i) s \<omega>"
    and W_\<delta>: "\<And>i t \<omega>. process (W i) t (\<delta> \<omega>) = process (W i) t \<omega>"

context sdl_multi_fresh
begin

definition SDE_fresh_time :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp_time" where
  "SDE_fresh_time x b \<sigma> H = clocked \<theta> (SDE_time x b \<sigma> H)"

lemma SDE_fresh_md_starts: "SHP_starts_time (SDE_fresh_time x b \<sigma> H)"
  using SDE_md_starts[of x b \<sigma> H] by (auto simp: SHP_starts_time_def SDE_fresh_time_def SHP_process_clocked \<theta>_0)

end

locale sdl_fresh = sdl_brownian W F S + sdl_fresh_base "proc_source W" F S \<theta> \<delta> U
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure" and \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a"
    and U :: "'a \<Rightarrow> real" +
  assumes W_\<theta>: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow>
        process W t (\<theta> s \<omega>) = process W (s + t) \<omega> - process W s \<omega>"
    and W_\<delta>: "process W t (\<delta> \<omega>) = process W t \<omega>"
begin

text \<open> The fresh SDE: the Euclidean SDE of @{text SdL_SDE_Sem_MD}, run under the remaining outcome,
  which it shifts by the elapsed time. After a prefix that ends at time @{term s} in
  outcome @{term "\<theta> s \<omega>"}, it is driven by @{term "\<lambda>t. process W t (\<theta> s \<omega>)"}, the
  increments of @{term W} after @{term s} (@{thm W_\<theta>}). \<close>

definition SDE_fresh_time :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> unit \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp_time" where
"SDE_fresh_time x b \<sigma> H = clocked \<theta> (SDE_time x b \<sigma> H)"

abbreviation SDE_fresh1_time :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp_time" where
  "SDE_fresh1_time x b \<sigma> H \<equiv> SDE_fresh_time x b (\<lambda>k _. \<sigma> k) H"

lemma SDE_fresh_md_starts: "SHP_starts_time (SDE_fresh_time x b \<sigma> H)"
  using SDE_md_starts[of x b \<sigma> H] by (auto simp: SHP_starts_time_def SDE_fresh_time_def SHP_process_clocked \<theta>_0)

lemma SDE_fresh_starts: "vwb_lens x \<Longrightarrow> SHP_starts_time (SDE_fresh1_time x b \<sigma> H)"
  by (rule SDE_fresh_md_starts)

lemma consumes_SDE_fresh: "consumes (SDE_fresh1_time x b \<sigma> H)"
  by (simp add: SDE_fresh_time_def consumes_clocked)

text \<open> @{text "mon'"} for the fresh SDE. The bound must now hold at every outcome, since
  the formula is read at the shifted outcome. For outcome-independent formulas this is
  the current statement. \<close>

lemma SDE_fresh_mon:
  assumes "vwb_lens x" "sde_open x H" "H k" "0 \<le> l"
    and f: "\<And>v \<omega>'. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v, \<omega>') () \<le> l"
  shows "app_sdl (\<langle>SDE_fresh1_time x b \<sigma> H\<rangle>\<^sub>T f) (k, \<omega>) () \<le> l"
  unfolding fdia_app
proof (rule Sup_least, safe)
  fix t :: real
  assume t: "0 \<le> t"
  have p: "fst (dest_SHP_time (SDE_fresh1_time x b \<sigma> H) (k, \<omega>) ()) t =
           map_option (\<lambda>k'. (k', \<theta> t \<omega>)) (SHP_process (SDE1_time x b \<sigma> H) k t \<omega>)"
    by (simp add: SDE_fresh_time_def clocked.rep_eq SHP_process.rep_eq)
  show "(case fst (dest_SHP_time (SDE_fresh1_time x b \<sigma> H) (k, \<omega>) ()) t of
           Some v \<Rightarrow> app_sdl f v () | None \<Rightarrow> 0) \<le> l"
  proof (cases "SHP_process (SDE1_time x b \<sigma> H) k t \<omega>")
    case (Some v)
    then obtain u where "u \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}" "v = put\<^bsub>x\<^esub> k u"
      using SDE_md_process_closure[OF assms(1,3) Some] by blast
    then show ?thesis using Some f[of u "\<theta> t \<omega>"] by (simp add: p)
  qed (use assms(4) in \<open>simp add: p\<close>)
qed

text \<open> The fresh semantics on SDEs without a prefix is the current one, for
  outcome-independent formulas. So @{thm SDE_ville} and @{thm diff} transfer verbatim to
  @{term SDE_fresh_time} when it runs first. \<close>

lemma fdia_SDE_fresh:
  "outcome_indep f \<Longrightarrow> \<langle>SDE_fresh1_time x b \<sigma> H\<rangle>\<^sub>T (lift_sdl f) = lift_sdl (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T f)"
  by (simp add: SDE_fresh_time_def fdia_clocked)

end

context sdl_fresh_base
begin

subsubsection \<open> Fresh restarts \<close>

text \<open> Where and in which outcome a run from @{term "(k, \<omega>)"} ends. \<close>

definition ends :: "('a, 's) fshp_time \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"ends \<alpha> k \<omega> \<longleftrightarrow> SHP_time \<alpha> (k, \<omega>) () \<noteq> \<infinity> \<and>
   SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) () \<noteq> None"

definition end_state :: "('a, 's) fshp_time \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's" where
"end_state \<alpha> k \<omega> = fst (the (SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()))"

definition end_outcome :: "('a, 's) fshp_time \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 'a" where
"end_outcome \<alpha> k \<omega> = snd (the (SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()))"

text \<open> @{term "fresh_end P \<alpha> k"}: the past @{term P} of the run from @{term k} (a
  sub-sigma-algebra) determines whether and where it ends and its trajectory up to the
  end, and on the event that it ends, the remaining outcome is independent of the past
  and has law @{term M}. This is the probabilistic half of freshness. \<close>

definition fresh_end :: "'a measure \<Rightarrow> ('a, 's) fshp_time \<Rightarrow> 's \<Rightarrow> bool" where
"fresh_end P \<alpha> k \<longleftrightarrow> subalgebra M P \<and>
   {\<omega> \<in> space M. ends \<alpha> k \<omega>} \<in> sets P \<and>
   (\<lambda>\<omega>. SHP_time \<alpha> (k, \<omega>) ()) \<in> borel_measurable P \<and>
   (\<lambda>\<omega>. if ends \<alpha> k \<omega> then Some (end_state \<alpha> k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S \<and>
   (\<forall>t. (\<lambda>\<omega>. if ereal t \<le> SHP_time \<alpha> (k, \<omega>) () then map_option fst (SHP_process \<alpha> (k, \<omega>) t ())
             else None) \<in> P \<rightarrow>\<^sub>M option_measure S) \<and>
   (\<forall>\<omega> \<in> space M. ends \<alpha> k \<omega> \<longrightarrow> end_outcome \<alpha> k \<omega> \<in> space M) \<and>
   (\<forall>B \<in> sets M. {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B} \<in> sets M) \<and>
   (\<forall>A \<in> sets P. \<forall>B \<in> sets M.
      measure M (A \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega>}) * measure M B)"

text \<open> The restart principle, for an event @{term E} of the past @{term P} on which a
  past-measurable @{term X} and an outcome @{term Y} are defined, with @{term Y}
  independent of @{term P} on @{term E} and of law @{term M}: anything computed from
  @{term X} and @{term Y} averages, on @{term E}, as if @{term Y} were drawn afresh.
  Proof: restricted to @{term E} (within @{term A}), the joint law of @{term X} and
  @{term Y} is the product of the law of @{term X} and @{term M}. The two agree on
  rectangles by the independence (@{thm [source] pair_measure_eqI}), and Tonelli gives the
  right-hand side. \<close>

lemma restart_event:
  fixes X :: "'a \<Rightarrow> 'b" and T :: "'b measure"
  assumes sub: "subalgebra M P" and E: "E \<in> sets P"
    and XC: "\<And>C. C \<in> sets T \<Longrightarrow> {\<omega> \<in> E. X \<omega> \<in> C} \<in> sets P"
    and Xsp: "\<And>\<omega>. \<omega> \<in> E \<Longrightarrow> X \<omega> \<in> space T"
    and Ysp: "\<And>\<omega>. \<omega> \<in> E \<Longrightarrow> Y \<omega> \<in> space M"
    and Ymeas: "\<And>B. B \<in> sets M \<Longrightarrow> {\<omega> \<in> E. Y \<omega> \<in> B} \<in> sets M"
    and ind: "\<And>A B. A \<in> sets P \<Longrightarrow> B \<in> sets M \<Longrightarrow>
      measure M (A \<inter> {\<omega> \<in> E. Y \<omega> \<in> B}) = measure M (A \<inter> E) * measure M B"
    and A: "A \<in> sets P" and G: "G \<in> borel_measurable (T \<Otimes>\<^sub>M M)"
  shows "(\<integral>\<^sup>+\<omega>. indicator (A \<inter> E) \<omega> * G (X \<omega>, Y \<omega>) \<partial>M) =
         (\<integral>\<^sup>+\<omega>. indicator (A \<inter> E) \<omega> * (\<integral>\<^sup>+\<omega>'. G (X \<omega>, \<omega>') \<partial>M) \<partial>M)"
proof -
  have M: "prob_space M" by unfold_locales
  then have fM: "finite_measure M" by (rule prob_space.finite_measure)
  have sfM: "sigma_finite_measure M" using fM by (rule finite_measure.axioms(1))
  define \<Omega> where "\<Omega> = A \<inter> E"
  define N where "N = restrict_space M \<Omega>"
  have spP: "space P = space M" and setsP: "\<And>A. A \<in> sets P \<Longrightarrow> A \<in> sets M"
    using sub by (auto simp: subalgebra_def)
  have \<Omega>P: "\<Omega> \<in> sets P" unfolding \<Omega>_def using A E by blast
  then have \<Omega>M: "\<Omega> \<in> sets M" by (rule setsP)
  have \<Omega>sp: "\<Omega> \<inter> space M \<in> sets M" using \<Omega>M by (simp add: Int_absorb2 sets.sets_into_space)
  have spN: "space N = \<Omega>" using \<Omega>M sets.sets_into_space by (auto simp: N_def space_restrict_space)
  have XN: "X \<in> N \<rightarrow>\<^sub>M T"
  proof (rule measurableI)
    show "\<omega> \<in> space N \<Longrightarrow> X \<omega> \<in> space T" for \<omega>
      using Xsp by (auto simp: spN \<Omega>_def)
    fix C assume C: "C \<in> sets T"
    have "X -` C \<inter> space N = \<Omega> \<inter> {\<omega> \<in> E. X \<omega> \<in> C}"
      by (auto simp: spN \<Omega>_def)
    also have "\<dots> \<in> sets N"
      unfolding N_def sets_restrict_space_iff[OF \<Omega>sp] using \<Omega>M setsP[OF XC[OF C]] by blast
    finally show "X -` C \<inter> space N \<in> sets N" .
  qed
  have YN: "Y \<in> N \<rightarrow>\<^sub>M M"
  proof (rule measurableI)
    show "\<omega> \<in> space N \<Longrightarrow> Y \<omega> \<in> space M" for \<omega>
      using Ysp by (auto simp: spN \<Omega>_def)
    fix B assume B: "B \<in> sets M"
    have "Y -` B \<inter> space N = \<Omega> \<inter> {\<omega> \<in> E. Y \<omega> \<in> B}"
      by (auto simp: spN \<Omega>_def)
    also have "\<dots> \<in> sets N"
      unfolding N_def sets_restrict_space_iff[OF \<Omega>sp] using \<Omega>M Ymeas[OF B] by blast
    finally show "Y -` B \<inter> space N \<in> sets N" .
  qed
  have ZN: "(\<lambda>\<omega>. (X \<omega>, Y \<omega>)) \<in> N \<rightarrow>\<^sub>M T \<Otimes>\<^sub>M M"
    using XN YN by measurable
  have finN: "finite_measure N"
    unfolding N_def by (rule finite_measure_restrict_space[OF _ \<Omega>M]) unfold_locales
  interpret DX: finite_measure "distr N T X"
    by (rule finite_measure.finite_measure_distr[OF finN XN])
  have prod: "distr N T X \<Otimes>\<^sub>M M = distr N (T \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>))"
  proof (rule pair_measure_eqI)
    show "sigma_finite_measure (distr N T X)" ..
    show "sigma_finite_measure M" ..
    show "sets (distr N T X \<Otimes>\<^sub>M M) = sets (distr N (T \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>)))"
      by (simp cong: sets_pair_measure_cong)
    fix C B assume C: "C \<in> sets (distr N T X)" and B: "B \<in> sets M"
    then have C: "C \<in> sets T" by simp
    define A' where "A' = A \<inter> {\<omega> \<in> E. X \<omega> \<in> C}"
    have A'P: "A' \<in> sets P" unfolding A'_def using A XC[OF C] by blast
    have 1: "X -` C \<inter> space N = A' \<inter> E" by (auto simp: spN \<Omega>_def A'_def)
    have 2: "(\<lambda>\<omega>. (X \<omega>, Y \<omega>)) -` (C \<times> B) \<inter> space N = A' \<inter> {\<omega> \<in> E. Y \<omega> \<in> B}"
      by (auto simp: spN \<Omega>_def A'_def)
    have sub1: "A' \<inter> E \<subseteq> \<Omega>" and sub2: "A' \<inter> {\<omega> \<in> E. Y \<omega> \<in> B} \<subseteq> \<Omega>"
      by (auto simp: \<Omega>_def A'_def)
    have "emeasure (distr N T X) C * emeasure M B = emeasure M (A' \<inter> E) * emeasure M B"
      using C XN by (simp add: emeasure_distr 1) (simp add: N_def emeasure_restrict_space[OF \<Omega>sp sub1])
    also have "\<dots> = ennreal (measure M (A' \<inter> E) * measure M B)"
      by (simp add: finite_measure.emeasure_eq_measure[OF fM] ennreal_mult)
    also have "\<dots> = emeasure M (A' \<inter> {\<omega> \<in> E. Y \<omega> \<in> B})"
      by (simp add: finite_measure.emeasure_eq_measure[OF fM] ind[OF A'P B])
    also have "\<dots> = emeasure (distr N (T \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>))) (C \<times> B)"
      using C B ZN by (simp add: emeasure_distr 2) (simp add: N_def emeasure_restrict_space[OF \<Omega>sp sub2])
    finally show "emeasure (distr N T X) C * emeasure M B =
      emeasure (distr N (T \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>))) (C \<times> B)" .
  qed
  have G': "G \<in> borel_measurable (distr N T X \<Otimes>\<^sub>M M)"
    using G by (subst measurable_cong_sets[OF sets_pair_measure_cong[OF sets_distr refl] refl])
  have "(\<integral>\<^sup>+\<omega>. indicator (A \<inter> E) \<omega> * G (X \<omega>, Y \<omega>) \<partial>M) = (\<integral>\<^sup>+\<omega>. G (X \<omega>, Y \<omega>) \<partial>N)"
    unfolding N_def nn_integral_restrict_space[OF \<Omega>sp] by (simp add: \<Omega>_def mult.commute)
  also have "\<dots> = (\<integral>\<^sup>+z. G z \<partial>distr N (T \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>)))"
    using G ZN by (simp add: nn_integral_distr)
  also have "\<dots> = (\<integral>\<^sup>+x. (\<integral>\<^sup>+\<omega>'. G (x, \<omega>') \<partial>M) \<partial>distr N T X)"
    unfolding prod[symmetric] by (rule sigma_finite_measure.nn_integral_fst[OF sfM G', symmetric])
  also have "\<dots> = (\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+\<omega>'. G (X \<omega>, \<omega>') \<partial>M) \<partial>N)"
    using XN sigma_finite_measure.borel_measurable_nn_integral_fst[OF sfM G] by (simp add: nn_integral_distr)
  also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A \<inter> E) \<omega> * (\<integral>\<^sup>+\<omega>'. G (X \<omega>, \<omega>') \<partial>M) \<partial>M)"
    unfolding N_def nn_integral_restrict_space[OF \<Omega>sp] by (simp add: \<Omega>_def mult.commute)
  finally show ?thesis .
qed

text \<open> The key lemma: on the event that @{term \<alpha>} ends, anything computed from its end
  state and the remaining outcome has, given the past, the law of a fresh run from that
  end state. With @{term "G (k', \<omega>') = indicator {c..} (app_sdl (\<langle>\<beta>\<rangle>\<^sub>T f) (k', \<omega>') ())"}
  it says that @{term \<beta>} after @{term \<alpha>} behaves like @{term \<beta>} started afresh in
  @{term \<alpha>}'s end state. It is @{thm [source] restart_event} for the end state. \<close>

lemma fresh_end_restart:
  assumes fe: "fresh_end P \<alpha> k" and A: "A \<in> sets P"
    and G: "G \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  shows "(\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega>. ends \<alpha> k \<omega>}) \<omega> * G (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) \<partial>M) =
         (\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega>. ends \<alpha> k \<omega>}) \<omega> * (\<integral>\<^sup>+\<omega>'. G (end_state \<alpha> k \<omega>, \<omega>') \<partial>M) \<partial>M)"
proof -
  define E where "E = {\<omega> \<in> space M. ends \<alpha> k \<omega>}"
  have sub: "subalgebra M P" and E: "E \<in> sets P"
    and opt: "(\<lambda>\<omega>. if ends \<alpha> k \<omega> then Some (end_state \<alpha> k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    and Ysp: "\<And>\<omega>. \<omega> \<in> E \<Longrightarrow> end_outcome \<alpha> k \<omega> \<in> space M"
    and Ymeas: "\<And>B. B \<in> sets M \<Longrightarrow> {\<omega> \<in> E. end_outcome \<alpha> k \<omega> \<in> B} \<in> sets M"
    and ind: "\<And>A B. A \<in> sets P \<Longrightarrow> B \<in> sets M \<Longrightarrow>
      measure M (A \<inter> {\<omega> \<in> E. end_outcome \<alpha> k \<omega> \<in> B}) = measure M (A \<inter> E) * measure M B"
    using fe unfolding fresh_end_def E_def by (auto simp: conj_assoc)
  have spP: "space P = space M"
    using sub by (auto simp: subalgebra_def)
  have AM: "A \<subseteq> space M" using A spP sets.sets_into_space by blast
  have XC: "{\<omega> \<in> E. end_state \<alpha> k \<omega> \<in> C} \<in> sets P" if C: "C \<in> sets S" for C
  proof -
    have "Some ` C \<in> sets (option_measure S)"
      using sets.sets_into_space[OF C] C by (auto simp: sets_option_measure inj_vimage_image_eq)
    from measurable_sets[OF opt this] show ?thesis
      by (auto simp: spP vimage_def E_def elim!: rev_iffD1[OF _ arg_cong[where f="\<lambda>x. x \<in> sets P"]])
  qed
  have Xsp: "end_state \<alpha> k \<omega> \<in> space S" if "\<omega> \<in> E" for \<omega>
    using measurable_space[OF opt, of \<omega>] that by (auto simp: spP space_option_measure E_def)
  have eq: "A \<inter> {\<omega>. ends \<alpha> k \<omega>} = A \<inter> E" using AM by (auto simp: E_def)
  show ?thesis
    unfolding eq by (rule restart_event[OF sub E XC Xsp Ysp Ymeas ind A G])
qed

subsubsection \<open> Joint measurability of fresh programs \<close>

text \<open> The measurability layer of @{text SdL_measurable} at the fresh type: the state
  measure is the product of @{term S} and @{term M}, and the outer outcome is trivial. Its closure under the program
  operators is inherited. \<close>

definition fresh_meas :: "('a, 's) fshp_time \<Rightarrow> bool" where
"fresh_meas \<alpha> \<longleftrightarrow> sdl_space.shp_time_measurable (count_space UNIV) (S \<Otimes>\<^sub>M M) \<alpha>"

lemma fresh_meas_seq: "fresh_meas \<alpha> \<Longrightarrow> fresh_meas \<beta> \<Longrightarrow> fresh_meas (\<alpha> ;\<^sub>T \<beta>)"
  unfolding fresh_meas_def by (rule sdl_space.shp_measurable_seq[OF sdl_space_unit])

lemma fresh_meas_pow: "fresh_meas \<alpha> \<Longrightarrow> fresh_meas (SHP_pow_time n \<alpha>)"
  unfolding fresh_meas_def by (rule sdl_space.shp_measurable_pow[OF sdl_space_unit])

lemma fresh_meas_star: "fresh_meas \<alpha> \<Longrightarrow> fresh_meas (SHP_star_time \<alpha>)"
  unfolding fresh_meas_def by (rule sdl_space.shp_measurable_star[OF sdl_space_unit])

lemma fresh_meas_cond:
  "{z \<in> space (S \<Otimes>\<^sub>M M). b z} \<in> sets (S \<Otimes>\<^sub>M M) \<Longrightarrow> fresh_meas \<alpha> \<Longrightarrow> fresh_meas \<beta> \<Longrightarrow>
   fresh_meas (SHP_cond_time b \<alpha> \<beta>)"
  unfolding fresh_meas_def by (rule sdl_space.shp_measurable_cond[OF sdl_space_unit])

lemma fresh_meas_test: "{z \<in> space (S \<Otimes>\<^sub>M M). H z} \<in> sets (S \<Otimes>\<^sub>M M) \<Longrightarrow> fresh_meas (SHP_test_time H)"
  unfolding fresh_meas_def by (rule sdl_space.shp_measurable_test[OF sdl_space_unit])

lemma fresh_meas_draw: "fresh_meas draw"
  unfolding fresh_meas_def draw_def
proof (rule sdl_space.shp_measurable_discrete[OF sdl_space_unit])
  have "(\<lambda>z. (fst z, \<delta> (snd z))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
    using \<delta>_measurable by measurable
  then have "(\<lambda>x. Some (fst (fst x), \<delta> (snd (fst x)))) \<in> (S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space UNIV \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by (intro measurable_compose[OF measurable_compose[OF measurable_fst] measurable_Some_option_measure])
  then show "(\<lambda>(k\<omega>, u). Some (fst k\<omega>, \<delta> (snd k\<omega>))) \<in> (S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space UNIV \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by (simp add: split_def)
qed

lemma fresh_measD:
  assumes "fresh_meas \<alpha>"
  shows fresh_meas_time: "(\<lambda>z. SHP_time \<alpha> z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    and fresh_meas_process:
      "(\<lambda>x. SHP_process \<alpha> (snd x) (fst x) ()) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
proof -
  have T: "(\<lambda>(z, u). SHP_time \<alpha> z u) \<in> borel_measurable ((S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space UNIV)"
    and P: "(\<lambda>(t, (z, u)). SHP_process \<alpha> z t u) \<in> borel \<Otimes>\<^sub>M ((S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space UNIV) \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    using assms unfolding fresh_meas_def sdl_space.shp_time_measurable_def[OF sdl_space_unit] by auto
  have u: "(\<lambda>z. (z, ())) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M (S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space (UNIV :: unit set)"
    by measurable
  from measurable_compose[OF u T] show "(\<lambda>z. SHP_time \<alpha> z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    by simp
  have u': "(\<lambda>x. (fst x, (snd x, ()))) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M
      borel \<Otimes>\<^sub>M ((S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space (UNIV :: unit set))"
    by measurable
  from measurable_compose[OF u' P]
  show "(\<lambda>x. SHP_process \<alpha> (snd x) (fst x) ()) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by simp
qed

text \<open> A clocked program is jointly measurable when the underlying program is
  (@{const shp_time_measurable}), since the shift is jointly measurable (@{thm [source]
  \<theta>_measurable}). This is how @{term "SDE_fresh_time x b \<sigma> H"} meets @{const fresh_meas}
  (@{text fresh_meas_SDE_fresh}). \<close>

lemma fresh_meas_clocked:
  assumes a: "shp_time_measurable \<alpha>"
  shows "fresh_meas (clocked \<theta> \<alpha>)"
proof -
  have Ta: "(\<lambda>x. SHP_time \<alpha> (fst x) (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    and Pa: "(\<lambda>x. SHP_process \<alpha> (fst (snd x)) (fst x) (snd (snd x))) \<in>
      (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using a unfolding shp_time_measurable_def by (simp_all add: split_def)
  have time: "SHP_time (clocked \<theta> \<alpha>) z u = SHP_time \<alpha> (fst z) (snd z)" for z u
    by (cases z) simp
  have proc: "SHP_process (clocked \<theta> \<alpha>) z t u =
      (case SHP_process \<alpha> (fst z) t (snd z) of None \<Rightarrow> None | Some v \<Rightarrow> Some (v, \<theta> t (snd z)))" for z t u
    by (cases z) (simp add: SHP_process_clocked split: option.splits)
  define PM where "PM = (borel :: real measure) \<Otimes>\<^sub>M ((S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space (UNIV :: unit set))"
  have h: "(\<lambda>x. SHP_process \<alpha> (fst (fst (snd x))) (fst x) (snd (fst (snd x)))) \<in> PM \<rightarrow>\<^sub>M option_measure S"
  proof -
    have "(\<lambda>x. (fst x, fst (snd x))) \<in> PM \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
      unfolding PM_def by measurable
    from measurable_compose[OF this Pa] show ?thesis by simp
  qed
  have g: "(\<lambda>(v, x). Some (v, \<theta> (fst x) (snd (fst (snd x))))) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
  proof -
    have "(\<lambda>y. (fst (snd y), snd (fst (snd (snd y))))) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M"
      unfolding PM_def by measurable
    from measurable_compose[OF this \<theta>_measurable]
    have th: "(\<lambda>y. \<theta> (fst (snd y)) (snd (fst (snd (snd y))))) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M M" by simp
    have "(\<lambda>y. (fst y, \<theta> (fst (snd y)) (snd (fst (snd (snd y)))))) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
      by (rule measurable_Pair[OF measurable_fst th])
    from measurable_compose[OF this measurable_Some_option_measure] show ?thesis
      by (simp add: split_def)
  qed
  have "(\<lambda>x. case SHP_process \<alpha> (fst (fst (snd x))) (fst x) (snd (fst (snd x))) of None \<Rightarrow> None
      | Some v \<Rightarrow> Some (v, \<theta> (fst x) (snd (fst (snd x))))) \<in> PM \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by (rule measurable_case_option_measure[OF h measurable_None_option_measure g])
  then have P: "(\<lambda>(t, (z, u)). SHP_process (clocked \<theta> \<alpha>) z t u) \<in> PM \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by (simp add: proc split_def)
  have T: "(\<lambda>(z, u). SHP_time (clocked \<theta> \<alpha>) z u) \<in> borel_measurable ((S \<Otimes>\<^sub>M M) \<Otimes>\<^sub>M count_space (UNIV :: unit set))"
    using measurable_compose[OF measurable_fst Ta] by (simp add: time split_def)
  show ?thesis
    unfolding fresh_meas_def sdl_space.shp_time_measurable_def[OF sdl_space_unit]
    using T P by (simp add: PM_def)
qed

end

context sdl_fresh
begin
lemma fresh_meas_SDE_fresh: "sde_meas S x b \<sigma> H \<Longrightarrow> fresh_meas (SDE_fresh1_time x b \<sigma> H)"
  unfolding SDE_fresh_time_def
  by (rule fresh_meas_clocked[OF SDE_md_measurable[OF sde_meas_md_real[THEN iffD2]]])

end

context sdl_fresh_base
begin

text \<open> The end point (state and outcome) of a jointly measurable program. \<close>

lemma fresh_meas_end:
  assumes a: "fresh_meas \<alpha>"
  shows "(\<lambda>z. if ends \<alpha> (fst z) (snd z) then Some (end_state \<alpha> (fst z) (snd z), end_outcome \<alpha> (fst z) (snd z))
             else None) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
proof -
  have T: "(\<lambda>z. SHP_time \<alpha> z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" by (rule fresh_meas_time[OF a])
  have P: "(\<lambda>x. SHP_process \<alpha> (snd x) (fst x) ()) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by (rule fresh_meas_process[OF a])
  have "(\<lambda>z. (real_of_ereal (SHP_time \<alpha> z ()), z)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
    using T by measurable
  from measurable_compose[OF this P]
  have P': "(\<lambda>z. SHP_process \<alpha> z (real_of_ereal (SHP_time \<alpha> z ())) ()) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    by simp
  have inf: "{z \<in> space (S \<Otimes>\<^sub>M M). SHP_time \<alpha> z () = \<infinity>} \<in> sets (S \<Otimes>\<^sub>M M)"
    using T by measurable
  have "(\<lambda>z. if SHP_time \<alpha> z () = \<infinity> then None else SHP_process \<alpha> z (real_of_ereal (SHP_time \<alpha> z ())) ())
      \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    using P' inf by (intro measurable_If) auto
  moreover have "(if SHP_time \<alpha> z () = \<infinity> then None else SHP_process \<alpha> z (real_of_ereal (SHP_time \<alpha> z ())) ()) =
      (if ends \<alpha> (fst z) (snd z) then Some (end_state \<alpha> (fst z) (snd z), end_outcome \<alpha> (fst z) (snd z)) else None)" for z
    by (cases "SHP_process \<alpha> z (real_of_ereal (SHP_time \<alpha> z ())) ()")
       (auto simp: ends_def end_state_def end_outcome_def)
  ultimately show ?thesis by simp
qed

subsubsection \<open> Sequential composition, pathwise \<close>

lemma time_seq_fresh:
  "SHP_time (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) () = SHP_time \<alpha> (k, \<omega>) () +
     (if ends \<alpha> k \<omega> then SHP_time \<beta> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) () else 0)"
  by (cases "SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()";
      cases "SHP_time \<alpha> (k, \<omega>) ()")
     (auto simp: SHP_time_seq ends_def end_state_def end_outcome_def)

lemma ends_seq_fresh:
  "ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<longleftrightarrow> ends \<alpha> k \<omega> \<and> ends \<beta> (end_state \<alpha> k \<omega>) (end_outcome \<alpha> k \<omega>)"
  using SHP_time_nonneg[of \<beta> "(end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>)" "()"]
  by (cases "SHP_time \<alpha> (k, \<omega>) ()"; cases "SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()";
      cases "SHP_time \<beta> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) ()";
      auto simp: ends_def end_state_def end_outcome_def SHP_process_seq SHP_time_seq)

lemma end_seq_fresh:
  assumes "ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>"
  shows "end_state (\<alpha> ;\<^sub>T \<beta>) k \<omega> = end_state \<beta> (end_state \<alpha> k \<omega>) (end_outcome \<alpha> k \<omega>)"
    and "end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> = end_outcome \<beta> (end_state \<alpha> k \<omega>) (end_outcome \<alpha> k \<omega>)"
  using assms SHP_time_nonneg[of \<beta> "(end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>)" "()"]
  by (cases "SHP_time \<alpha> (k, \<omega>) ()"; cases "SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()";
      cases "SHP_time \<beta> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) ()";
      auto simp: ends_def end_state_def end_outcome_def SHP_process_seq SHP_time_seq)+

lemma traj_seq_fresh:
  "(if ereal t \<le> SHP_time (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) () then map_option fst (SHP_process (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) t ()) else None) =
   (if ereal t < SHP_time \<alpha> (k, \<omega>) ()
    then (if ereal t \<le> SHP_time \<alpha> (k, \<omega>) () then map_option fst (SHP_process \<alpha> (k, \<omega>) t ()) else None)
    else if ends \<alpha> k \<omega>
    then (if ereal (t - real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) \<le> SHP_time \<beta> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) ()
          then map_option fst (SHP_process \<beta> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) (t - real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ())
          else None)
    else None)"
  using SHP_time_nonneg[of \<beta> "(end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>)" "()"]
  by (cases "SHP_time \<alpha> (k, \<omega>) ()"; cases "SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()";
      cases "SHP_time \<beta> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) ()";
      auto simp: ends_def end_state_def end_outcome_def SHP_process_seq SHP_time_seq)

text \<open> Fresh ends compose. The past of @{term "\<alpha> ;\<^sub>T \<beta>"} is generated by the past of
  @{term \<alpha>} and by the events about @{term \<alpha>}'s end time, end state and end outcome
  that, for each fixed end time and end state, lie in the past of @{term \<beta>} from that
  state (a sectionwise sigma-algebra). So the pasts @{term "Q k'"} need not depend
  measurably on @{term k'}. The trajectory of @{term \<beta>} is read at the random time
  @{text "t - T"}, where @{text T} is the end time of @{term \<alpha>}, and at @{term \<beta>}'s end
  time: hence @{term "fresh_meas \<beta>"}, joint measurability in time, state and outcome.
  Independence holds on the generating events by @{thm [source] restart_event} applied to
  the end time and end state of @{term \<alpha>} and the independence of @{term \<beta>}'s end
  outcome from a fixed start state; Dynkin's argument (@{thm [source] indep_event_sigma})
  extends it. The composite past contains the past of @{term \<alpha>}. \<close>

lemma fresh_end_seq:
  assumes fa: "fresh_end P \<alpha> k"
    and fb: "\<And>k'. k' \<in> space S \<Longrightarrow> fresh_end (Q k') \<beta> k'"
    and mb: "fresh_meas \<beta>"
  shows "\<exists>R. fresh_end R (\<alpha> ;\<^sub>T \<beta>) k \<and> sets P \<subseteq> sets R"
proof -
  have Mp: "prob_space M" by unfold_locales
  then have fM: "finite_measure M" by (rule prob_space.finite_measure)
  define E1 where "E1 = {\<omega> \<in> space M. ends \<alpha> k \<omega>}"
  define s where "s = (\<lambda>\<omega>. real_of_ereal (SHP_time \<alpha> (k, \<omega>) ()))"
  define X1 where "X1 = end_state \<alpha> k"
  define Y1 where "Y1 = end_outcome \<alpha> k"
  define Z where "Z = (\<lambda>\<omega>. ((s \<omega>, X1 \<omega>), Y1 \<omega>))"
  define TS where "TS = (borel :: real measure) \<Otimes>\<^sub>M S"
  define TM where "TM = TS \<Otimes>\<^sub>M M"
  have subP: "subalgebra M P" and E1P: "E1 \<in> sets P"
    and Ta: "(\<lambda>\<omega>. SHP_time \<alpha> (k, \<omega>) ()) \<in> borel_measurable P"
    and opta: "(\<lambda>\<omega>. if ends \<alpha> k \<omega> then Some (X1 \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    and traja: "\<And>t. (\<lambda>\<omega>. if ereal t \<le> SHP_time \<alpha> (k, \<omega>) () then map_option fst (SHP_process \<alpha> (k, \<omega>) t ())
             else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    and Y1sp: "\<And>\<omega>. \<omega> \<in> E1 \<Longrightarrow> Y1 \<omega> \<in> space M"
    and Y1meas: "\<And>B. B \<in> sets M \<Longrightarrow> {\<omega> \<in> E1. Y1 \<omega> \<in> B} \<in> sets M"
    and inda: "\<And>A B. A \<in> sets P \<Longrightarrow> B \<in> sets M \<Longrightarrow>
      measure M (A \<inter> {\<omega> \<in> E1. Y1 \<omega> \<in> B}) = measure M (A \<inter> E1) * measure M B"
    using fa unfolding fresh_end_def E1_def X1_def Y1_def by (auto simp: conj_assoc)
  have Qsub: "\<And>k'. k' \<in> space S \<Longrightarrow> subalgebra M (Q k')"
    and Qends: "\<And>k'. k' \<in> space S \<Longrightarrow> {\<omega> \<in> space M. ends \<beta> k' \<omega>} \<in> sets (Q k')"
    and QT: "\<And>k'. k' \<in> space S \<Longrightarrow> (\<lambda>\<omega>. SHP_time \<beta> (k', \<omega>) ()) \<in> borel_measurable (Q k')"
    and Qopt: "\<And>k'. k' \<in> space S \<Longrightarrow>
      (\<lambda>\<omega>. if ends \<beta> k' \<omega> then Some (end_state \<beta> k' \<omega>) else None) \<in> Q k' \<rightarrow>\<^sub>M option_measure S"
    and Qtraj: "\<And>k' t. k' \<in> space S \<Longrightarrow> (\<lambda>\<omega>. if ereal t \<le> SHP_time \<beta> (k', \<omega>) ()
      then map_option fst (SHP_process \<beta> (k', \<omega>) t ()) else None) \<in> Q k' \<rightarrow>\<^sub>M option_measure S"
    and Qsp: "\<And>k' \<omega>. k' \<in> space S \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow> ends \<beta> k' \<omega> \<Longrightarrow> end_outcome \<beta> k' \<omega> \<in> space M"
    and Qind: "\<And>k' A B. k' \<in> space S \<Longrightarrow> A \<in> sets (Q k') \<Longrightarrow> B \<in> sets M \<Longrightarrow>
      measure M (A \<inter> {\<omega> \<in> space M. ends \<beta> k' \<omega> \<and> end_outcome \<beta> k' \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends \<beta> k' \<omega>}) * measure M B"
    using fb unfolding fresh_end_def by blast+
  have Qspace: "space (Q k') = space M" if "k' \<in> space S" for k'
    using Qsub[OF that] by (simp add: subalgebra_def)
  have Xbsp: "end_state \<beta> k' \<omega> \<in> space S" if "k' \<in> space S" "\<omega> \<in> space M" "ends \<beta> k' \<omega>" for k' \<omega>
    using measurable_space[OF Qopt[OF that(1)], of \<omega>] that by (auto simp: Qspace space_option_measure)
  have spP: "space P = space M" and setsP: "sets P \<subseteq> sets M"
    using subP by (auto simp: subalgebra_def)
  have E1M: "E1 \<in> sets M" using E1P setsP by blast
  have E1sp: "E1 \<subseteq> space M" by (auto simp: E1_def)
  have X1sp: "X1 \<omega> \<in> space S" if "\<omega> \<in> E1" for \<omega>
    using measurable_space[OF opta, of \<omega>] that by (auto simp: spP space_option_measure E1_def)
  have spTS: "space TS = UNIV \<times> space S" by (simp add: TS_def space_pair_measure)
  have spTM: "space TM = (UNIV \<times> space S) \<times> space M" by (simp add: TM_def TS_def space_pair_measure)
  have Zsp: "Z \<omega> \<in> space TM" if "\<omega> \<in> E1" for \<omega>
    using X1sp[OF that] Y1sp[OF that] by (simp add: Z_def spTM)
  have sP: "s \<in> borel_measurable P" unfolding s_def using Ta by measurable
  have X1C: "{\<omega> \<in> E1. X1 \<omega> \<in> C} \<in> sets P" if C: "C \<in> sets S" for C
  proof -
    have "Some ` C \<in> sets (option_measure S)"
      using sets.sets_into_space[OF C] C by (auto simp: sets_option_measure inj_vimage_image_eq)
    from measurable_sets[OF opta this] show ?thesis
      by (auto simp: spP vimage_def E1_def elim!: rev_iffD1[OF _ arg_cong[where f="\<lambda>x. x \<in> sets P"]])
  qed
  have sX1P: "(\<lambda>\<omega>. (s \<omega>, X1 \<omega>)) \<in> restrict_space P E1 \<rightarrow>\<^sub>M TS"
    unfolding TS_def
  proof (rule measurable_Pair)
    show "s \<in> restrict_space P E1 \<rightarrow>\<^sub>M borel" by (rule measurable_restrict_space1[OF sP])
    show "X1 \<in> restrict_space P E1 \<rightarrow>\<^sub>M S" by (rule measurable_restrict_spaceI'[OF E1P X1sp X1C])
  qed
  have sX1C: "{\<omega> \<in> E1. (s \<omega>, X1 \<omega>) \<in> C} \<in> sets P" if "C \<in> sets TS" for C
    by (rule measurable_restrict_spaceD'[OF sX1P E1P that])
  have sX1sp: "(s \<omega>, X1 \<omega>) \<in> space TS" if "\<omega> \<in> E1" for \<omega>
    using X1sp[OF that] by (simp add: spTS)
  have sX1M: "(\<lambda>\<omega>. (s \<omega>, X1 \<omega>)) \<in> restrict_space M E1 \<rightarrow>\<^sub>M TS"
    using sX1sp sX1C setsP by (intro measurable_restrict_spaceI'[OF E1M]) auto
  have Y1R: "Y1 \<in> restrict_space M E1 \<rightarrow>\<^sub>M M"
    by (rule measurable_restrict_spaceI'[OF E1M Y1sp Y1meas])
  have ZM: "Z \<in> restrict_space M E1 \<rightarrow>\<^sub>M TM"
    using measurable_Pair[OF sX1M Y1R] by (simp add: Z_def TM_def)
  have ZD: "{\<omega> \<in> E1. Z \<omega> \<in> D} \<in> sets M" if "D \<in> sets TM" for D
    by (rule measurable_restrict_spaceD'[OF ZM E1M that])

  text \<open> The sectionwise sigma-algebra of the past of @{term \<beta>}, and the generators of the
    composite past. \<close>
  define \<D> where "\<D> = {D \<in> sets TM. \<forall>r. \<forall>k' \<in> space S. {\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> D} \<in> sets (Q k')}"
  define \<G> where "\<G> = {A \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D} | A D. A \<in> sets P \<and> D \<in> \<D>}"
  define R where "R = sigma (space M) \<G>"
  have sec_sp: "{\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> space TM} = space M" if "k' \<in> space S" for r k'
    using that by (auto simp: spTM)
  have Qtop: "space M \<in> sets (Q k')" if "k' \<in> space S" for k'
    using sets.top[of "Q k'"] Qspace[OF that] by simp
  have D_top: "space TM \<in> \<D>"
    unfolding \<D>_def using sec_sp Qtop by auto
  have D_int: "D \<inter> D' \<in> \<D>" if "D \<in> \<D>" "D' \<in> \<D>" for D D'
  proof -
    have "{\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> D \<inter> D'} =
        {\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> D} \<inter> {\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> D'}" for r k'
      by auto
    then show ?thesis using that unfolding \<D>_def by auto
  qed
  have D_fun: "f -` B \<inter> space TM \<in> \<D>"
    if f: "f \<in> TM \<rightarrow>\<^sub>M K" and fs: "\<And>r k'. k' \<in> space S \<Longrightarrow> (\<lambda>\<omega>'. f ((r, k'), \<omega>')) \<in> Q k' \<rightarrow>\<^sub>M K"
      and B: "B \<in> sets K" for f :: "(real \<times> 's) \<times> 'a \<Rightarrow> 'c" and K B
  proof -
    have "{\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> f -` B \<inter> space TM} = (\<lambda>\<omega>'. f ((r, k'), \<omega>')) -` B \<inter> space (Q k')"
      if "k' \<in> space S" for r k'
      using that by (auto simp: spTM Qspace)
    then show ?thesis
      unfolding \<D>_def using measurable_sets[OF f B] measurable_sets[OF fs B] by auto
  qed
  have DM: "{\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D} \<in> sets M" if "D \<in> sets TM" for D
  proof -
    have "{\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D} = space M - {\<omega> \<in> E1. Z \<omega> \<in> space TM - D}"
      using Zsp E1sp by auto
    then show ?thesis using ZD[of "space TM - D"] that by auto
  qed
  have GI: "A \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D} \<in> \<G>" if "A \<in> sets P" "D \<in> \<D>" for A D
    using that unfolding \<G>_def by blast
  have GM: "\<G> \<subseteq> sets M"
    unfolding \<G>_def \<D>_def using DM setsP by blast
  have GP: "\<G> \<subseteq> Pow (space M)"
    using GM sets.sets_into_space by blast
  have Gsp: "space M \<in> \<G>"
  proof -
    have "space M \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> space TM} = space M"
      using Zsp by auto
    then show ?thesis using GI[OF _ D_top, of "space M"] spP by (metis sets.top)
  qed
  have Gint: "Int_stable \<G>"
  proof (rule Int_stableI)
    fix a b assume "a \<in> \<G>" "b \<in> \<G>"
    then obtain A D A' D' where a: "a = A \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D}" "A \<in> sets P" "D \<in> \<D>"
      and b: "b = A' \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D'}" "A' \<in> sets P" "D' \<in> \<D>"
      unfolding \<G>_def by blast
    have "a \<inter> b = (A \<inter> A') \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D \<inter> D'}"
      using a b by auto
    then show "a \<inter> b \<in> \<G>" using GI[OF sets.Int[OF a(2) b(2)] D_int[OF a(3) b(3)]] by simp
  qed
  have RS: "sets R = sigma_sets (space M) \<G>"
    unfolding R_def using GP by (intro sets_measure_of) auto
  have Rsp: "space R = space M"
    unfolding R_def using GP by (intro space_measure_of) auto
  have subR: "subalgebra M R"
    unfolding subalgebra_def using RS Rsp sets.sigma_sets_subset[OF GM] by simp
  have RM: "sets R \<subseteq> sets M" using subR by (simp add: subalgebra_def)
  have PR: "sets P \<subseteq> sets R"
  proof
    fix A assume A: "A \<in> sets P"
    then have "A \<subseteq> space M" using spP sets.sets_into_space by blast
    then have "A = A \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> space TM}" using Zsp by auto
    then show "A \<in> sets R" using GI[OF A D_top] RS by (auto intro: sigma_sets.Basic)
  qed
  have subRP: "subalgebra R P" using PR spP Rsp by (simp add: subalgebra_def)
  have E1R: "E1 \<in> sets R" using PR E1P by blast
  have ZR: "{\<omega> \<in> E1. Z \<omega> \<in> D} \<in> sets R" if "D \<in> \<D>" for D
  proof -
    have "E1 \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D} = {\<omega> \<in> E1. Z \<omega> \<in> D}" using E1sp by auto
    then show ?thesis using GI[OF E1P that] RS by (auto intro: sigma_sets.Basic)
  qed
  have F3: "(\<lambda>\<omega>. if \<omega> \<in> E1 then f (Z \<omega>) else c) \<in> R \<rightarrow>\<^sub>M K"
    if f: "f \<in> TM \<rightarrow>\<^sub>M K" and fs: "\<And>r k'. k' \<in> space S \<Longrightarrow> (\<lambda>\<omega>'. f ((r, k'), \<omega>')) \<in> Q k' \<rightarrow>\<^sub>M K"
      and c: "c \<in> space K" for f :: "(real \<times> 's) \<times> 'a \<Rightarrow> 'c" and K c
  proof (rule measurableI)
    show "(if \<omega> \<in> E1 then f (Z \<omega>) else c) \<in> space K" if "\<omega> \<in> space R" for \<omega>
      using measurable_space[OF f Zsp] c by auto
    fix B assume B: "B \<in> sets K"
    have "(\<lambda>\<omega>. if \<omega> \<in> E1 then f (Z \<omega>) else c) -` B \<inter> space R =
        {\<omega> \<in> E1. Z \<omega> \<in> f -` B \<inter> space TM} \<union> (if c \<in> B then space M - E1 else {})"
      using Zsp E1sp by (auto simp: Rsp split: if_splits)
    moreover have "{\<omega> \<in> E1. Z \<omega> \<in> f -` B \<inter> space TM} \<in> sets R"
      by (rule ZR[OF D_fun[OF f fs B]])
    moreover have "space M - E1 \<in> sets R"
      using E1R Rsp by (metis sets.compl_sets)
    ultimately show "(\<lambda>\<omega>. if \<omega> \<in> E1 then f (Z \<omega>) else c) -` B \<inter> space R \<in> sets R"
      by auto
  qed

  text \<open> Joint maps of @{term \<beta>} on @{term TM}. \<close>
  have pr: "(\<lambda>z. (snd (fst z), snd z)) \<in> TM \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
    unfolding TM_def TS_def by measurable
  define eb :: "(real \<times> 's) \<times> 'a \<Rightarrow> ('s \<times> 'a) option" where "eb = (\<lambda>z. if ends \<beta> (snd (fst z)) (snd z)
      then Some (end_state \<beta> (snd (fst z)) (snd z), end_outcome \<beta> (snd (fst z)) (snd z)) else None)"
  have ebM: "eb \<in> TM \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
    unfolding eb_def using measurable_compose[OF pr fresh_meas_end[OF mb]] by (simp only: fst_conv snd_conv)
  define HE where "HE = {z \<in> space TM. ends \<beta> (snd (fst z)) (snd z)}"
  define HB where "HB = (\<lambda>B. {z \<in> space TM. ends \<beta> (snd (fst z)) (snd z) \<and> end_outcome \<beta> (snd (fst z)) (snd z) \<in> B})"
  have HE_D: "HE \<in> \<D>"
  proof -
    have "HE = space TM - {z \<in> space TM. eb z = None}" by (auto simp: HE_def eb_def)
    then have "HE \<in> sets TM" using pred_None_option_measure[OF ebM] by auto
    moreover have "{\<omega>' \<in> space M. ((r, k'), \<omega>') \<in> HE} = {\<omega> \<in> space M. ends \<beta> k' \<omega>}" if "k' \<in> space S" for r k'
      using that by (auto simp: HE_def spTM)
    ultimately show ?thesis unfolding \<D>_def using Qends by auto
  qed
  have HB_M: "HB B \<in> sets TM" if B: "B \<in> sets M" for B
  proof -
    have "Some ` (space S \<times> B) \<in> sets (option_measure (S \<Otimes>\<^sub>M M))"
      using sets.sets_into_space[OF B] B
      by (auto simp: sets_option_measure space_pair_measure inj_vimage_image_eq)
    from measurable_sets[OF ebM this]
    have "eb -` (Some ` (space S \<times> B)) \<inter> space TM \<in> sets TM" .
    moreover have "eb -` (Some ` (space S \<times> B)) \<inter> space TM = HB B"
      using Xbsp by (auto simp: HB_def eb_def spTM)
    ultimately show ?thesis by simp
  qed
  have HB_sec: "Pair (r, k') -` HB B = {\<omega>' \<in> space M. ends \<beta> k' \<omega>' \<and> end_outcome \<beta> k' \<omega>' \<in> B}"
    if "k' \<in> space S" for r k' B
    using that by (auto simp: HB_def spTM)
  have HE_sec: "Pair (r, k') -` HE = {\<omega>' \<in> space M. ends \<beta> k' \<omega>'}" if "k' \<in> space S" for r k'
    using that by (auto simp: HE_def spTM)

  text \<open> The composite, pathwise. \<close>
  have endsc: "ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<longleftrightarrow> \<omega> \<in> E1 \<and> Z \<omega> \<in> HE" if "\<omega> \<in> space M" for \<omega>
    using that Zsp by (auto simp: ends_seq_fresh E1_def HE_def Z_def X1_def Y1_def)
  have endsBc: "ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B \<longleftrightarrow> \<omega> \<in> E1 \<and> Z \<omega> \<in> HB B"
    if "\<omega> \<in> space M" for \<omega> B
    using that Zsp by (auto simp: ends_seq_fresh end_seq_fresh E1_def HB_def Z_def X1_def Y1_def)

  text \<open> The clauses of @{const fresh_end} for the composite. \<close>
  have c_ends: "{\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>} \<in> sets R"
  proof -
    have "{\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>} = {\<omega> \<in> E1. Z \<omega> \<in> HE}"
      using endsc E1sp by auto
    then show ?thesis using ZR[OF HE_D] by simp
  qed
  have c_time: "(\<lambda>\<omega>. SHP_time (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) ()) \<in> borel_measurable R"
  proof -
    have fT: "(\<lambda>z. SHP_time \<beta> (snd (fst z), snd z) ()) \<in> borel_measurable TM"
      using measurable_compose[OF pr fresh_meas_time[OF mb]] by simp
    have "(\<lambda>\<omega>. if \<omega> \<in> E1 then SHP_time \<beta> (snd (fst (Z \<omega>)), snd (Z \<omega>)) () else 0) \<in> borel_measurable R"
      by (rule F3[OF fT]) (simp_all add: QT)
    then have "(\<lambda>\<omega>. SHP_time \<alpha> (k, \<omega>) () + (if \<omega> \<in> E1 then SHP_time \<beta> (snd (fst (Z \<omega>)), snd (Z \<omega>)) () else 0))
        \<in> borel_measurable R"
      using measurable_from_subalg[OF subRP Ta] by (intro borel_measurable_ereal_add)
    then show ?thesis
      by (rule measurable_cong[THEN iffD1, rotated])
         (simp add: time_seq_fresh Rsp E1_def Z_def X1_def Y1_def)
  qed
  have c_opt: "(\<lambda>\<omega>. if ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> then Some (end_state (\<alpha> ;\<^sub>T \<beta>) k \<omega>) else None) \<in> R \<rightarrow>\<^sub>M option_measure S"
  proof -
    have fo: "(\<lambda>z. map_option fst (eb z)) \<in> TM \<rightarrow>\<^sub>M option_measure S"
      using measurable_compose[OF ebM measurable_map_option_measure[OF measurable_fst]] by simp
    have "(\<lambda>\<omega>. if \<omega> \<in> E1 then map_option fst (eb (Z \<omega>)) else None) \<in> R \<rightarrow>\<^sub>M option_measure S"
      by (rule F3[OF fo]) (auto simp: eb_def space_option_measure intro: measurable_cong[THEN iffD1, OF _ Qopt])
    then show ?thesis
      by (rule measurable_cong[THEN iffD1, rotated])
         (auto simp: Rsp eb_def endsc HE_def end_seq_fresh Z_def X1_def Y1_def E1_def ends_seq_fresh)
  qed
  have c_traj: "(\<lambda>\<omega>. if ereal t \<le> SHP_time (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) () then map_option fst (SHP_process (\<alpha> ;\<^sub>T \<beta>) (k, \<omega>) t ())
      else None) \<in> R \<rightarrow>\<^sub>M option_measure S" for t
  proof -
    define ft where "ft = (\<lambda>z. if ereal (t - fst (fst z)) \<le> SHP_time \<beta> (snd (fst z), snd z) ()
      then map_option fst (SHP_process \<beta> (snd (fst z), snd z) (t - fst (fst z)) ()) else None)"
    have ftM: "ft \<in> TM \<rightarrow>\<^sub>M option_measure S"
    proof -
      have q: "(\<lambda>z. (t - fst (fst z), (snd (fst z), snd z))) \<in> TM \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
        unfolding TM_def TS_def by measurable
      have p: "(\<lambda>z. SHP_process \<beta> (snd (fst z), snd z) (t - fst (fst z)) ()) \<in> TM \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
        using measurable_compose[OF q fresh_meas_process[OF mb]] by simp
      have fT: "(\<lambda>z. SHP_time \<beta> (snd (fst z), snd z) ()) \<in> borel_measurable TM"
        using measurable_compose[OF pr fresh_meas_time[OF mb]] by simp
      have tt: "(\<lambda>z. ereal (t - fst (fst z))) \<in> borel_measurable TM"
        unfolding TM_def TS_def by measurable
      have "{z \<in> space TM. ereal (t - fst (fst z)) \<le> SHP_time \<beta> (snd (fst z), snd z) ()} \<in> sets TM"
        using tt fT by measurable
      then show ?thesis
        unfolding ft_def
        using measurable_compose[OF p measurable_map_option_measure[OF measurable_fst]]
        by (intro measurable_If) auto
    qed
    have el: "(\<lambda>\<omega>. if \<omega> \<in> E1 then ft (Z \<omega>) else None) \<in> R \<rightarrow>\<^sub>M option_measure S"
    proof (rule F3[OF ftM])
      show "(\<lambda>\<omega>'. ft ((r, k'), \<omega>')) \<in> Q k' \<rightarrow>\<^sub>M option_measure S" if "k' \<in> space S" for r k'
        unfolding ft_def fst_conv snd_conv by (rule Qtraj[OF that])
      show "None \<in> space (option_measure S)" by (simp add: space_option_measure)
    qed
    have th: "(\<lambda>\<omega>. if ereal t \<le> SHP_time \<alpha> (k, \<omega>) () then map_option fst (SHP_process \<alpha> (k, \<omega>) t ()) else None)
        \<in> R \<rightarrow>\<^sub>M option_measure S"
      by (rule measurable_from_subalg[OF subRP traja])
    have st: "{\<omega> \<in> space R. ereal t < SHP_time \<alpha> (k, \<omega>) ()} \<in> sets R"
      using measurable_from_subalg[OF subRP Ta] by measurable
    have "(\<lambda>\<omega>. if ereal t < SHP_time \<alpha> (k, \<omega>) ()
        then (if ereal t \<le> SHP_time \<alpha> (k, \<omega>) () then map_option fst (SHP_process \<alpha> (k, \<omega>) t ()) else None)
        else (if \<omega> \<in> E1 then ft (Z \<omega>) else None)) \<in> R \<rightarrow>\<^sub>M option_measure S"
      by (rule measurable_If[OF th el st])
    then show ?thesis
      by (rule measurable_cong[THEN iffD1, rotated])
         (simp add: traj_seq_fresh Rsp E1_def ft_def Z_def s_def X1_def Y1_def)
  qed
  have c_sp: "\<forall>\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<longrightarrow> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> space M"
    using X1sp Y1sp Qsp by (auto simp: ends_seq_fresh end_seq_fresh E1_def X1_def Y1_def)
  have c_meas: "\<forall>B \<in> sets M. {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B} \<in> sets M"
  proof
    fix B assume B: "B \<in> sets M"
    have "{\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B} = {\<omega> \<in> E1. Z \<omega> \<in> HB B}"
      using endsBc E1sp by auto
    then show "{\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B} \<in> sets M"
      using ZD[OF HB_M[OF B]] by simp
  qed

  text \<open> Independence on the generators, then on the composite past. \<close>
  have key: "emeasure M (A \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D}) =
      (\<integral>\<^sup>+\<omega>. indicator (A \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` D) \<partial>M)"
    if A: "A \<in> sets P" and D: "D \<in> sets TM" for A D
  proof -
    have AM: "A \<in> sets M" using A setsP by blast
    have DTM: "D \<in> sets (TS \<Otimes>\<^sub>M M)" using D by (simp add: TM_def)
    have G: "indicator D \<in> borel_measurable (TS \<Otimes>\<^sub>M M)" using DTM by simp
    have "emeasure M (A \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D}) = (\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D}) \<omega> \<partial>M)"
      using AM ZD[OF D] by (simp add: sets.Int)
    also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A \<inter> E1) \<omega> * indicator D ((s \<omega>, X1 \<omega>), Y1 \<omega>) \<partial>M)"
      by (intro nn_integral_cong) (auto simp: indicator_def Z_def)
    also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A \<inter> E1) \<omega> * (\<integral>\<^sup>+\<omega>'. indicator D ((s \<omega>, X1 \<omega>), \<omega>') \<partial>M) \<partial>M)"
      by (rule restart_event[OF subP E1P sX1C sX1sp Y1sp Y1meas inda A G])
    also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` D) \<partial>M)"
    proof (intro nn_integral_cong)
      fix \<omega>
      have "(\<integral>\<^sup>+\<omega>'. indicator D ((s \<omega>, X1 \<omega>), \<omega>') \<partial>M) = (\<integral>\<^sup>+\<omega>'. indicator (Pair (s \<omega>, X1 \<omega>) -` D) \<omega>' \<partial>M)"
        by (simp add: indicator_def)
      also have "\<dots> = emeasure M (Pair (s \<omega>, X1 \<omega>) -` D)"
        using sets_Pair1[OF DTM] by simp
      finally show "indicator (A \<inter> E1) \<omega> * (\<integral>\<^sup>+\<omega>'. indicator D ((s \<omega>, X1 \<omega>), \<omega>') \<partial>M) =
          indicator (A \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` D)" by simp
    qed
    finally show ?thesis .
  qed
  have c_ind: "\<forall>A \<in> sets R. \<forall>B \<in> sets M.
      measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>}) * measure M B"
  proof (intro ballI)
    fix A B assume A: "A \<in> sets R" and B: "B \<in> sets M"
    show "measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>}) * measure M B"
    proof (rule indep_event_sigma[OF fM Gint GM Gsp])
      show "{\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B} \<in> sets M"
        using c_meas B by blast
      show "{\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>} \<in> sets M" using c_ends RM by blast
      show "A \<in> sigma_sets (space M) \<G>" using A RS by simp
    next
      fix A assume "A \<in> \<G>"
      then obtain A1 D where A: "A = A1 \<inter> {\<omega> \<in> space M. \<omega> \<in> E1 \<longrightarrow> Z \<omega> \<in> D}" and A1: "A1 \<in> sets P"
        and D: "D \<in> \<D>" unfolding \<G>_def by blast
      have DTM: "D \<in> sets TM" using D by (simp add: \<D>_def)
      have eqH: "A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B} =
          A1 \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D \<inter> HB B}"
        using endsBc E1sp by (auto simp: A)
      have eqE: "A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>} = A1 \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D \<inter> HE}"
        using endsc E1sp by (auto simp: A)
      have HE_TM: "HE \<in> sets TM" using HE_D by (simp add: \<D>_def)
      have pw: "emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HB B)) =
          emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE)) * emeasure M B" if "\<omega> \<in> E1" for \<omega>
      proof -
        have k': "X1 \<omega> \<in> space S" by (rule X1sp[OF that])
        define Ds where "Ds = {\<omega>' \<in> space M. ((s \<omega>, X1 \<omega>), \<omega>') \<in> D}"
        have Ds: "Ds \<in> sets (Q (X1 \<omega>))" using D k' unfolding \<D>_def Ds_def by blast
        have 1: "Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HB B) = Ds \<inter> {\<omega>' \<in> space M. ends \<beta> (X1 \<omega>) \<omega>' \<and> end_outcome \<beta> (X1 \<omega>) \<omega>' \<in> B}"
          using HB_sec[OF k', of "s \<omega>" B] by (auto simp: Ds_def)
        have 2: "Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE) = Ds \<inter> {\<omega>' \<in> space M. ends \<beta> (X1 \<omega>) \<omega>'}"
          using HE_sec[OF k', of "s \<omega>"] by (auto simp: Ds_def)
        show ?thesis
          unfolding 1 2 using Qind[OF k' Ds B]
          by (simp add: finite_measure.emeasure_eq_measure[OF fM] ennreal_mult)
      qed
      have "ennreal (measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B}))
          = emeasure M (A1 \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D \<inter> HB B})"
        unfolding eqH by (simp add: finite_measure.emeasure_eq_measure[OF fM])
      also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A1 \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HB B)) \<partial>M)"
        using key[OF A1] DTM HB_M[OF B] by blast
      also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A1 \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE)) * emeasure M B \<partial>M)"
      proof (intro nn_integral_cong)
        fix \<omega>
        show "indicator (A1 \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HB B)) =
            indicator (A1 \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE)) * emeasure M B"
          using pw[of \<omega>] by (cases "\<omega> \<in> A1 \<inter> E1") (simp_all add: mult.assoc)
      qed
      also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A1 \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE)) \<partial>M) * emeasure M B"
      proof (rule nn_integral_multc)
        have sfM: "sigma_finite_measure M" using fM by (rule finite_measure.axioms(1))
        have "D \<inter> HE \<in> sets (TS \<Otimes>\<^sub>M M)" using DTM HE_TM by (simp add: TM_def)
        from sigma_finite_measure.measurable_emeasure_Pair[OF sfM this]
        have gm: "(\<lambda>x. emeasure M (Pair x -` (D \<inter> HE))) \<in> borel_measurable TS" .
        have "A1 \<inter> E1 \<subseteq> E1" by blast
        from measurable_compose[OF measurable_restrict_mono[OF sX1M this] gm]
        have r: "(\<lambda>\<omega>. emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE))) \<in> borel_measurable (restrict_space M (A1 \<inter> E1))" .
        have A1E1: "{\<omega> \<in> space M. \<omega> \<in> A1 \<inter> E1} \<in> sets M"
          using A1 setsP E1M by (auto intro: sets.sets_Collect_conj)
        have "(\<lambda>\<omega>. if \<omega> \<in> A1 \<inter> E1 then emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE)) else 0) \<in> borel_measurable M"
          using r by (subst measurable_If_restrict_space_iff[OF A1E1]) (simp add: Int_def)
        then show "(\<lambda>\<omega>. indicator (A1 \<inter> E1) \<omega> * emeasure M (Pair (s \<omega>, X1 \<omega>) -` (D \<inter> HE))) \<in> borel_measurable M"
          by (rule measurable_cong[THEN iffD1, rotated]) (simp add: indicator_def)
      qed
      also have "\<dots> = emeasure M (A1 \<inter> {\<omega> \<in> E1. Z \<omega> \<in> D \<inter> HE}) * emeasure M B"
        using key[OF A1 sets.Int[OF DTM HE_TM]] by simp
      also have "\<dots> = ennreal (measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>}) * measure M B)"
        unfolding eqE by (simp add: finite_measure.emeasure_eq_measure[OF fM] ennreal_mult)
      finally show "measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<and> end_outcome (\<alpha> ;\<^sub>T \<beta>) k \<omega> \<in> B})
          = measure M (A \<inter> {\<omega> \<in> space M. ends (\<alpha> ;\<^sub>T \<beta>) k \<omega>}) * measure M B"
        by (subst (asm) ennreal_inj) auto
    qed
  qed
  have "fresh_end R (\<alpha> ;\<^sub>T \<beta>) k"
    unfolding fresh_end_def using subR c_ends c_time c_opt c_traj c_sp c_meas c_ind by blast
  then show ?thesis using PR by blast
qed

text \<open> Primitives. A draw: the past is the current draw. It ends at once in the state
  @{term k} and the outcome @{term "\<delta> \<omega>"}, which is independent of the current draw
  (@{thm [source] U_indep}) and has law @{term M} (@{thm [source] \<delta>_preserving}). The start
  state must lie in the space of @{term S}: the end state is the constant @{term k}, and a
  constant is measurable into @{term "option_measure S"} only if its value lies in that
  space. \<close>

lemma fresh_end_draw:
  assumes k: "k \<in> space S"
  shows "fresh_end (vimage_algebra (space M) U borel) draw k"
proof -
  define P where "P = vimage_algebra (space M) U borel"
  have M: "prob_space M" by unfold_locales
  have setsP: "sets P = {U -` A \<inter> space M |A. A \<in> sets borel}"
    unfolding P_def using measurable_space[OF U_measurable] by (intro sets_vimage_algebra2) auto
  have sub: "subalgebra M P"
    unfolding subalgebra_def setsP using measurable_sets[OF U_measurable]
    by (auto simp: P_def space_vimage_algebra)
  have ind: "measure M (A \<inter> {\<omega> \<in> space M. \<delta> \<omega> \<in> B}) = measure M (A \<inter> space M) * measure M B"
    if A: "A \<in> sets P" and B: "B \<in> sets M" for A B
  proof -
    have AM: "A \<inter> space M = A" using A by (auto simp: setsP)
    have "{\<omega> \<in> space M. \<delta> \<omega> \<in> B} = \<delta> -` B \<inter> space M" by auto
    moreover have "\<delta> -` B \<inter> space M \<in> sets (vimage_algebra (space M) \<delta> M)"
      using B by (rule in_vimage_algebra)
    moreover have "measure M (\<delta> -` B \<inter> space M) = measure M B"
    proof -
      have "measure M (\<delta> -` B \<inter> space M) = measure (distr M M \<delta>) B"
        using B \<delta>_measurable by (simp add: measure_distr)
      then show ?thesis by (simp add: \<delta>_preserving)
    qed
    ultimately show ?thesis
      using prob_space.indep_setD[OF M U_indep, of A "\<delta> -` B \<inter> space M"] A AM
      by (simp add: P_def)
  qed
  have proc: "SHP_process draw (k', \<omega>) t u = Some (k', \<delta> \<omega>)" for k' :: 's and \<omega> t u
    by (simp add: draw_def)
  have time: "SHP_time draw (k', \<omega>) u = 0" for k' :: 's and \<omega> u
    by (simp add: draw_def)
  have \<delta>sets: "{\<omega> \<in> space M. \<delta> \<omega> \<in> B} \<in> sets M" if "B \<in> sets M" for B
  proof -
    have "{\<omega> \<in> space M. \<delta> \<omega> \<in> B} = \<delta> -` B \<inter> space M" by auto
    then show ?thesis using measurable_sets[OF \<delta>_measurable that] by simp
  qed
  have trj: "(\<lambda>\<omega>. if ereal t \<le> 0 then map_option fst (Some (k, \<delta> \<omega>)) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    for t
    by (cases "ereal t \<le> 0") (simp_all add: k space_option_measure)
  show ?thesis
    unfolding P_def[symmetric] fresh_end_def ends_def end_state_def end_outcome_def proc time
    using sub ind k measurable_space[OF \<delta>_measurable] \<delta>sets trj
    by (auto simp: P_def space_vimage_algebra sets_vimage_algebra_space space_option_measure
        intro!: measurable_const)
qed

subsubsection \<open> Closure under tests, conditionals, powers and choice \<close>

text \<open> A test that reads only the state: the past is trivial, and the outcome is passed on
  unchanged. A test that reads the outcome is not fresh in general: whether it ends
  depends on the outcome it passes on. \<close>

lemma fresh_end_test:
  assumes k: "k \<in> space S"
  shows "fresh_end (sigma (space M) {}) (SHP_test_time (\<lambda>z. H (fst z))) k"
proof -
  define P0 where "P0 = sigma (space M) ({} :: 'a set set)"
  have Mp: "prob_space M" by unfold_locales
  have setsP0: "sets P0 = {{}, space M}" unfolding P0_def by (simp add: sigma_sets_empty_eq)
  have spP0: "space P0 = space M" unfolding P0_def by simp
  have sub: "subalgebra M P0" unfolding subalgebra_def using setsP0 spP0 by auto
  have proc: "SHP_process (SHP_test_time (\<lambda>z. H (fst z))) (k, \<omega>) t u = (if H k then Some (k, \<omega>) else None)" for \<omega> t u
    by (simp add: SHP_test_time_def)
  have time: "SHP_time (SHP_test_time (\<lambda>z. H (fst z))) (k, \<omega>) u = 0" for \<omega> u
    by (simp add: SHP_test_time_def)
  have one: "measure M (space M) = 1" using Mp by (rule prob_space.prob_space)
  have ind: "measure M (A \<inter> {\<omega> \<in> space M. H k \<and> \<omega> \<in> B}) = measure M (A \<inter> {\<omega> \<in> space M. H k}) * measure M B"
    if "A \<in> sets P0" "B \<in> sets M" for A B
  proof -
    have "B \<subseteq> space M" using that(2) by (rule sets.sets_into_space)
    then have "{\<omega> \<in> space M. \<omega> \<in> B} = B" by auto
    then show ?thesis using that one by (cases "H k") (auto simp: setsP0)
  qed
  have trj: "(\<lambda>\<omega>. if ereal t \<le> 0 then map_option fst (if H k then Some (k, \<omega>) else None) else None) \<in> P0 \<rightarrow>\<^sub>M option_measure S"
    for t
    by (cases "ereal t \<le> 0"; cases "H k") (simp_all add: k space_option_measure)
  show ?thesis
    unfolding P0_def[symmetric] fresh_end_def ends_def end_state_def end_outcome_def proc time
    using sub ind k trj
    by (cases "H k") (auto simp: setsP0 spP0 space_option_measure intro!: measurable_const)
qed

text \<open> A conditional. Its guard may read the outcome (probabilistic choice does), provided
  both pasts contain the guard. The past of the conditional consists of the events whose
  parts on and off the guard lie in the respective pasts. \<close>

lemma fresh_end_cond:
  assumes fa: "fresh_end P \<alpha> k" and fb: "fresh_end Q \<beta> k"
    and bP: "{\<omega> \<in> space M. b (k, \<omega>)} \<in> sets P" and bQ: "{\<omega> \<in> space M. b (k, \<omega>)} \<in> sets Q"
  shows "\<exists>R. fresh_end R (SHP_cond_time b \<alpha> \<beta>) k"
proof -
  have Mp: "prob_space M" by unfold_locales
  then have fM: "finite_measure M" by (rule prob_space.finite_measure)
  define Bs where "Bs = {\<omega> \<in> space M. b (k, \<omega>)}"
  define \<A> where "\<A> = {A \<inter> Bs | A. A \<in> sets P} \<union> {A - Bs | A. A \<in> sets Q}"
  define R where "R = sigma (space M) \<A>"
  have subP: "subalgebra M P" and subQ: "subalgebra M Q"
    using fa fb by (simp_all add: fresh_end_def)
  have spP: "space P = space M" and setsP: "sets P \<subseteq> sets M"
    using subP by (auto simp: subalgebra_def)
  have spQ: "space Q = space M" and setsQ: "sets Q \<subseteq> sets M"
    using subQ by (auto simp: subalgebra_def)
  have BsP: "Bs \<in> sets P" and BsQ: "Bs \<in> sets Q" using bP bQ by (simp_all add: Bs_def)
  have BsM: "Bs \<in> sets M" using BsP setsP by blast
  have Bsp: "Bs \<subseteq> space M" by (auto simp: Bs_def)
  have AM: "\<A> \<subseteq> sets M" unfolding \<A>_def using setsP setsQ BsM by auto
  have AP: "\<A> \<subseteq> Pow (space M)" using AM sets.sets_into_space by blast
  have RS: "sets R = sigma_sets (space M) \<A>" unfolding R_def using AP by (intro sets_measure_of) auto
  have Rsp: "space R = space M" unfolding R_def using AP by (intro space_measure_of) auto
  have subR: "subalgebra M R"
    unfolding subalgebra_def using RS Rsp sets.sigma_sets_subset[OF AM] by simp
  have split: "A \<inter> Bs \<in> sets P \<and> A - Bs \<in> sets Q" if "A \<in> sigma_sets (space M) \<A>" for A
    using that
  proof induction
    case (Basic a)
    then show ?case unfolding \<A>_def using BsP BsQ by (auto simp: Int_absorb2 Diff_Int_distrib2 Int_Diff)
  next
    case Empty
    then show ?case by simp
  next
    case (Compl a)
    have "(space M - a) \<inter> Bs = Bs - (a \<inter> Bs)" using Bsp by blast
    moreover have "space M - a - Bs = (space M - Bs) - (a - Bs)" by blast
    moreover have "space M - Bs \<in> sets Q" using BsQ spQ by (metis sets.compl_sets)
    ultimately show ?case using Compl BsP by auto
  next
    case (Union a)
    have "(\<Union>i. a i) \<inter> Bs = (\<Union>i. a i \<inter> Bs)" "(\<Union>i. a i) - Bs = (\<Union>i. a i - Bs)" by blast+
    moreover have "(\<Union>i. a i \<inter> Bs) \<in> sets P"
      by (rule sets.countable_UN) (use Union.IH in auto)
    moreover have "(\<Union>i. a i - Bs) \<in> sets Q"
      by (rule sets.countable_UN) (use Union.IH in auto)
    ultimately show ?case by simp
  qed
  have AR: "A \<in> sets R" if "A \<in> \<A>" for A using that RS by auto
  have AR1: "A \<inter> Bs \<in> sets R" if "A \<in> sets P" for A
    by (rule AR) (use that in \<open>auto simp: \<A>_def\<close>)
  have AR2: "A - Bs \<in> sets R" if "A \<in> sets Q" for A
    by (rule AR) (use that in \<open>auto simp: \<A>_def\<close>)
  have meas: "(\<lambda>\<omega>. if b (k, \<omega>) then f \<omega> else g \<omega>) \<in> R \<rightarrow>\<^sub>M K"
    if f: "f \<in> P \<rightarrow>\<^sub>M K" and g: "g \<in> Q \<rightarrow>\<^sub>M K" for f g :: "'a \<Rightarrow> 'c" and K
  proof (rule measurableI)
    show "(if b (k, \<omega>) then f \<omega> else g \<omega>) \<in> space K" if "\<omega> \<in> space R" for \<omega>
      using that measurable_space[OF f] measurable_space[OF g] by (auto simp: Rsp spP spQ)
    fix X assume X: "X \<in> sets K"
    have "(\<lambda>\<omega>. if b (k, \<omega>) then f \<omega> else g \<omega>) -` X \<inter> space R =
        (f -` X \<inter> space P) \<inter> Bs \<union> ((g -` X \<inter> space Q) - Bs)"
      by (auto simp: Rsp spP spQ Bs_def split: if_splits)
    moreover have "(f -` X \<inter> space P) \<inter> Bs \<in> sets R"
      by (rule AR1[OF measurable_sets[OF f X]])
    moreover have "(g -` X \<inter> space Q) - Bs \<in> sets R"
      by (rule AR2[OF measurable_sets[OF g X]])
    ultimately show "(\<lambda>\<omega>. if b (k, \<omega>) then f \<omega> else g \<omega>) -` X \<inter> space R \<in> sets R" by auto
  qed
  have proc: "SHP_process (SHP_cond_time b \<alpha> \<beta>) (k, \<omega>) t u =
      (if b (k, \<omega>) then SHP_process \<alpha> (k, \<omega>) t u else SHP_process \<beta> (k, \<omega>) t u)" for \<omega> t u
    by (simp add: SHP_process.rep_eq SHP_cond_time.rep_eq)
  have time: "SHP_time (SHP_cond_time b \<alpha> \<beta>) (k, \<omega>) u =
      (if b (k, \<omega>) then SHP_time \<alpha> (k, \<omega>) u else SHP_time \<beta> (k, \<omega>) u)" for \<omega> u
    by (simp add: SHP_time.rep_eq SHP_cond_time.rep_eq)
  define c where "c = SHP_cond_time b \<alpha> \<beta>"
  have ends: "ends c k \<omega> = (if b (k, \<omega>) then ends \<alpha> k \<omega> else ends \<beta> k \<omega>)"
    and es: "end_state c k \<omega> = (if b (k, \<omega>) then end_state \<alpha> k \<omega> else end_state \<beta> k \<omega>)"
    and eo: "end_outcome c k \<omega> = (if b (k, \<omega>) then end_outcome \<alpha> k \<omega> else end_outcome \<beta> k \<omega>)" for \<omega>
    by (simp_all add: c_def ends_def end_state_def end_outcome_def proc time)
  have c_ends: "{\<omega> \<in> space M. ends c k \<omega>} \<in> sets R"
  proof -
    have "{\<omega> \<in> space M. ends c k \<omega>} = {\<omega> \<in> space M. ends \<alpha> k \<omega>} \<inter> Bs \<union> ({\<omega> \<in> space M. ends \<beta> k \<omega>} - Bs)"
      by (auto simp: ends Bs_def)
    moreover have "{\<omega> \<in> space M. ends \<alpha> k \<omega>} \<inter> Bs \<in> sets R" "{\<omega> \<in> space M. ends \<beta> k \<omega>} - Bs \<in> sets R"
      using fa fb by (auto intro!: AR1 AR2 simp: fresh_end_def)
    ultimately show ?thesis by auto
  qed
  have c_time: "(\<lambda>\<omega>. SHP_time c (k, \<omega>) ()) \<in> borel_measurable R"
    unfolding c_def time using fa fb by (intro meas) (simp_all add: fresh_end_def)
  have c_opt: "(\<lambda>\<omega>. if ends c k \<omega> then Some (end_state c k \<omega>) else None) \<in> R \<rightarrow>\<^sub>M option_measure S"
  proof -
    have "(\<lambda>\<omega>. if b (k, \<omega>) then (if ends \<alpha> k \<omega> then Some (end_state \<alpha> k \<omega>) else None)
        else (if ends \<beta> k \<omega> then Some (end_state \<beta> k \<omega>) else None)) \<in> R \<rightarrow>\<^sub>M option_measure S"
      using fa fb by (intro meas) (simp_all add: fresh_end_def)
    then show ?thesis by (rule measurable_cong[THEN iffD1, rotated]) (simp add: ends es)
  qed
  have c_traj: "(\<lambda>\<omega>. if ereal t \<le> SHP_time c (k, \<omega>) () then map_option fst (SHP_process c (k, \<omega>) t ()) else None)
      \<in> R \<rightarrow>\<^sub>M option_measure S" for t
  proof -
    have "(\<lambda>\<omega>. if b (k, \<omega>) then (if ereal t \<le> SHP_time \<alpha> (k, \<omega>) () then map_option fst (SHP_process \<alpha> (k, \<omega>) t ()) else None)
        else (if ereal t \<le> SHP_time \<beta> (k, \<omega>) () then map_option fst (SHP_process \<beta> (k, \<omega>) t ()) else None))
        \<in> R \<rightarrow>\<^sub>M option_measure S"
      using fa fb by (intro meas) (simp_all add: fresh_end_def)
    then show ?thesis by (rule measurable_cong[THEN iffD1, rotated]) (simp add: c_def proc time)
  qed
  have c_sp: "\<forall>\<omega> \<in> space M. ends c k \<omega> \<longrightarrow> end_outcome c k \<omega> \<in> space M"
    using fa fb by (simp add: ends eo fresh_end_def)
  have Ha: "{\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B} \<in> sets M"
    and Hb: "{\<omega> \<in> space M. ends \<beta> k \<omega> \<and> end_outcome \<beta> k \<omega> \<in> B} \<in> sets M" if "B \<in> sets M" for B
    using fa fb that by (simp_all add: fresh_end_def)
  have Ea: "{\<omega> \<in> space M. ends \<alpha> k \<omega>} \<in> sets M" and Eb: "{\<omega> \<in> space M. ends \<beta> k \<omega>} \<in> sets M"
    using fa fb setsP setsQ by (auto simp: fresh_end_def)
  have Hc: "{\<omega> \<in> space M. ends c k \<omega> \<and> end_outcome c k \<omega> \<in> B} =
      {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B} \<inter> Bs \<union>
      ({\<omega> \<in> space M. ends \<beta> k \<omega> \<and> end_outcome \<beta> k \<omega> \<in> B} - Bs)" for B
    by (auto simp: ends eo Bs_def)
  have Ec: "{\<omega> \<in> space M. ends c k \<omega>} = {\<omega> \<in> space M. ends \<alpha> k \<omega>} \<inter> Bs \<union> ({\<omega> \<in> space M. ends \<beta> k \<omega>} - Bs)"
    by (auto simp: ends Bs_def)
  have c_meas: "\<forall>B \<in> sets M. {\<omega> \<in> space M. ends c k \<omega> \<and> end_outcome c k \<omega> \<in> B} \<in> sets M"
    unfolding Hc using Ha Hb BsM by auto
  have c_ind: "\<forall>A \<in> sets R. \<forall>B \<in> sets M.
      measure M (A \<inter> {\<omega> \<in> space M. ends c k \<omega> \<and> end_outcome c k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends c k \<omega>}) * measure M B"
  proof (intro ballI)
    fix A B assume A: "A \<in> sets R" and B: "B \<in> sets M"
    have AM: "A \<in> sets M" using A subR by (auto simp: subalgebra_def)
    have AP: "A \<inter> Bs \<in> sets P" and AQ: "A - Bs \<in> sets Q" using split A RS by auto
    have ia: "measure M ((A \<inter> Bs) \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B})
        = measure M ((A \<inter> Bs) \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega>}) * measure M B"
      using fa AP B by (simp add: fresh_end_def)
    have ib: "measure M ((A - Bs) \<inter> {\<omega> \<in> space M. ends \<beta> k \<omega> \<and> end_outcome \<beta> k \<omega> \<in> B})
        = measure M ((A - Bs) \<inter> {\<omega> \<in> space M. ends \<beta> k \<omega>}) * measure M B"
      using fa fb AQ B by (simp add: fresh_end_def)
    have "A \<inter> {\<omega> \<in> space M. ends c k \<omega> \<and> end_outcome c k \<omega> \<in> B} =
        (A \<inter> Bs) \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B} \<union>
        (A - Bs) \<inter> {\<omega> \<in> space M. ends \<beta> k \<omega> \<and> end_outcome \<beta> k \<omega> \<in> B}"
      unfolding Hc by blast
    note eq1 = this
    have 1: "measure M (A \<inter> {\<omega> \<in> space M. ends c k \<omega> \<and> end_outcome c k \<omega> \<in> B}) =
        measure M ((A \<inter> Bs) \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> end_outcome \<alpha> k \<omega> \<in> B}) +
        measure M ((A - Bs) \<inter> {\<omega> \<in> space M. ends \<beta> k \<omega> \<and> end_outcome \<beta> k \<omega> \<in> B})"
      unfolding eq1 by (rule finite_measure.finite_measure_Union[OF fM])
        (use AM BsM Ha[OF B] Hb[OF B] in \<open>auto intro!: sets.Int sets.Diff\<close>)
    have "A \<inter> {\<omega> \<in> space M. ends c k \<omega>} =
        (A \<inter> Bs) \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega>} \<union> (A - Bs) \<inter> {\<omega> \<in> space M. ends \<beta> k \<omega>}"
      unfolding Ec by blast
    note eq2 = this
    have 2: "measure M (A \<inter> {\<omega> \<in> space M. ends c k \<omega>}) =
        measure M ((A \<inter> Bs) \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega>}) + measure M ((A - Bs) \<inter> {\<omega> \<in> space M. ends \<beta> k \<omega>})"
      unfolding eq2 by (rule finite_measure.finite_measure_Union[OF fM])
        (use AM BsM Ea Eb in \<open>auto intro!: sets.Int sets.Diff\<close>)
    show "measure M (A \<inter> {\<omega> \<in> space M. ends c k \<omega> \<and> end_outcome c k \<omega> \<in> B})
        = measure M (A \<inter> {\<omega> \<in> space M. ends c k \<omega>}) * measure M B"
      unfolding 1 2 ia ib by (simp add: distrib_right)
  qed
  have "fresh_end R c k"
    unfolding fresh_end_def using subR c_ends c_time c_opt c_traj c_sp c_meas c_ind by blast
  then show ?thesis unfolding c_def ..
qed

text \<open> Powers: a jointly measurable program that is fresh from every state has fresh
  powers. \<close>

lemma fresh_end_pow:
  assumes fa: "\<And>k. k \<in> space S \<Longrightarrow> \<exists>P. fresh_end P \<alpha> k" and ma: "fresh_meas \<alpha>"
  shows "k \<in> space S \<Longrightarrow> \<exists>P. fresh_end P (SHP_pow_time n \<alpha>) k"
proof (induction n arbitrary: k)
  case 0
  have "fresh_end (sigma (space M) {}) (SHP_test_time (\<lambda>z. (\<lambda>_. True) (fst z))) k"
    by (rule fresh_end_test[OF 0])
  then show ?case by auto
next
  case (Suc n)
  obtain P where P: "fresh_end P \<alpha> k" using fa[OF Suc.prems] by blast
  define Q where "Q k' = (SOME P. fresh_end P (SHP_pow_time n \<alpha>) k')" for k'
  have "fresh_end (Q k') (SHP_pow_time n \<alpha>) k'" if "k' \<in> space S" for k'
    using Suc.IH[OF that] unfolding Q_def by (rule someI_ex)
  from fresh_end_seq[OF P this fresh_meas_pow[OF ma]] show ?case by auto
qed

text \<open> Probabilistic choice: the guard reads the current draw, which lies in the past of
  the draw that starts each branch. \<close>

lemma fresh_end_foplus:
  assumes fa: "\<And>k'. k' \<in> space S \<Longrightarrow> \<exists>P. fresh_end P \<alpha> k'" and ma: "fresh_meas \<alpha>"
    and fb: "\<And>k'. k' \<in> space S \<Longrightarrow> \<exists>P. fresh_end P \<beta> k'" and mb: "fresh_meas \<beta>"
    and k: "k \<in> space S"
  shows "\<exists>R. fresh_end R (foplus p \<alpha> \<beta>) k"
proof -
  define PU where "PU = vimage_algebra (space M) U borel"
  have "U -` {..p} \<inter> space M \<in> sets PU"
    unfolding PU_def by (rule in_vimage_algebra) simp
  moreover have "U -` {..p} \<inter> space M = {\<omega> \<in> space M. U \<omega> \<le> p}" by auto
  ultimately have Bs: "{\<omega> \<in> space M. U \<omega> \<le> p} \<in> sets PU" by simp
  define Qa where "Qa k' = (SOME P. fresh_end P \<alpha> k')" for k'
  define Qb where "Qb k' = (SOME P. fresh_end P \<beta> k')" for k'
  have Qa: "fresh_end (Qa k') \<alpha> k'" if "k' \<in> space S" for k'
    using fa[OF that] unfolding Qa_def by (rule someI_ex)
  have Qb: "fresh_end (Qb k') \<beta> k'" if "k' \<in> space S" for k'
    using fb[OF that] unfolding Qb_def by (rule someI_ex)
  obtain Ra where Ra: "fresh_end Ra (draw ;\<^sub>T \<alpha>) k" "sets PU \<subseteq> sets Ra"
    using fresh_end_seq[OF fresh_end_draw[OF k, folded PU_def] Qa ma] by blast
  obtain Rb where Rb: "fresh_end Rb (draw ;\<^sub>T \<beta>) k" "sets PU \<subseteq> sets Rb"
    using fresh_end_seq[OF fresh_end_draw[OF k, folded PU_def] Qb mb] by blast
  show ?thesis
    unfolding foplus_def
    by (rule fresh_end_cond[OF Ra(1) Rb(1)]) (use Bs Ra(2) Rb(2) in auto)
qed

text \<open> Iteration. With the previous end point of @{const SHP_star_time} (the least power attaining the
  final stop time) fresh ends were not preserved (SOUNDNESS.md, entry 20). Now that the loop ends
  where its body blocks (entry 21), @{text fresh_end_star} in @{text SHP_Time_Iteration} proves the
  fresh end of a loop whose body is fresh, jointly measurable, and blocks by state. \<close>

text \<open> The shift is independent of the augmented past as well: null sets are independent
  of everything. \<close>

lemma \<theta>_indep_augment:
  assumes s: "0 \<le> s"
  shows "prob_space.indep_set M (sets (ito_augment M F s)) (sets (vimage_algebra (space M) (\<theta> s) M))"
proof -
  have FM: "sets (F s) \<subseteq> sets M" using subalgebra_F[of s] by (simp add: subalgebra_def)
  have st: "Int_stable (sets (F s))" by (rule sets.Int_stable)
  have V: "sigma_algebra (space M) (sets (vimage_algebra (space M) (\<theta> s) M))"
    using sets.sigma_algebra_axioms[of "vimage_algebra (space M) (\<theta> s) M"] by simp
  show ?thesis
    using prob_space.indep_set_null_augment[OF sdl_prob_space \<theta>_indep_past[OF s] FM st V] by (simp add: sets_ito_augment)
qed

subsubsection \<open> Fresh ends are stable under null changes of the program \<close>

text \<open> If two programs agree from @{term k} outside a null set (stop time and trajectory),
  and the new one is measurable in time and outcome from @{term k}, then a fresh end of the
  clocked old program whose past contains the null sets is also one of the clocked new
  program. \<close>

lemma fresh_end_clocked_null:
  assumes fe: "fresh_end P (clocked \<theta> \<alpha>) k" and nP: "null_sets M \<subseteq> sets P"
    and ae: "AE \<omega> in M. SHP_time \<beta> k \<omega> = SHP_time \<alpha> k \<omega> \<and> (\<forall>t. SHP_process \<beta> k t \<omega> = SHP_process \<alpha> k t \<omega>)"
    and Tm: "SHP_time \<beta> k \<in> borel_measurable M"
    and Pm: "(\<lambda>(t, \<omega>). SHP_process \<beta> k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
  shows "fresh_end P (clocked \<theta> \<beta>) k"
proof -
  let ?a = "clocked \<theta> \<alpha>" and ?b = "clocked \<theta> \<beta>"
  obtain N where N: "N \<in> null_sets M" and eqN: "\<And>\<omega>. \<omega> \<in> space M - N \<Longrightarrow>
      SHP_time \<beta> k \<omega> = SHP_time \<alpha> k \<omega> \<and> (\<forall>t. SHP_process \<beta> k t \<omega> = SHP_process \<alpha> k t \<omega>)"
    using AE_E3[OF ae] by blast
  have sub: "subalgebra M P" and endsA: "{\<omega> \<in> space M. ends ?a k \<omega>} \<in> sets P"
    and timeA: "(\<lambda>\<omega>. SHP_time ?a (k, \<omega>) ()) \<in> borel_measurable P"
    and endA: "(\<lambda>\<omega>. if ends ?a k \<omega> then Some (end_state ?a k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    and trajA: "\<And>t. (\<lambda>\<omega>. if ereal t \<le> SHP_time ?a (k, \<omega>) () then map_option fst (SHP_process ?a (k, \<omega>) t ())
             else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    and setsA: "\<And>B. B \<in> sets M \<Longrightarrow> {\<omega> \<in> space M. ends ?a k \<omega> \<and> end_outcome ?a k \<omega> \<in> B} \<in> sets M"
    and indA: "\<And>A B. A \<in> sets P \<Longrightarrow> B \<in> sets M \<Longrightarrow>
      measure M (A \<inter> {\<omega> \<in> space M. ends ?a k \<omega> \<and> end_outcome ?a k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends ?a k \<omega>}) * measure M B"
    using fe unfolding fresh_end_def by (elim conjE; blast)+
  have spP: "space P = space M" and PM: "sets P \<subseteq> sets M" using sub by (simp_all add: subalgebra_def)
  define rT where "rT \<omega> = real_of_ereal (SHP_time \<beta> k \<omega>)" for \<omega>
  have ends_b: "ends ?b k \<omega> \<longleftrightarrow> SHP_time \<beta> k \<omega> \<noteq> \<infinity> \<and> SHP_process \<beta> k (rT \<omega>) \<omega> \<noteq> None" for \<omega>
    by (simp add: ends_def rT_def SHP_process_clocked)
  have es_b: "Some (end_state ?b k \<omega>) = SHP_process \<beta> k (rT \<omega>) \<omega>" if "ends ?b k \<omega>" for \<omega>
    using that by (auto simp: ends_b end_state_def SHP_process_clocked rT_def)
  have eo_b: "end_outcome ?b k \<omega> = \<theta> (rT \<omega>) \<omega>" if "ends ?b k \<omega>" for \<omega>
    using that by (auto simp: ends_b end_outcome_def SHP_process_clocked rT_def)
  have agree: "(ends ?b k \<omega> \<longleftrightarrow> ends ?a k \<omega>) \<and> end_state ?b k \<omega> = end_state ?a k \<omega> \<and>
      end_outcome ?b k \<omega> = end_outcome ?a k \<omega> \<and> SHP_time ?b (k, \<omega>) () = SHP_time ?a (k, \<omega>) () \<and>
      (\<forall>t. SHP_process ?b (k, \<omega>) t () = SHP_process ?a (k, \<omega>) t ())" if "\<omega> \<in> space M - N" for \<omega>
    using eqN[OF that] by (simp add: ends_def end_state_def end_outcome_def SHP_process_clocked)
  text \<open> The new program, measurably in the outcome. \<close>
  have Tm' [measurable]: "SHP_time \<beta> k \<in> borel_measurable M" by (rule Tm)
  have rTm [measurable]: "rT \<in> borel_measurable M" unfolding rT_def[abs_def] by measurable
  have pair: "(\<lambda>\<omega>. (rT \<omega>, \<omega>)) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M" by measurable
  have Pend: "(\<lambda>\<omega>. SHP_process \<beta> k (rT \<omega>) \<omega>) \<in> M \<rightarrow>\<^sub>M option_measure S"
    using measurable_compose[OF pair Pm] by simp
  have Pt: "(\<lambda>\<omega>. SHP_process \<beta> k t \<omega>) \<in> M \<rightarrow>\<^sub>M option_measure S" for t
    using measurable_compose[OF _ Pm, of "\<lambda>\<omega>. (t, \<omega>)" M] by simp
  have nN [measurable]: "Measurable.pred M (\<lambda>\<omega>. SHP_process \<beta> k (rT \<omega>) \<omega> \<noteq> None)"
  proof -
    have "(\<lambda>\<omega>. case SHP_process \<beta> k (rT \<omega>) \<omega> of None \<Rightarrow> False | Some v \<Rightarrow> True) \<in> M \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_case_option_measure[OF Pend]) auto
    moreover have "(case z of None \<Rightarrow> False | Some v \<Rightarrow> True) \<longleftrightarrow> z \<noteq> None" for z :: "'s option"
      by (cases z) auto
    ultimately show ?thesis by simp
  qed
  have endsM [measurable]: "Measurable.pred M (\<lambda>\<omega>. ends ?b k \<omega>)"
    unfolding ends_b by measurable
  have endbM: "(\<lambda>\<omega>. if ends ?b k \<omega> then Some (end_state ?b k \<omega>) else None) \<in> M \<rightarrow>\<^sub>M option_measure S"
  proof -
    have "(\<lambda>\<omega>. if ends ?b k \<omega> then SHP_process \<beta> k (rT \<omega>) \<omega> else None) \<in> M \<rightarrow>\<^sub>M option_measure S"
      by (intro measurable_If Pend measurable_None_option_measure) (use endsM in \<open>simp add: pred_def\<close>)
    moreover have "(\<lambda>\<omega>. if ends ?b k \<omega> then Some (end_state ?b k \<omega>) else None) =
        (\<lambda>\<omega>. if ends ?b k \<omega> then SHP_process \<beta> k (rT \<omega>) \<omega> else None)"
      by (auto simp: fun_eq_iff es_b)
    ultimately show ?thesis by simp
  qed
  have trajbM: "(\<lambda>\<omega>. if ereal t \<le> SHP_time ?b (k, \<omega>) () then map_option fst (SHP_process ?b (k, \<omega>) t ())
             else None) \<in> M \<rightarrow>\<^sub>M option_measure S" for t
  proof -
    have "Measurable.pred M (\<lambda>\<omega>. ereal t \<le> SHP_time \<beta> k \<omega>)" by measurable
    then have "(\<lambda>\<omega>. if ereal t \<le> SHP_time \<beta> k \<omega> then SHP_process \<beta> k t \<omega> else None) \<in> M \<rightarrow>\<^sub>M option_measure S"
      by (intro measurable_If Pt measurable_None_option_measure) (simp add: pred_def)
    moreover have E: "map_option fst (SHP_process ?b (k, \<omega>) t ()) = SHP_process \<beta> k t \<omega>" for \<omega>
      by (cases "SHP_process \<beta> k t \<omega>") (simp_all add: SHP_process_clocked)
    ultimately show ?thesis by (simp only: E SHP_time_clocked)
  qed
  have eobM: "(\<lambda>\<omega>. \<theta> (rT \<omega>) \<omega>) \<in> M \<rightarrow>\<^sub>M M"
    using measurable_compose[OF pair \<theta>_measurable] by simp
  text \<open> The clauses of @{const fresh_end}. \<close>
  have endsB: "{\<omega> \<in> space M. ends ?b k \<omega>} \<in> sets P"
  proof -
    have a: "Measurable.pred P (\<lambda>\<omega>. ends ?a k \<omega>)" using endsA spP by (simp add: pred_def)
    have "Measurable.pred P (\<lambda>\<omega>. ends ?b k \<omega>)"
      by (rule measurable_null_transfer[OF sub nP a endsM N]) (use agree in blast)
    then show ?thesis using spP by (simp add: pred_def)
  qed
  have timeB: "(\<lambda>\<omega>. SHP_time ?b (k, \<omega>) ()) \<in> borel_measurable P"
    by (rule measurable_null_transfer[OF sub nP timeA _ N]) (use agree in auto)
  have endB: "(\<lambda>\<omega>. if ends ?b k \<omega> then Some (end_state ?b k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_null_transfer[OF sub nP endA endbM N]) (use agree in auto)
  have trajB: "(\<lambda>\<omega>. if ereal t \<le> SHP_time ?b (k, \<omega>) () then map_option fst (SHP_process ?b (k, \<omega>) t ())
             else None) \<in> P \<rightarrow>\<^sub>M option_measure S" for t
    by (rule measurable_null_transfer[OF sub nP trajA trajbM N]) (use agree in auto)
  have spB: "\<forall>\<omega>\<in>space M. ends ?b k \<omega> \<longrightarrow> end_outcome ?b k \<omega> \<in> space M"
    using measurable_space[OF eobM] eo_b by auto
  have EB: "{\<omega> \<in> space M. ends ?b k \<omega> \<and> end_outcome ?b k \<omega> \<in> B} =
      {\<omega> \<in> space M. ends ?b k \<omega>} \<inter> ((\<lambda>\<omega>. \<theta> (rT \<omega>) \<omega>) -` B \<inter> space M)" for B
    using eo_b by auto
  have setsB: "{\<omega> \<in> space M. ends ?b k \<omega> \<and> end_outcome ?b k \<omega> \<in> B} \<in> sets M" if B: "B \<in> sets M" for B
  proof -
    have e1: "{\<omega> \<in> space M. ends ?b k \<omega>} \<in> sets M" using endsM by (simp add: pred_def)
    show ?thesis unfolding EB by (rule sets.Int[OF e1 measurable_sets[OF eobM B]])
  qed
  have AEN: "AE \<omega> in M. \<omega> \<in> space M - N"
    using AE_not_in[OF N] by (rule AE_mp) (rule AE_I2, simp)
  have AEag: "AE \<omega> in M. (ends ?b k \<omega> \<longleftrightarrow> ends ?a k \<omega>) \<and> end_outcome ?b k \<omega> = end_outcome ?a k \<omega>"
    using AEN by eventually_elim (use agree in blast)
  have indB: "measure M (A \<inter> {\<omega> \<in> space M. ends ?b k \<omega> \<and> end_outcome ?b k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends ?b k \<omega>}) * measure M B"
    if A: "A \<in> sets P" and B: "B \<in> sets M" for A B
  proof -
    have AM: "A \<in> sets M" using A PM by blast
    have "measure M (A \<inter> {\<omega> \<in> space M. ends ?b k \<omega> \<and> end_outcome ?b k \<omega> \<in> B}) =
        measure M (A \<inter> {\<omega> \<in> space M. ends ?a k \<omega> \<and> end_outcome ?a k \<omega> \<in> B})"
      by (rule measure_eq_AE[OF _ sets.Int[OF AM setsB[OF B]] sets.Int[OF AM setsA[OF B]]])
        (use AEag in \<open>eventually_elim, auto\<close>)
    moreover have "measure M (A \<inter> {\<omega> \<in> space M. ends ?b k \<omega>}) = measure M (A \<inter> {\<omega> \<in> space M. ends ?a k \<omega>})"
      by (rule measure_eq_AE[OF _ sets.Int[OF AM PM[THEN subsetD, OF endsB]] sets.Int[OF AM PM[THEN subsetD, OF endsA]]])
        (use AEag in \<open>eventually_elim, auto\<close>)
    ultimately show ?thesis using indA[OF A B] by simp
  qed
  show ?thesis
    unfolding fresh_end_def using sub endsB timeB endB trajB spB setsB indB by blast
qed

end

context sdl_fresh_base
begin

subsubsection \<open> The lifetime of a continuous run as a fresh end \<close>

lemma fresh_end_clocked_run_drv:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space" and \<tau> :: "'a \<Rightarrow> ennreal" and u :: "'v \<Rightarrow> 's"
    and V :: "(real, 'a, real) stochastic_process"
  assumes V: "relative_brownian_motion V (ito_augment M F)" "proc_source V = M"
    and st: "ito_stopping_time M (ito_augment M F) \<tau>"
    and pr: "progressive_process M (ito_augment M F) 0 Y"
    and pos: "\<And>\<omega>. 0 < \<tau> \<omega>"
    and cont: "\<And>\<omega>. continuous_on {t. 0 \<le> t \<and> ennreal t < \<tau> \<omega>} (\<lambda>t. Y t \<omega>)"
    and um: "u \<in> borel \<rightarrow>\<^sub>M S"
    and time_run: "\<And>\<omega>. SHP_time \<beta> k \<omega> = enn2ereal (\<tau> \<omega>)"
    and proc_run: "\<And>\<omega> t. SHP_process \<beta> k t \<omega> = (if sde_reach_md Y \<tau> t \<omega> then Some (u (Y t \<omega>)) else None)"
  shows "fresh_end (ito_pre_sigma M (ito_augment M F) \<tau>) (clocked \<theta> \<beta>) k"
proof -
  let ?\<alpha> = "clocked \<theta> \<beta>" and ?F = "ito_augment M F"
  interpret A: relative_brownian_motion V ?F rewrites "proc_source V = M" by (rule V)+
  interpret SM: ito_strong_markov V ?F \<tau>
    by (intro ito_strong_markov.intro A.relative_brownian_motion_axioms ito_strong_markov_axioms.intro)
       (use A.ito_stopping_time_optional[OF st] V(2) in simp)
  obtain \<F> :: "('a \<Rightarrow> real) set" where FF: "(\<forall>f\<in>\<F>. f \<in> borel_measurable M) \<and>
        sets M \<subseteq> sigma_sets (space M) {f -` V \<inter> space M | f V. f \<in> \<F> \<and> V \<in> sets borel} \<and>
        (\<forall>f\<in>\<F>. \<forall>\<omega>\<in>space M. \<forall>t\<ge>0. continuous (at_right t) (\<lambda>s. f (\<theta> s \<omega>)))"
    using \<theta>_generated by (elim exE)
  have Fm: "\<And>f. f \<in> \<F> \<Longrightarrow> f \<in> borel_measurable M"
    and gen: "sets M \<subseteq> sigma_sets (space M) {f -` V \<inter> space M | f V. f \<in> \<F> \<and> V \<in> sets borel}"
    and rc: "\<And>f w t. f \<in> \<F> \<Longrightarrow> w \<in> space M \<Longrightarrow> 0 \<le> t \<Longrightarrow> continuous (at_right t) (\<lambda>s. f (\<theta> s w))"
    using FF by simp_all
  define P where "P = ito_pre_sigma M ?F \<tau>"
  text \<open> The run, pathwise. \<close>
  have time: "SHP_time ?\<alpha> (k, \<omega>) () = enn2ereal (\<tau> \<omega>)" for \<omega>
    by (simp add: time_run)
  have proc: "SHP_process ?\<alpha> (k, \<omega>) t () =
      (if sde_reach_md Y \<tau> t \<omega> then Some (u (Y t \<omega>), \<theta> t \<omega>) else None)" for \<omega> t
    by (simp add: SHP_process_clocked proc_run)
  have r2e: "real_of_ereal (enn2ereal z) = enn2real z" for z by (rule real_of_ereal_enn2ereal)
  have ends_eq: "ends ?\<alpha> k \<omega> \<longleftrightarrow> \<tau> \<omega> \<noteq> top \<and> sde_reach_md Y \<tau> (enn2real (\<tau> \<omega>)) \<omega>" for \<omega>
    by (simp add: ends_def time time_run proc r2e)
  have end_state_eq: "end_state ?\<alpha> k \<omega> = u (Y (enn2real (\<tau> \<omega>)) \<omega>)"
    and end_outcome_eq: "end_outcome ?\<alpha> k \<omega> = \<theta> (enn2real (\<tau> \<omega>)) \<omega>"
    if "ends ?\<alpha> k \<omega>" for \<omega>
    using that by (simp_all add: ends_eq end_state_def end_outcome_def time time_run proc r2e)
  text \<open> Reaching the exit time, read off the path stopped at time t. \<close>
  define Z where "Z s \<omega> = Y (ito_stop \<tau> s \<omega>) \<omega>" for s \<omega>
  define LL where "LL t \<omega> \<longleftrightarrow> (\<forall>n. \<exists>m. \<forall>q\<in>\<rat>. ito_stop \<tau> t \<omega> - 1 / real (Suc m) < q \<and>
      q < ito_stop \<tau> t \<omega> \<and> 0 \<le> q \<longrightarrow> dist (Z (max 0 (min q t)) \<omega>) (Z t \<omega>) \<le> 1 / real (Suc n))" for t \<omega>
  have stop_eq: "ito_stop \<tau> t \<omega> = enn2real (\<tau> \<omega>)" if "0 \<le> t" "\<tau> \<omega> \<le> ennreal t" for t \<omega>
    using that by (simp add: ito_stop_def min_absorb2)
  have stop_le: "ito_stop \<tau> s \<omega> = s" if "0 \<le> s" "ennreal s \<le> \<tau> \<omega>" for s \<omega>
    using that by (simp add: ito_stop_def min_absorb1)
  have fin: "\<tau> \<omega> = ennreal (enn2real (\<tau> \<omega>))" if "\<tau> \<omega> \<le> ennreal t" for t \<omega>
    using that by (metis ennreal_enn2real ennreal_less_top le_less_trans not_le top.not_eq_extremum)
  have reach_exit: "sde_reach_md Y \<tau> (enn2real (\<tau> \<omega>)) \<omega> \<longleftrightarrow>
      ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y (enn2real (\<tau> \<omega>)) \<omega>) (at_left (enn2real (\<tau> \<omega>)))"
    if "\<tau> \<omega> \<noteq> top" for \<omega>
    using that by (auto simp: sde_reach_md_def less_le)
  have LL_eq: "((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y (enn2real (\<tau> \<omega>)) \<omega>) (at_left (enn2real (\<tau> \<omega>))) \<longleftrightarrow> LL t \<omega>"
    if t: "0 \<le> t" and le: "\<tau> \<omega> \<le> ennreal t" for t \<omega>
  proof -
    define T where "T = enn2real (\<tau> \<omega>)"
    have \<tau>T: "\<tau> \<omega> = ennreal T" unfolding T_def by (rule fin[OF le])
    have T0: "0 \<le> T" unfolding T_def by simp
    have zp: "0 < T" using pos[of \<omega>] \<tau>T by (simp add: ennreal_less_zero_iff)
    have Tt: "T \<le> t" using le \<tau>T t by (simp add: ennreal_le_iff)
    define Yw where "Yw r = Z (max 0 (min r t)) \<omega>" for r
    have Yw_eq: "Yw r = Y r \<omega>" if "0 \<le> r" "r \<le> T" for r
      using that Tt \<tau>T by (simp add: Yw_def Z_def stop_le ennreal_leI)
    have c: "continuous_on {0..<T} Yw"
    proof -
      have "{s. 0 \<le> s \<and> ennreal s < \<tau> \<omega>} = {0..<T}" using \<tau>T T0 by (auto simp: ennreal_less_iff)
      then have "continuous_on {0..<T} (\<lambda>s. Y s \<omega>)" using cont[of \<omega>] by simp
      then show ?thesis by (rule continuous_on_cong[THEN iffD1, rotated 2]) (auto simp: Yw_eq)
    qed
    note lr = left_limit_rat_iff[OF zp c, of Yw]
    have YwT: "Yw T = Y T \<omega>" using Yw_eq[OF T0 order_refl] .
    have Zt: "Z t \<omega> = Y T \<omega>" unfolding Z_def using stop_eq[OF t le] T_def by simp
    have st_t: "ito_stop \<tau> t \<omega> = T" using stop_eq[OF t le] T_def by simp
    have ev: "eventually (\<lambda>s. Yw s = Y s \<omega>) (at_left T)"
      unfolding eventually_at_left_field using zp by (intro exI[of _ 0]) (auto simp: Yw_eq)
    have cong: "(Yw \<longlongrightarrow> Yw T) (at_left T) \<longleftrightarrow> ((\<lambda>s. Y s \<omega>) \<longlongrightarrow> Y T \<omega>) (at_left T)"
      unfolding YwT by (rule tendsto_cong[OF ev])
    have ZT: "Z (max 0 (min T t)) \<omega> = Y T \<omega>" using YwT by (simp add: Yw_def)
    then show ?thesis
      using lr cong by (simp add: LL_def st_t Zt YwT ZT T_def[symmetric] Yw_def)
  qed
  text \<open> Measurability at time t. \<close>
  have adZ: "adapted ?F Z borel"
    unfolding Z_def by (rule A.progressive_ito_stop_adapted[OF st pr])
  have Z_meas: "(\<lambda>\<omega>. Z s \<omega>) \<in> borel_measurable (?F t)" if "0 \<le> s" "s \<le> t" for s t
  proof -
    have "(\<lambda>\<omega>. Z s \<omega>) \<in> borel_measurable (?F s)" by (rule adaptedD[OF adZ that(1)])
    moreover have "subalgebra (?F t) (?F s)"
      using A.sets_F_mono[OF that(2)] by (simp add: subalgebra_def)
    ultimately show ?thesis by (rule measurable_from_subalg[rotated])
  qed
  have LL_meas: "Measurable.pred (?F t) (LL t)" if t: "0 \<le> t" for t
  proof -
    have [measurable]: "(\<lambda>\<omega>. ito_stop \<tau> t \<omega>) \<in> borel_measurable (?F t)"
      by (rule A.ito_stop_measurable[OF st t])
    have [measurable]: "(\<lambda>\<omega>. Z (max 0 (min q t)) \<omega>) \<in> borel_measurable (?F t)" for q
      by (rule Z_meas) (use t in auto)
    have [measurable]: "(\<lambda>\<omega>. Z t \<omega>) \<in> borel_measurable (?F t)" by (rule Z_meas[OF t order_refl])
    have Pq: "Measurable.pred (?F t) (\<lambda>\<omega>. \<forall>q\<in>\<rat>. ito_stop \<tau> t \<omega> - 1 / real (Suc m) < q \<and>
      q < ito_stop \<tau> t \<omega> \<and> 0 \<le> q \<longrightarrow> dist (Z (max 0 (min q t)) \<omega>) (Z t \<omega>) \<le> 1 / real (Suc n))" for n m
      by (rule measurable_pred_countable(1)[OF countable_rat]) measurable
    show ?thesis unfolding LL_def by (intro pred_intros_countable Pq)
  qed
  text \<open> Measurability on the whole space. \<close>
  have subP: "subalgebra M P" unfolding P_def by (rule A.subalgebra_ito_pre_sigma[OF st])
  have \<tau>P: "\<tau> \<in> borel_measurable P" unfolding P_def by (rule A.measurable_ito_pre_sigma[OF st])
  have \<tau>m [measurable]: "\<tau> \<in> borel_measurable M"
    by (rule measurable_from_subalg[OF subP \<tau>P])
  have pathm: "(\<lambda>(t, \<omega>). Y (max 0 t) \<omega>) \<in> borel_measurable ((borel :: real measure) \<Otimes>\<^sub>M M)"
    by (rule progressive_path_measurable[OF pr])
  have Yexit [measurable]: "(\<lambda>\<omega>. Y (enn2real (\<tau> \<omega>)) \<omega>) \<in> borel_measurable M"
  proof -
    have "(\<lambda>\<omega>. (enn2real (\<tau> \<omega>), \<omega>)) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M" by measurable
    from measurable_compose[OF this pathm] show ?thesis by simp
  qed
  have ends_at: "ends ?\<alpha> k \<omega> = LL t \<omega>" if t: "0 \<le> t" and le: "\<tau> \<omega> \<le> ennreal t" for t \<omega>
  proof -
    have "\<tau> \<omega> \<noteq> top" using fin[OF le] by (metis ennreal_less_top less_irrefl)
    then show ?thesis using LL_eq[OF t le] reach_exit by (simp add: ends_eq)
  qed
  have ends_M [measurable]: "Measurable.pred M (\<lambda>\<omega>. ends ?\<alpha> k \<omega>)"
  proof -
    have eq: "ends ?\<alpha> k \<omega> \<longleftrightarrow> (\<exists>n::nat. \<tau> \<omega> \<le> ennreal (real n) \<and> LL (real n) \<omega>)" for \<omega>
    proof
      assume e: "ends ?\<alpha> k \<omega>"
      have f: "\<tau> \<omega> < top" using e by (simp add: ends_eq less_top)
      obtain n :: nat where n: "enn2real (\<tau> \<omega>) \<le> real n" using real_arch_simple by blast
      have le: "\<tau> \<omega> \<le> ennreal (real n)"
        using ennreal_leI[OF n] by (simp only: ennreal_enn2real[OF f])
      with e ends_at[OF _ le] show "\<exists>n::nat. \<tau> \<omega> \<le> ennreal (real n) \<and> LL (real n) \<omega>"
        by (intro exI[of _ n]) simp
    qed (auto simp: ends_at[symmetric])
    have [measurable]: "Measurable.pred M (LL (real n))" for n
      by (rule A.measurable_F_imp_M[OF LL_meas]) simp
    show ?thesis unfolding eq by (intro pred_intros_countable) measurable
  qed
  have um [measurable]: "u \<in> borel \<rightarrow>\<^sub>M S" by (rule um)
  text \<open> The clauses of @{const fresh_end}. \<close>
  have endsP: "Measurable.pred P (\<lambda>\<omega>. ends ?\<alpha> k \<omega>)"
    unfolding P_def
  proof (rule A.ito_pre_sigma_measurableI[OF st ends_M])
    fix t :: real assume t: "0 \<le> t"
    show "\<exists>g \<in> ?F t \<rightarrow>\<^sub>M count_space UNIV. \<forall>\<omega>\<in>space M. \<tau> \<omega> \<le> ennreal t \<longrightarrow> ends ?\<alpha> k \<omega> = g \<omega>"
      by (intro bexI[of _ "LL t"] ballI impI LL_meas[OF t] ends_at[OF t])
  qed
  have endsP_set: "{\<omega> \<in> space M. ends ?\<alpha> k \<omega>} \<in> sets P"
    using endsP subP unfolding pred_def by (simp add: subalgebra_def P_def)
  have timeP: "(\<lambda>\<omega>. SHP_time ?\<alpha> (k, \<omega>) ()) \<in> borel_measurable P"
    unfolding time using \<tau>P by measurable
  have endP: "(\<lambda>\<omega>. if ends ?\<alpha> k \<omega> then Some (end_state ?\<alpha> k \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
  proof -
    have eq: "(\<lambda>\<omega>. if ends ?\<alpha> k \<omega> then Some (end_state ?\<alpha> k \<omega>) else None) =
        (\<lambda>\<omega>. if ends ?\<alpha> k \<omega> then Some (u (Y (enn2real (\<tau> \<omega>)) \<omega>)) else None)"
      by (auto simp: end_state_eq)
    show ?thesis unfolding eq P_def
    proof (rule A.ito_pre_sigma_measurableI[OF st])
      show "(\<lambda>\<omega>. if ends ?\<alpha> k \<omega> then Some (u (Y (enn2real (\<tau> \<omega>)) \<omega>)) else None) \<in> M \<rightarrow>\<^sub>M option_measure S"
        by measurable
      fix t :: real assume t: "0 \<le> t"
      have [measurable]: "Measurable.pred (?F t) (LL t)" by (rule LL_meas[OF t])
      have [measurable]: "(\<lambda>\<omega>. Z t \<omega>) \<in> borel_measurable (?F t)" by (rule Z_meas[OF t order_refl])
      show "\<exists>g \<in> ?F t \<rightarrow>\<^sub>M option_measure S. \<forall>\<omega>\<in>space M. \<tau> \<omega> \<le> ennreal t \<longrightarrow>
          (if ends ?\<alpha> k \<omega> then Some (u (Y (enn2real (\<tau> \<omega>)) \<omega>)) else None) = g \<omega>"
      proof (intro bexI[of _ "\<lambda>\<omega>. if LL t \<omega> then Some (u (Z t \<omega>)) else None"] ballI impI)
        fix \<omega> assume "\<omega> \<in> space M" "\<tau> \<omega> \<le> ennreal t"
        moreover have "\<tau> \<omega> \<noteq> top" using calculation(2) by (metis ennreal_less_top le_less_trans less_irrefl)
        ultimately show "(if ends ?\<alpha> k \<omega> then Some (u (Y (enn2real (\<tau> \<omega>)) \<omega>)) else None) =
            (if LL t \<omega> then Some (u (Z t \<omega>)) else None)"
          using LL_eq[OF t] reach_exit stop_eq[OF t] by (simp add: ends_eq Z_def)
      qed measurable
    qed
  qed
  have trajP: "(\<lambda>\<omega>. if ereal t0 \<le> SHP_time ?\<alpha> (k, \<omega>) () then map_option fst (SHP_process ?\<alpha> (k, \<omega>) t0 ())
             else None) \<in> P \<rightarrow>\<^sub>M option_measure S" for t0
  proof -
    have reach_le: "ereal t0 \<le> enn2ereal (\<tau> \<omega>)" if "sde_reach_md Y \<tau> t0 \<omega>" for \<omega>
      using that by (auto simp: sde_reach_md_def ereal_le_enn2ereal less_imp_le)
    have eq: "(\<lambda>\<omega>. if ereal t0 \<le> SHP_time ?\<alpha> (k, \<omega>) () then map_option fst (SHP_process ?\<alpha> (k, \<omega>) t0 ())
             else None) = (\<lambda>\<omega>. SHP_process \<beta> k t0 \<omega>)"
      using reach_le by (auto simp: time time_run proc proc_run fun_eq_iff)
    show ?thesis unfolding eq P_def
    proof (rule A.ito_pre_sigma_measurableI[OF st])
      show "(\<lambda>\<omega>. SHP_process \<beta> k t0 \<omega>) \<in> M \<rightarrow>\<^sub>M option_measure S"
      proof -
        have pm: "(\<lambda>\<omega>. Y (max 0 t0) \<omega>) \<in> borel_measurable M"
          using measurable_compose[OF _ pathm, of "\<lambda>\<omega>. (t0, \<omega>)" M] by simp
        have eq: "sde_reach_md Y \<tau> t0 \<omega> \<longleftrightarrow> 0 \<le> t0 \<and>
            (ennreal t0 < \<tau> \<omega> \<or> (ennreal t0 = \<tau> \<omega> \<and> ends ?\<alpha> k \<omega>))" for \<omega>
        proof (cases "0 \<le> t0 \<and> ennreal t0 = \<tau> \<omega>")
          case True
          then have z: "enn2real (\<tau> \<omega>) = t0" by (metis enn2real_ennreal)
          have ft: "\<tau> \<omega> \<noteq> top" using True by (metis ennreal_less_top less_irrefl)
          show ?thesis using True by (simp add: ends_eq z ft sde_reach_md_def)
        qed (auto simp: sde_reach_md_def)
        have "(\<lambda>\<omega>. if sde_reach_md Y \<tau> t0 \<omega> then Some (u (Y (max 0 t0) \<omega>)) else None)
            \<in> M \<rightarrow>\<^sub>M option_measure S"
          unfolding eq using pm by measurable
        then show ?thesis
          by (rule measurable_cong[THEN iffD1, rotated]) (auto simp: proc_run eq max_absorb2)
      qed
      fix t :: real assume t: "0 \<le> t"
      have [measurable]: "Measurable.pred (?F t) (LL t)" by (rule LL_meas[OF t])
      have [measurable]: "(\<lambda>\<omega>. Z (max 0 (min t0 t)) \<omega>) \<in> borel_measurable (?F t)" by (rule Z_meas) (use t in auto)
      have [measurable]: "(\<lambda>\<omega>. ito_stop \<tau> t \<omega>) \<in> borel_measurable (?F t)" by (rule A.ito_stop_measurable[OF st t])
      define g where "g \<omega> = (if 0 \<le> t0 \<and> t0 \<le> t \<and> (t0 < ito_stop \<tau> t \<omega> \<or> (t0 = ito_stop \<tau> t \<omega> \<and> LL t \<omega>))
          then Some (u (Z (max 0 (min t0 t)) \<omega>)) else None)" for \<omega>
      show "\<exists>g \<in> ?F t \<rightarrow>\<^sub>M option_measure S. \<forall>\<omega>\<in>space M. \<tau> \<omega> \<le> ennreal t \<longrightarrow> SHP_process \<beta> k t0 \<omega> = g \<omega>"
      proof (intro bexI[of _ g] ballI impI)
        fix \<omega> assume w: "\<omega> \<in> space M" and le: "\<tau> \<omega> \<le> ennreal t"
        define T where "T = enn2real (\<tau> \<omega>)"
        have \<tau>T: "\<tau> \<omega> = ennreal T" unfolding T_def by (rule fin[OF le])
        have T0: "0 \<le> T" unfolding T_def by simp
        have Tt: "T \<le> t" using le \<tau>T t by (simp add: ennreal_le_iff)
        have st_t: "ito_stop \<tau> t \<omega> = T" using stop_eq[OF t le] T_def by simp
        have ntop: "\<tau> \<omega> \<noteq> top" using \<tau>T by simp
        have reach: "sde_reach_md Y \<tau> t0 \<omega> \<longleftrightarrow> 0 \<le> t0 \<and> (t0 < T \<or> (t0 = T \<and> LL t \<omega>))"
        proof (cases "0 \<le> t0 \<and> t0 = T")
          case True
          then show ?thesis using LL_eq[OF t le] reach_exit[OF ntop] T_def by simp
        next
          case False
          then show ?thesis using \<tau>T T0 by (auto simp: sde_reach_md_def ennreal_less_iff)
        qed
        have val: "Z (max 0 (min t0 t)) \<omega> = Y t0 \<omega>" if "0 \<le> t0" "t0 \<le> T"
          using that Tt \<tau>T by (simp add: Z_def stop_le ennreal_leI min_absorb1 max_absorb2)
        show "SHP_process \<beta> k t0 \<omega> = g \<omega>"
          using reach val Tt by (auto simp: proc_run g_def st_t)
      qed (unfold g_def, measurable)
    qed
  qed
  have outcome_sp: "end_outcome ?\<alpha> k \<omega> \<in> space M" if "\<omega> \<in> space M" "ends ?\<alpha> k \<omega>" for \<omega>
    using measurable_space[OF \<theta>_measurable, of "(enn2real (\<tau> \<omega>), \<omega>)"] that
    by (simp add: end_outcome_eq space_pair_measure)
  have th_meas [measurable]: "(\<lambda>\<omega>. \<theta> (enn2real (\<tau> \<omega>)) \<omega>) \<in> M \<rightarrow>\<^sub>M M"
  proof -
    have "(\<lambda>\<omega>. (enn2real (\<tau> \<omega>), \<omega>)) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M M" by measurable
    from measurable_compose[OF this \<theta>_measurable] show ?thesis by simp
  qed
  have outcome_eq: "{\<omega> \<in> space M. ends ?\<alpha> k \<omega> \<and> end_outcome ?\<alpha> k \<omega> \<in> B} =
      {\<omega> \<in> space M. ends ?\<alpha> k \<omega>} \<inter> {\<omega> \<in> space M. \<theta> (enn2real (\<tau> \<omega>)) \<omega> \<in> B}" for B
    by (auto simp: end_outcome_eq)
  have outcome_sets: "{\<omega> \<in> space M. ends ?\<alpha> k \<omega> \<and> end_outcome ?\<alpha> k \<omega> \<in> B} \<in> sets M" if B: "B \<in> sets M" for B
  proof -
    have "{\<omega> \<in> space M. \<theta> (enn2real (\<tau> \<omega>)) \<omega> \<in> B} \<in> sets M"
      using measurable_sets[OF th_meas B] by (simp add: vimage_def Int_def conj_commute)
    then show ?thesis unfolding outcome_eq using ends_M by (intro sets.Int) (auto simp: pred_def)
  qed
  have indep: "measure M (A \<inter> {\<omega> \<in> space M. ends ?\<alpha> k \<omega> \<and> end_outcome ?\<alpha> k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends ?\<alpha> k \<omega>}) * measure M B"
    if A: "A \<in> sets P" and B: "B \<in> sets M" for A B
  proof -
    let ?A' = "A \<inter> {\<omega> \<in> space M. ends ?\<alpha> k \<omega>}"
    have A'P: "?A' \<in> sets P" using A endsP_set by blast
    have A'plus: "?A' \<in> sets (ito_pre_sigma_plus M ?F \<tau>)"
      using A'P A.sets_ito_pre_sigma_subset_plus[OF st] unfolding P_def by blast
    have A'fin: "?A' \<subseteq> {w \<in> space M. \<tau> w < \<top>}"
      by (auto simp: ends_eq top.not_eq_extremum)
    have "measure M (?A' \<inter> {w \<in> space M. \<theta> (enn2real (\<tau> w)) w \<in> B}) = measure M ?A' * measure M B"
      by (rule SM.shift_strong_markov[OF \<theta>_measurable \<theta>_preserving \<theta>_indep_augment Fm gen rc A'plus A'fin B])
    moreover have "A \<inter> {\<omega> \<in> space M. ends ?\<alpha> k \<omega> \<and> end_outcome ?\<alpha> k \<omega> \<in> B} =
        ?A' \<inter> {w \<in> space M. \<theta> (enn2real (\<tau> w)) w \<in> B}"
      by (auto simp: end_outcome_eq)
    ultimately show ?thesis by simp
  qed
  show ?thesis
    unfolding fresh_end_def P_def[symmetric]
    using subP endsP_set timeP endP trajP outcome_sp outcome_sets indep by blast
qed

end

context sdl_fresh
begin

lemma fresh_end_clocked_run:
  fixes Y :: "real \<Rightarrow> 'a \<Rightarrow> 'v::euclidean_space" and \<tau> :: "'a \<Rightarrow> ennreal" and u :: "'v \<Rightarrow> 's"
  assumes st: "ito_stopping_time M (ito_augment M F) \<tau>"
    and pr: "progressive_process M (ito_augment M F) 0 Y"
    and pos: "\<And>\<omega>. 0 < \<tau> \<omega>"
    and cont: "\<And>\<omega>. continuous_on {t. 0 \<le> t \<and> ennreal t < \<tau> \<omega>} (\<lambda>t. Y t \<omega>)"
    and um: "u \<in> borel \<rightarrow>\<^sub>M S"
    and time_run: "\<And>\<omega>. SHP_time \<beta> k \<omega> = enn2ereal (\<tau> \<omega>)"
    and proc_run: "\<And>\<omega> t. SHP_process \<beta> k t \<omega> = (if sde_reach_md Y \<tau> t \<omega> then Some (u (Y t \<omega>)) else None)"
  shows "fresh_end (ito_pre_sigma M (ito_augment M F) \<tau>) (clocked \<theta> \<beta>) k"
  by (rule fresh_end_clocked_run_drv[OF relative_brownian_motion_ito_augment refl st pr pos cont um time_run proc_run])

text \<open> For the reference SDE the state update must be measurable into the state space
  (SOUNDNESS.md, entry 23). \<close>

lemma fresh_end_SDE_ref:
  assumes ok: "sde_ok x b \<sigma> H k" and put: "put\<^bsub>x\<^esub> k \<in> borel \<rightarrow>\<^sub>M S"
  shows "fresh_end (ito_pre_sigma M (ito_augment M F) (sde_exit x b \<sigma> H k)) (clocked \<theta> (SDE_ref x b \<sigma> H)) k"
proof -
  let ?Y = "sde_path x b \<sigma> H k" and ?\<tau> = "sde_exit x b \<sigma> H k" and ?F = "ito_augment M F"
  have st: "ito_stopping_time M ?F ?\<tau>" and pr: "progressive_process M ?F 0 ?Y"
    and pos: "\<And>w. 0 < ?\<tau> w" and cont: "\<And>w. continuous_on {t. 0 \<le> t \<and> ennreal t < ?\<tau> w} (\<lambda>t. ?Y t w)"
    using sde_ok_props[OF ok] unfolding sde_sol_props_def by blast+
  show ?thesis
    by (rule fresh_end_clocked_run[OF st pr pos cont put])
      (simp_all add: ok SHP_time_SDE_ref SHP_process_SDE_ref sde_reach_md_real)
qed

text \<open> Consequence (target): @{text diff} after an arbitrary fresh prefix, with random
  end state. By @{thm fresh_end_restart} with
  @{term "G (k', \<omega>') = indicator {c..} (app_sdl (\<langle>SDE_fresh_time x b \<sigma> H\<rangle>\<^sub>T f) (k', \<omega>') ())"}, the
  probability that the SDE part exceeds c is the average over the end state of the
  probability for a deterministic start, which @{thm SDE_ville} bounds. The remaining
  requirement is joint measurability of that diamond in the start state; the program is
  jointly measurable for data measurable in the state (@{thm [source] SDE_measurable}). The
  flow substitution (@{text diff_random}) is no longer needed for the prefix. \<close>

end

end

theory SHP_Fresh
  imports SdL_SDE_sem
begin

section \<open> Fresh randomness: programs over state and remaining outcome (prototype) \<close>

text \<open> Design prototype for PLAN.md, Phase 6 (Fresh randomness: design); SOUNDNESS.md
  entries 14 and 17. Not in ROOT.

  A fresh program runs on the extended state of a program state and the remaining
  outcome: a skew product, as for random dynamical systems. Each primitive that uses
  randomness also says what remains of the outcome afterwards. An SDE that runs for
  time t leaves the time-shifted outcome, and a draw leaves the draw-shifted outcome.
  Sequencing then needs no shift of its own: the second program starts from the
  state and the remaining outcome in which the first ended.

  A fresh program is an ordinary program, of type \<^verbatim>\<open>shp\<close>, over the state type
  \<^verbatim>\<open>'s \<times> 'a\<close>, with the trivial outer outcome type \<^verbatim>\<open>unit\<close>. All operators of
  \<^verbatim>\<open>SHP\<close> and all pathwise rules of \<^verbatim>\<open>SdL\<close> are polymorphic, so they apply
  unchanged, for every outcome. \<close>

type_synonym ('a, 's) fshp = "(unit, 's \<times> 'a) shp"
type_synonym ('a, 's) fsdl = "(unit, 's \<times> 'a) sdl"

subsection \<open> The pathwise rules survive by instantiation \<close>

lemma fresh_seq:
  fixes \<alpha> \<beta> :: "('a, 's) fshp" and f :: "('a, 's) fsdl"
  shows "\<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (f \<squnion> \<langle>\<beta>\<rangle> f)"
  by (rule seq)

lemma fresh_seq_starts:
  fixes \<alpha> \<beta> :: "('a, 's) fshp" and f :: "('a, 's) fsdl"
  shows "SHP_starts \<beta> \<Longrightarrow> \<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (\<langle>\<beta>\<rangle> f)"
  by (rule seq_starts)

lemma fresh_ind:
  fixes \<alpha> :: "('a, 's) fshp" and g :: "('a, 's) fsdl"
  shows "0 \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle> g \<le> g \<Longrightarrow> \<langle>SHP_star \<alpha>\<rangle> g \<le> g"
  by (rule ind)

lemma fresh_mon:
  fixes \<alpha> :: "('a, 's) fshp" and f g :: "('a, 's) fsdl"
  shows "f \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle> f \<le> \<langle>\<alpha>\<rangle> g"
  by (rule mon)

lemma fresh_scale:
  fixes \<alpha> :: "('a, 's) fshp" and f :: "('a, 's) fsdl"
  shows "0 \<le> s \<Longrightarrow> \<langle>\<alpha>\<rangle> (s *\<^sub>R f) = s *\<^sub>R \<langle>\<alpha>\<rangle> f"
  by (rule scale)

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

lift_definition clocked :: "(real \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) fshp" is
"\<lambda>\<theta> \<alpha> k\<omega> _. (\<lambda>t. map_option (\<lambda>k'. (k', \<theta> t (snd k\<omega>))) (fst (\<alpha> (fst k\<omega>) (snd k\<omega>)) t),
              snd (\<alpha> (fst k\<omega>) (snd k\<omega>)))"
  by (auto simp: wb_SHP_def)

definition freeze :: "('a, 's) shp \<Rightarrow> ('a, 's) fshp" where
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
  shows "app_sdl (\<langle>clocked \<theta> \<alpha>\<rangle> (lift_sdl f)) (k, \<omega>) u = app_sdl (\<langle>\<alpha>\<rangle> f) k \<omega>"
proof -
  have "(case map_option (\<lambda>k'. (k', \<theta> t \<omega>)) (fst (dest_SHP \<alpha> k \<omega>) t) of
           Some v \<Rightarrow> app_sdl (lift_sdl f) v () | None \<Rightarrow> 0) =
        (case fst (dest_SHP \<alpha> k \<omega>) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)" for t
    using assms by (auto simp: outcome_indep_def split: option.split)
  then show ?thesis by (cases u) (simp add: fdia_app clocked.rep_eq)
qed

lemma fdia_freeze:
  "\<langle>freeze \<alpha>\<rangle> (lift_sdl f) = lift_sdl (\<langle>\<alpha>\<rangle> f)"
  by (rule app_sdl_inject[THEN iffD1])
     (auto simp: fun_eq_iff freeze_def fdia_clocked_app)

lemma fdia_clocked:
  "outcome_indep f \<Longrightarrow> \<langle>clocked \<theta> \<alpha>\<rangle> (lift_sdl f) = lift_sdl (\<langle>\<alpha>\<rangle> f)"
  by (rule app_sdl_inject[THEN iffD1])
     (auto simp: fun_eq_iff fdia_clocked_app)

text \<open> @{term freeze} is a homomorphism for the outcome-blind operators, so the current
  semantics is the frozen fragment of the fresh one. \<close>

lemma freeze_seq: "freeze (\<alpha> ; \<beta>) = freeze \<alpha> ; freeze \<beta>"
  by (rule dest_SHP_inject[THEN iffD1])
     (auto simp: freeze_def clocked.rep_eq SHP_seq.rep_eq case_prod_beta fun_eq_iff
           split: option.split)

lemma freeze_cond: "freeze (SHP_cond b \<alpha> \<beta>) = SHP_cond (b \<circ> fst) (freeze \<alpha>) (freeze \<beta>)"
  by (rule dest_SHP_inject[THEN iffD1])
     (auto simp: freeze_def clocked.rep_eq SHP_cond.rep_eq fun_eq_iff)

lemma freeze_discrete:
  "freeze (discrete_SHP P) = discrete_SHP (\<lambda>k\<omega> _. map_option (\<lambda>k'. (k', snd k\<omega>)) (P (fst k\<omega>) (snd k\<omega>)))"
  by (rule dest_SHP_inject[THEN iffD1])
     (auto simp: freeze_def clocked.rep_eq discrete_SHP.rep_eq fun_eq_iff)

lemma freeze_pow: "freeze (SHP_pow n \<alpha>) = SHP_pow n (freeze \<alpha>)"
proof (induction n)
  case 0
  show ?case by (simp add: SHP_test_def freeze_discrete)
next
  case (Suc n)
  then show ?case by (simp add: freeze_seq)
qed

lemma freeze_star_app:
  "dest_SHP (freeze (SHP_star \<alpha>)) (k, \<omega>) u = dest_SHP (SHP_star (freeze \<alpha>)) (k, \<omega>) u"
proof -
  have T: "SHP_time (SHP_pow n (freeze \<alpha>)) (k, \<omega>) () = SHP_time (SHP_pow n \<alpha>) k \<omega>" for n
    by (simp only: freeze_pow[symmetric]) (simp add: freeze_def)
  have P: "SHP_process (SHP_pow n (freeze \<alpha>)) (k, \<omega>) t () =
           map_option (\<lambda>k'. (k', \<omega>)) (SHP_process (SHP_pow n \<alpha>) k t \<omega>)" for n t
    by (simp only: freeze_pow[symmetric]) (simp add: freeze_def SHP_process_clocked)
  show ?thesis
    by (cases u) (simp add: SHP_star_rep T[unfolded freeze_def] P[unfolded freeze_def] freeze_def
                     clocked.rep_eq SHP_process_star SHP_time_star fun_eq_iff)
qed

lemma freeze_star: "freeze (SHP_star \<alpha>) = SHP_star (freeze \<alpha>)"
  apply (rule dest_SHP_inject[THEN iffD1])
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

definition draw :: "('a, 's) fshp" where
"draw = discrete_SHP (\<lambda>k\<omega> _. Some (fst k\<omega>, \<delta> (snd k\<omega>)))"

definition foplus :: "real \<Rightarrow> ('a, 's) fshp \<Rightarrow> ('a, 's) fshp \<Rightarrow> ('a, 's) fshp" where
"foplus p \<alpha> \<beta> = SHP_cond (\<lambda>k\<omega>. U (snd k\<omega>) \<le> p) (draw ; \<alpha>) (draw ; \<beta>)"

definition frand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> (real \<Rightarrow> 'b) \<Rightarrow> ('a, 's) fshp" where
"frand_assign l X = discrete_SHP (\<lambda>k\<omega> _. Some (put\<^bsub>l\<^esub> (fst k\<omega>) (X (U (snd k\<omega>))), \<delta> (snd k\<omega>)))"

lemma fdia_seq_discrete_fresh:
  "SdL_fdia (SHP_seq (discrete_SHP P) \<beta>) f k \<omega>
    = (case P k \<omega> of None \<Rightarrow> 0 | Some k' \<Rightarrow> SdL_fdia \<beta> f k' \<omega>)"
  apply (cases "P k \<omega>")
   apply (auto simp: SdL_fdia.rep_eq SHP_seq.rep_eq discrete_SHP.rep_eq case_prod_beta)
   apply (rule Sup_eqI)
    apply auto
  apply (rule arg_cong[where f=Sup])
  apply (auto simp: not_less)
  done

text \<open> Each choice uses its own draw; the branches continue with the rest. \<close>

lemma fdia_foplus:
  "app_sdl (\<langle>foplus p \<alpha> \<beta>\<rangle> f) (k, \<omega>) u =
   (if U \<omega> \<le> p then app_sdl (\<langle>\<alpha>\<rangle> f) (k, \<delta> \<omega>) u else app_sdl (\<langle>\<beta>\<rangle> f) (k, \<delta> \<omega>) u)"
  by (simp add: foplus_def draw_def SdL_fdia.rep_eq SHP_cond.rep_eq
                fdia_seq_discrete_fresh[unfolded SdL_fdia.rep_eq])

lemma fdia_frand_assign:
  "app_sdl (\<langle>frand_assign l X\<rangle> f) (k, \<omega>) u = app_sdl f (put\<^bsub>l\<^esub> k (X (U \<omega>)), \<delta> \<omega>) u"
  by (simp add: frand_assign_def fdia_discrete_app)

subsubsection \<open> Programs that consume their randomness \<close>

text \<open> A program consumes its randomness if, whenever it is in some state at time
  @{term t} within its run, the remaining outcome is the initial one after running for
  time @{term t} and consuming some number of draws. This is the pathwise half of
  freshness. It fails for the frozen SDE (the current semantics), which keeps the initial
  outcome while time passes. \<close>

definition consumes :: "('a, 's) fshp \<Rightarrow> bool" where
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
  shows "consumes (discrete_SHP P)"
  using assms by (fastforce simp: consumes_def consume_def \<theta>_0 SHP_process.rep_eq discrete_SHP.rep_eq)

lemma consumes_draw: "consumes draw"
  unfolding draw_def by (rule consumes_discrete) (auto intro: exI[of _ 1])

lemma consumes_frand_assign: "consumes (frand_assign l X)"
  unfolding frand_assign_def by (rule consumes_discrete) (auto intro: exI[of _ 1])

lemma consumes_test: "consumes (SHP_test H)"
  unfolding SHP_test_def by (rule consumes_discrete) (auto split: if_splits intro: exI[of _ 0])

lemma consumes_cond: "consumes \<alpha> \<Longrightarrow> consumes \<beta> \<Longrightarrow> consumes (SHP_cond b \<alpha> \<beta>)"
  by (auto simp: consumes_def SHP_process.rep_eq SHP_time.rep_eq SHP_cond.rep_eq split: if_splits)

lemma consumes_seq:
  assumes A: "consumes \<alpha>" and B: "consumes \<beta>"
  shows "consumes (\<alpha> ; \<beta>)"
  unfolding consumes_def
proof (intro allI impI)
  fix k \<omega> t k' \<omega>' u
  assume t: "0 \<le> t" and tle: "ereal t \<le> SHP_time (\<alpha> ; \<beta>) (k, \<omega>) u"
    and st: "SHP_process (\<alpha> ; \<beta>) (k, \<omega>) t u = Some (k', \<omega>')"
  define s where "s = SHP_time \<alpha> (k, \<omega>) u"
  show "\<exists>n. \<omega>' = consume t n \<omega>"
  proof (cases "ereal t < s")
    case True
    then have "SHP_process \<alpha> (k, \<omega>) t u = Some (k', \<omega>')"
      using st by (simp add: SHP_process.rep_eq SHP_seq.rep_eq case_prod_beta s_def SHP_time.rep_eq)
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
         (auto simp: SHP_process.rep_eq SHP_seq.rep_eq case_prod_beta s_def SHP_time.rep_eq)
    obtain n where n: "\<omega>1 = consume r n \<omega>"
      using consumesD[OF A r0 _ e] r by (auto simp: s_def)
    have st2: "SHP_process \<beta> (k1, \<omega>1) (t - r) u = Some (k', \<omega>')"
      using st False r e
      by (auto simp: SHP_process.rep_eq SHP_seq.rep_eq case_prod_beta s_def SHP_time.rep_eq)
    have tot: "SHP_time (\<alpha> ; \<beta>) (k, \<omega>) u = s + SHP_time \<beta> (k1, \<omega>1) u"
      using e r by (simp add: SHP_time.rep_eq SHP_process.rep_eq SHP_seq.rep_eq case_prod_beta s_def)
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

lemma consumes_pow: "consumes \<alpha> \<Longrightarrow> consumes (SHP_pow n \<alpha>)"
  by (induction n) (simp_all add: consumes_test consumes_seq)

lemma consumes_star:
  assumes A: "consumes \<alpha>"
  shows "consumes (SHP_star \<alpha>)"
  unfolding consumes_def
proof (intro allI impI)
  fix k \<omega> t k' \<omega>' u
  assume t: "0 \<le> t" and st: "SHP_process (SHP_star \<alpha>) (k, \<omega>) t u = Some (k', \<omega>')"
  from SHP_process_star_cases[of \<alpha> "(k, \<omega>)" t u] st obtain n where
    "ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) u"
    "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t u = Some (k', \<omega>')" by auto
  then show "\<exists>n. \<omega>' = consume t n \<omega>" by (rule consumesD[OF consumes_pow[OF A] t])
qed

lemma consumes_foplus: "consumes \<alpha> \<Longrightarrow> consumes \<beta> \<Longrightarrow> consumes (foplus p \<alpha> \<beta>)"
  by (simp add: foplus_def consumes_cond consumes_seq consumes_draw)

end

subsection \<open> The probabilistic setting \<close>

text \<open> The Brownian setting extended by the outcome shifts. The assumptions are the
  simple Markov property of the shift: @{term W} seen through @{term "\<theta> s"} is the
  increment process after @{term s}; @{term "\<theta> s"} preserves @{term M} and is independent
  of @{term "F s"}; the current draw is uniform, unaffected by time shifts and
  independent of the rest of the stream. They hold in the canonical model (Wiener
  measure times the uniform stream, with the natural filtration of the path). \<close>

locale sdl_fresh = sdl_brownian W F S + fresh_outcome \<theta> \<delta> U
  for W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure" and \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a"
    and U :: "'a \<Rightarrow> real" +
  assumes \<theta>_measurable: "(\<lambda>p. \<theta> (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M"
    and \<theta>_preserving: "0 \<le> t \<Longrightarrow> distr M M (\<theta> t) = M"
    and W_\<theta>: "0 \<le> s \<Longrightarrow> 0 \<le> t \<Longrightarrow> \<omega> \<in> space M \<Longrightarrow>
        process W t (\<theta> s \<omega>) = process W (s + t) \<omega> - process W s \<omega>"
    and \<theta>_indep_past: "0 \<le> s \<Longrightarrow>
        prob_space.indep_set M (sets (F s)) (sets (vimage_algebra (space M) (\<theta> s) M))"
    and \<delta>_measurable: "\<delta> \<in> M \<rightarrow>\<^sub>M M"
    and \<delta>_preserving: "distr M M \<delta> = M"
    and W_\<delta>: "process W t (\<delta> \<omega>) = process W t \<omega>"
    and U_measurable: "U \<in> borel_measurable M"
    and U_uniform: "distr M borel U = uniform_measure lborel {0..1}"
    and U_\<theta>: "U (\<theta> t \<omega>) = U \<omega>"
    and U_indep: "prob_space.indep_set M (sets (vimage_algebra (space M) U borel))
        (sets (vimage_algebra (space M) \<delta> M))"
begin

text \<open> The fresh SDE: the SDE of @{text SdL_SDE_sem}, run under the remaining outcome,
  which it shifts by the elapsed time. After a prefix that ends at time @{term s} in
  outcome @{term "\<theta> s \<omega>"}, it is driven by @{term "\<lambda>t. process W t (\<theta> s \<omega>)"}, the
  increments of @{term W} after @{term s} (@{thm W_\<theta>}). \<close>

definition SDE_fresh :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp" where
"SDE_fresh x b \<sigma> H = clocked \<theta> (SDE x b \<sigma> H)"

lemma SDE_fresh_starts: "vwb_lens x \<Longrightarrow> SHP_starts (SDE_fresh x b \<sigma> H)"
  using SDE_starts
  by (auto simp: SHP_starts_def SDE_fresh_def SHP_process_clocked \<theta>_0)

lemma consumes_SDE_fresh: "consumes (SDE_fresh x b \<sigma> H)"
  by (simp add: SDE_fresh_def consumes_clocked)

text \<open> @{text "mon'"} for the fresh SDE. The bound must now hold at every outcome, since
  the formula is read at the shifted outcome. For outcome-independent formulas this is
  the current statement. \<close>

lemma SDE_fresh_mon:
  assumes "vwb_lens x" "sde_open x H" "H k" "0 \<le> l"
    and f: "\<And>v \<omega>'. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v, \<omega>') () \<le> l"
  shows "app_sdl (\<langle>SDE_fresh x b \<sigma> H\<rangle> f) (k, \<omega>) () \<le> l"
  unfolding fdia_app
proof (rule Sup_least, safe)
  fix t :: real
  assume t: "0 \<le> t"
  have p: "fst (dest_SHP (SDE_fresh x b \<sigma> H) (k, \<omega>) ()) t =
           map_option (\<lambda>k'. (k', \<theta> t \<omega>)) (SHP_process (SDE x b \<sigma> H) k t \<omega>)"
    by (simp add: SDE_fresh_def clocked.rep_eq SHP_process.rep_eq)
  show "(case fst (dest_SHP (SDE_fresh x b \<sigma> H) (k, \<omega>) ()) t of
           Some v \<Rightarrow> app_sdl f v () | None \<Rightarrow> 0) \<le> l"
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    have "sde_path x b \<sigma> H k t \<omega> \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
      using sde_ok_props[OF True] t by (simp add: sde_sol_props_def)
    then show ?thesis
      using True f[of "sde_path x b \<sigma> H k t \<omega>" "\<theta> t \<omega>"] assms(4)
      by (simp add: p SHP_process_SDE)
  next
    case False
    have "get\<^bsub>x\<^esub> k \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
      using assms(1,3) by (intro closure_subset[THEN subsetD]) simp
    then have "app_sdl f (k, \<theta> t \<omega>) () \<le> l"
      using f[of "get\<^bsub>x\<^esub> k" "\<theta> t \<omega>"] assms(1) by simp
    then show ?thesis
      using False assms(4) by (auto simp: p SHP_process_SDE)
  qed
qed

text \<open> The fresh semantics on SDEs without a prefix is the current one, for
  outcome-independent formulas. So @{thm SDE_ville} and @{thm diff} transfer verbatim to
  @{term SDE_fresh} when it runs first. \<close>

lemma fdia_SDE_fresh:
  "outcome_indep f \<Longrightarrow> \<langle>SDE_fresh x b \<sigma> H\<rangle> (lift_sdl f) = lift_sdl (\<langle>SDE x b \<sigma> H\<rangle> f)"
  by (simp add: SDE_fresh_def fdia_clocked)

subsubsection \<open> Fresh restarts \<close>

text \<open> Where and in which outcome a run from @{term "(k, \<omega>)"} ends. \<close>

definition ends :: "('a, 's) fshp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"ends \<alpha> k \<omega> \<longleftrightarrow> SHP_time \<alpha> (k, \<omega>) () \<noteq> \<infinity> \<and>
   SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) () \<noteq> None"

definition end_state :: "('a, 's) fshp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's" where
"end_state \<alpha> k \<omega> = fst (the (SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()))"

definition end_outcome :: "('a, 's) fshp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 'a" where
"end_outcome \<alpha> k \<omega> = snd (the (SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()))"

text \<open> @{term "fresh_end P \<alpha> k"}: the past @{term P} of the run from @{term k} (a
  sub-sigma-algebra) determines whether and where it ends and its trajectory up to the
  end, and on the event that it ends, the remaining outcome is independent of the past
  and has law @{term M}. This is the probabilistic half of freshness. \<close>

definition fresh_end :: "'a measure \<Rightarrow> ('a, 's) fshp \<Rightarrow> 's \<Rightarrow> bool" where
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

text \<open> The key lemma: on the event that @{term \<alpha>} ends, anything computed from its end
  state and the remaining outcome has, given the past, the law of a fresh run from that
  end state. With @{term "G (k', \<omega>') = indicator {c..} (app_sdl (\<langle>\<beta>\<rangle> f) (k', \<omega>') ())"}
  it says that @{term \<beta>} after @{term \<alpha>} behaves like @{term \<beta>} started afresh in
  @{term \<alpha>}'s end state. Proof: restricted to the event that @{term \<alpha>} ends (within
  @{term A}), the joint law of the end state and the end outcome is the product of the
  law of the end state and @{term M}. The two agree on rectangles by the independence
  clause (@{thm [source] pair_measure_eqI}), and Tonelli gives the right-hand side. \<close>

lemma fresh_end_restart:
  assumes fe: "fresh_end P \<alpha> k" and A: "A \<in> sets P"
    and G: "G \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  shows "(\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega>. ends \<alpha> k \<omega>}) \<omega> * G (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) \<partial>M) =
         (\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega>. ends \<alpha> k \<omega>}) \<omega> * (\<integral>\<^sup>+\<omega>'. G (end_state \<alpha> k \<omega>, \<omega>') \<partial>M) \<partial>M)"
proof -
  have M: "prob_space M" by unfold_locales
  then have fM: "finite_measure M" by (rule prob_space.finite_measure)
  have sfM: "sigma_finite_measure M" using fM by (rule finite_measure.axioms(1))
  define E where "E = {\<omega> \<in> space M. ends \<alpha> k \<omega>}"
  define X where "X = end_state \<alpha> k"
  define Y where "Y = end_outcome \<alpha> k"
  define \<Omega> where "\<Omega> = A \<inter> E"
  define N where "N = restrict_space M \<Omega>"
  have sub: "subalgebra M P" and E: "E \<in> sets P"
    and opt: "(\<lambda>\<omega>. if ends \<alpha> k \<omega> then Some (X \<omega>) else None) \<in> P \<rightarrow>\<^sub>M option_measure S"
    and Ysp: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> ends \<alpha> k \<omega> \<Longrightarrow> Y \<omega> \<in> space M"
    and Ymeas: "\<And>B. B \<in> sets M \<Longrightarrow> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> Y \<omega> \<in> B} \<in> sets M"
    and ind: "\<And>A B. A \<in> sets P \<Longrightarrow> B \<in> sets M \<Longrightarrow>
      measure M (A \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> Y \<omega> \<in> B}) = measure M (A \<inter> E) * measure M B"
    using fe unfolding fresh_end_def E_def X_def Y_def by blast+
  have spP: "space P = space M" and setsP: "\<And>A. A \<in> sets P \<Longrightarrow> A \<in> sets M"
    using sub by (auto simp: subalgebra_def)
  have AM: "A \<subseteq> space M" using A spP sets.sets_into_space by blast
  have \<Omega>_eq: "\<Omega> = A \<inter> {\<omega>. ends \<alpha> k \<omega>}" using AM by (auto simp: \<Omega>_def E_def)
  have \<Omega>P: "\<Omega> \<in> sets P" unfolding \<Omega>_def using A E by blast
  then have \<Omega>M: "\<Omega> \<in> sets M" by (rule setsP)
  have \<Omega>sp: "\<Omega> \<inter> space M \<in> sets M" using \<Omega>M by (simp add: Int_absorb2 sets.sets_into_space)
  have spN: "space N = \<Omega>" using \<Omega>M sets.sets_into_space by (auto simp: N_def space_restrict_space)
  have XC: "{\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> X \<omega> \<in> C} \<in> sets P" if C: "C \<in> sets S" for C
  proof -
    have "Some ` C \<in> sets (option_measure S)"
      using sets.sets_into_space[OF C] C by (auto simp: sets_option_measure inj_vimage_image_eq)
    from measurable_sets[OF opt this] show ?thesis
      by (auto simp: spP vimage_def elim!: rev_iffD1[OF _ arg_cong[where f="\<lambda>x. x \<in> sets P"]])
  qed
  have Xsp: "X \<omega> \<in> space S" if "\<omega> \<in> space M" "ends \<alpha> k \<omega>" for \<omega>
    using measurable_space[OF opt, of \<omega>] that by (auto simp: spP space_option_measure)
  have XN: "X \<in> N \<rightarrow>\<^sub>M S"
  proof (rule measurableI)
    show "\<omega> \<in> space N \<Longrightarrow> X \<omega> \<in> space S" for \<omega>
      using Xsp by (auto simp: spN \<Omega>_def E_def)
    fix C assume C: "C \<in> sets S"
    have "X -` C \<inter> space N = \<Omega> \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> X \<omega> \<in> C}"
      by (auto simp: spN \<Omega>_def E_def)
    also have "\<dots> \<in> sets N"
      unfolding N_def sets_restrict_space_iff[OF \<Omega>sp] using \<Omega>M setsP[OF XC[OF C]] by blast
    finally show "X -` C \<inter> space N \<in> sets N" .
  qed
  have YN: "Y \<in> N \<rightarrow>\<^sub>M M"
  proof (rule measurableI)
    show "\<omega> \<in> space N \<Longrightarrow> Y \<omega> \<in> space M" for \<omega>
      using Ysp by (auto simp: spN \<Omega>_def E_def)
    fix B assume B: "B \<in> sets M"
    have "Y -` B \<inter> space N = \<Omega> \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> Y \<omega> \<in> B}"
      by (auto simp: spN \<Omega>_def E_def)
    also have "\<dots> \<in> sets N"
      unfolding N_def sets_restrict_space_iff[OF \<Omega>sp] using \<Omega>M Ymeas[OF B] by blast
    finally show "Y -` B \<inter> space N \<in> sets N" .
  qed
  have ZN: "(\<lambda>\<omega>. (X \<omega>, Y \<omega>)) \<in> N \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
    using XN YN by measurable
  have finN: "finite_measure N"
    unfolding N_def by (rule finite_measure_restrict_space[OF _ \<Omega>M]) unfold_locales
  interpret DX: finite_measure "distr N S X"
    by (rule finite_measure.finite_measure_distr[OF finN XN])
  have prod: "distr N S X \<Otimes>\<^sub>M M = distr N (S \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>))"
  proof (rule pair_measure_eqI)
    show "sigma_finite_measure (distr N S X)" ..
    show "sigma_finite_measure M" ..
    show "sets (distr N S X \<Otimes>\<^sub>M M) = sets (distr N (S \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>)))"
      by (simp cong: sets_pair_measure_cong)
    fix C B assume C: "C \<in> sets (distr N S X)" and B: "B \<in> sets M"
    then have C: "C \<in> sets S" by simp
    define A' where "A' = A \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> X \<omega> \<in> C}"
    have A'P: "A' \<in> sets P" unfolding A'_def using A XC[OF C] by blast
    have 1: "X -` C \<inter> space N = A' \<inter> E" by (auto simp: spN \<Omega>_def E_def A'_def)
    have 2: "(\<lambda>\<omega>. (X \<omega>, Y \<omega>)) -` (C \<times> B) \<inter> space N = A' \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> Y \<omega> \<in> B}"
      by (auto simp: spN \<Omega>_def E_def A'_def)
    have sub1: "A' \<inter> E \<subseteq> \<Omega>" and sub2: "A' \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> Y \<omega> \<in> B} \<subseteq> \<Omega>"
      by (auto simp: \<Omega>_def E_def A'_def)
    have "emeasure (distr N S X) C * emeasure M B = emeasure M (A' \<inter> E) * emeasure M B"
      using C XN by (simp add: emeasure_distr 1) (simp add: N_def emeasure_restrict_space[OF \<Omega>sp sub1])
    also have "\<dots> = ennreal (measure M (A' \<inter> E) * measure M B)"
      by (simp add: finite_measure.emeasure_eq_measure[OF fM] ennreal_mult)
    also have "\<dots> = emeasure M (A' \<inter> {\<omega> \<in> space M. ends \<alpha> k \<omega> \<and> Y \<omega> \<in> B})"
      by (simp add: finite_measure.emeasure_eq_measure[OF fM] ind[OF A'P B])
    also have "\<dots> = emeasure (distr N (S \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>))) (C \<times> B)"
      using C B ZN by (simp add: emeasure_distr 2) (simp add: N_def emeasure_restrict_space[OF \<Omega>sp sub2])
    finally show "emeasure (distr N S X) C * emeasure M B =
      emeasure (distr N (S \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>))) (C \<times> B)" .
  qed
  have G': "G \<in> borel_measurable (distr N S X \<Otimes>\<^sub>M M)"
    using G by (subst measurable_cong_sets[OF sets_pair_measure_cong[OF sets_distr refl] refl])
  have "(\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega>. ends \<alpha> k \<omega>}) \<omega> * G (X \<omega>, Y \<omega>) \<partial>M) = (\<integral>\<^sup>+\<omega>. G (X \<omega>, Y \<omega>) \<partial>N)"
    unfolding N_def nn_integral_restrict_space[OF \<Omega>sp] by (simp add: \<Omega>_eq mult.commute)
  also have "\<dots> = (\<integral>\<^sup>+z. G z \<partial>distr N (S \<Otimes>\<^sub>M M) (\<lambda>\<omega>. (X \<omega>, Y \<omega>)))"
    using G ZN by (simp add: nn_integral_distr)
  also have "\<dots> = (\<integral>\<^sup>+x. (\<integral>\<^sup>+\<omega>'. G (x, \<omega>') \<partial>M) \<partial>distr N S X)"
    unfolding prod[symmetric] by (rule sigma_finite_measure.nn_integral_fst[OF sfM G', symmetric])
  also have "\<dots> = (\<integral>\<^sup>+\<omega>. (\<integral>\<^sup>+\<omega>'. G (X \<omega>, \<omega>') \<partial>M) \<partial>N)"
    using XN sigma_finite_measure.borel_measurable_nn_integral_fst[OF sfM G] by (simp add: nn_integral_distr)
  also have "\<dots> = (\<integral>\<^sup>+\<omega>. indicator (A \<inter> {\<omega>. ends \<alpha> k \<omega>}) \<omega> * (\<integral>\<^sup>+\<omega>'. G (X \<omega>, \<omega>') \<partial>M) \<partial>M)"
    unfolding N_def nn_integral_restrict_space[OF \<Omega>sp] by (simp add: \<Omega>_eq mult.commute)
  finally show ?thesis unfolding X_def Y_def .
qed

text \<open> Fresh ends compose. The past of @{term "\<alpha> ; \<beta>"} is generated by the past of
  @{term \<alpha>} and the past of @{term \<beta>}, pulled back along @{term \<alpha>}'s end. \<close>

lemma fresh_end_seq:
  assumes "fresh_end P \<alpha> k" and "\<And>k'. fresh_end (Q k') \<beta> k'"
    and "consumes \<beta>"
    and "(\<lambda>(k', \<omega>). SHP_time \<beta> (k', \<omega>) ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    and "\<And>t. (\<lambda>(k', \<omega>). SHP_process \<beta> (k', \<omega>) t ()) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
  shows "\<exists>R. fresh_end R (\<alpha> ; \<beta>) k"
  sorry \<comment> \<open> Sketch. R is generated by P and the sets
  @{text "{\<omega>. ends \<alpha> k \<omega> \<and> (end_state \<alpha> k \<omega>, end_outcome \<alpha> k \<omega>) \<in> C}"} with C ranging over
  the joint past of @{term \<beta>} (sets of pairs whose sections lie in @{term "Q k'"}). The end
  outcome of the composite is that of @{term \<beta>} from @{term \<alpha>}'s end. Independence: by
  @{thm fresh_end_restart} reduce to a fresh run of @{term \<beta>} from a fixed state, where
  @{term "fresh_end (Q k') \<beta> k'"} applies; Dynkin on the generating rectangles. The joint
  version of @{term Q} needs @{term Q} chosen measurably in @{term k'}: in practice the
  pasts are those of a stopping point of the two-parameter filtration (time, draws), as
  for @{term SDE_fresh} below. \<close>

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

text \<open> The strong Markov property of the shift, at the exit time of the SDE from
  @{term k}. This is where @{text Ito_Strong_Markov} enters. \<close>

lemma fresh_end_SDE:
  assumes "sde_ok x b \<sigma> H k"
  shows "\<exists>P. fresh_end P (SDE_fresh x b \<sigma> H) k"
  sorry \<comment> \<open> Sketch. The end outcome is measurable by @{thm \<theta>_measurable}. P is the stopping sigma-algebra @{term "ito_pre_sigma M F' \<tau>"} of the
  exit time @{term "\<tau> = sde_exit x b \<sigma> H k"} in the augmented filtration F' (an
  @{const ito_stopping_time}, Ito_Exit_Time). Path and exit are adapted, so the trajectory
  up to the exit is P-measurable. The end outcome is @{term "\<theta> (\<tau> \<omega>) \<omega>"}. Its independence
  of P with law M on the event that the run ends follows from the simple Markov property
  (@{thm \<theta>_indep_past}, @{thm \<theta>_preserving}) by approximating @{term \<tau>} from above by dyadic
  stopping times, exactly as in @{text strong_markov_indep}; or from
  @{text restart_indep_stopping_past} once M is generated by W and the draw stream
  (canonical model), since then the remaining outcome is a measurable function of the
  restarted increments and the draws. \<close>

text \<open> Consequence (target): @{text diff} after an arbitrary fresh prefix, with random
  end state. By @{thm fresh_end_restart} with
  @{term "G (k', \<omega>') = indicator {c..} (app_sdl (\<langle>SDE_fresh x b \<sigma> H\<rangle> f) (k', \<omega>') ())"}, the
  probability that the SDE part exceeds c is the average over the end state of the
  probability for a deterministic start, which @{thm SDE_ville} bounds. The remaining
  requirement is joint measurability of that diamond in the start state, which is the
  parametric flow of PLAN step 5b.3. The flow substitution (@{text diff_random}) is no
  longer needed for the prefix. \<close>

end

end

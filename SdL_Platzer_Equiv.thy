theory SdL_Platzer_Equiv
  imports SdL
begin

section \<open> Equivalence with Platzer's formulation \<close>

text \<open> Platzer's semantics acts on partial random states @{term "Z :: 'a \<rightharpoonup> 's"}:
  a program maps @{term Z} to a random process and a random stopping time, and a
  formula maps @{term Z} to a random variable. This theory states that semantics on
  raw functions and shows that the pointwise representation used in \<^verbatim>\<open>SHP\<close>
  and \<^verbatim>\<open>SdL\<close> corresponds to it: the carriers are in bijection, and each
  operator commutes with the bijection. \<close>

subsection \<open> Programs \<close>

definition wb_SHP_Platzer :: "(('a \<rightharpoonup> 's) \<Rightarrow> ((real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> ereal))) \<Rightarrow> bool" where
"wb_SHP_Platzer \<alpha> \<equiv> (\<forall>Z \<omega>. snd (\<alpha> Z) \<omega> \<ge> 0
           \<and> (Z \<omega> = None \<longrightarrow> (\<forall>t. fst (\<alpha> Z) t \<omega> = None) \<and> snd (\<alpha> Z) \<omega> = 0)
           \<and> (\<forall>t. fst (\<alpha> Z) t \<omega> = fst (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) t \<omega>)
           \<and> snd (\<alpha> Z) \<omega> = snd (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) \<omega>)"

definition \<psi> :: "(('a \<Rightarrow> 'b option)
    \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'b option) \<times> ('a \<Rightarrow> ereal))
   \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> (real \<Rightarrow> 'b option) \<times> ereal" where
"\<psi> \<alpha> k \<omega> \<equiv> let \<alpha>_val = \<alpha> (\<lambda>x \<in> {\<omega>}. Some k)
              in (\<lambda>t. (fst \<alpha>_val) t \<omega>, (snd \<alpha>_val) \<omega>)"

definition \<phi> :: "('b \<Rightarrow> 'a \<Rightarrow> (real \<Rightarrow> 'b option) \<times> ereal)
   \<Rightarrow> ('a \<Rightarrow> 'b option)
      \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'b option) \<times> ('a \<Rightarrow> ereal)" where
"\<phi> \<alpha> Z \<equiv> let \<alpha>_val = (\<lambda>\<omega>. case Z \<omega> of Some k \<Rightarrow> \<alpha> k \<omega> | None \<Rightarrow> (\<lambda>_. None, 0))
                in (\<lambda>t \<omega>. fst (\<alpha>_val \<omega>) t, \<lambda>\<omega>. snd (\<alpha>_val \<omega>))"

text_raw\<open>\DefineSnippet{wb_SHP_bij}{\<close>
lemma wb_SHP_bij: "bij_betw \<phi> (Collect wb_SHP) (Collect wb_SHP_Platzer)"
text_raw \<open>}%EndSnippet\<close>
proof (rule bij_betwI)
  show "\<psi> \<in> Collect wb_SHP_Platzer \<rightarrow> Collect wb_SHP"
    unfolding wb_SHP_Platzer_def wb_SHP_def \<psi>_def by auto
  show "\<phi> \<in> Collect wb_SHP \<rightarrow> Collect wb_SHP_Platzer"
    unfolding wb_SHP_Platzer_def wb_SHP_def \<phi>_def by (simp split: option.split)
  show "\<And>x. x \<in> Collect wb_SHP_Platzer \<Longrightarrow> \<phi> (\<psi> x) = x"
    unfolding wb_SHP_Platzer_def \<phi>_def \<psi>_def
    apply (safe intro!: ext)
    apply (erule_tac x=Z in allE)
     apply (auto simp: prod_eq_iff intro!: ext split: option.split)[1]
       apply (smt (verit) fst_conv snd_conv restrict_ext singletonD)+
    done
  show "\<And>y. y \<in> Collect wb_SHP \<Longrightarrow> \<psi> (\<phi> y) = y"
    unfolding wb_SHP_def \<psi>_def \<phi>_def by simp
qed

text \<open> Platzer's program operators, on raw functions. \<close>

definition P_discrete :: "(('a \<rightharpoonup> 's) \<Rightarrow> ('a \<rightharpoonup> 's))
    \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> (real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> ereal)" where
"P_discrete f Z = (\<lambda>_ \<omega>. if Z \<omega> = None then None else f (restrict Z {\<omega>}) \<omega>, \<lambda>_. 0)"

definition P_assign :: "'s subst \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> (real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> ereal)" where
"P_assign \<sigma> = P_discrete (\<lambda>Z \<omega>. map_option \<sigma> (Z \<omega>))"

definition P_rand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> ('a \<Rightarrow> 'b)
    \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> (real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> ereal)" where
"P_rand_assign l X = P_discrete (\<lambda>Z \<omega>. map_option (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>)) (Z \<omega>))"

definition P_test :: "('s \<Rightarrow> bool) \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> (real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> ereal)" where
"P_test H = P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>x. if H x then Some x else None))"

definition P_oplus where
"P_oplus x \<alpha> \<beta> Z = (let (proc_\<alpha>, stop_\<alpha>) = \<alpha> Z;
                        (proc_\<beta>, stop_\<beta>) = \<beta> Z
                     in (\<lambda>t \<omega>. if U \<omega> \<le> x then proc_\<alpha> t \<omega> else proc_\<beta> t \<omega>,
                         \<lambda>\<omega>. if U \<omega> \<le> x then stop_\<alpha> \<omega> else stop_\<beta> \<omega>))"

definition P_seq where
"P_seq \<alpha> \<beta> Z = (let (proc_\<alpha>, stop_\<alpha>) = \<alpha> Z
                  in (\<lambda>t \<omega>. if ereal t < stop_\<alpha> \<omega>
                              then proc_\<alpha> t \<omega>
                              else fst (\<beta> (proc_\<alpha> (real_of_ereal (stop_\<alpha> \<omega>))))
                                     (t - real_of_ereal (stop_\<alpha> \<omega>)) \<omega>,
                      \<lambda>\<omega>. stop_\<alpha> \<omega> + snd (\<beta> (proc_\<alpha> (real_of_ereal (stop_\<alpha> \<omega>)))) \<omega>))"

definition P_cond where
"P_cond b \<alpha> \<beta> Z = (\<lambda>t \<omega>. if map_option b (Z \<omega>) = Some True then fst (\<alpha> Z) t \<omega> else fst (\<beta> Z) t \<omega>,
                    \<lambda>\<omega>. if map_option b (Z \<omega>) = Some True then snd (\<alpha> Z) \<omega> else snd (\<beta> Z) \<omega>)"

primrec P_pow where
"P_pow 0 \<alpha> = P_test (\<lambda>_. True)" |
"P_pow (Suc n) \<alpha> = P_seq \<alpha> (P_pow n \<alpha>)"

definition P_last where
"P_last \<alpha> Z t \<omega> n \<longleftrightarrow>
   ereal t \<le> snd (P_pow n \<alpha> Z) \<omega> \<and> fst (P_pow n \<alpha> Z) t \<omega> \<noteq> None \<and>
   ereal t \<le> snd (P_pow (Suc n) \<alpha> Z) \<omega> \<and> fst (P_pow (Suc n) \<alpha> Z) t \<omega> = None"

definition P_star where
"P_star \<alpha> Z = (\<lambda>t \<omega>. if \<exists>n. ereal t < snd (P_pow n \<alpha> Z) \<omega>
                          then fst (P_pow (LEAST n. ereal t < snd (P_pow n \<alpha> Z) \<omega>) \<alpha> Z) t \<omega>
                          else if \<exists>n. P_last \<alpha> Z t \<omega> n
                          then fst (P_pow (LEAST n. P_last \<alpha> Z t \<omega> n) \<alpha> Z) t \<omega>
                          else None,
                  \<lambda>\<omega>. \<Squnion>n. snd (P_pow n \<alpha> Z) \<omega>)"

text \<open> The operators of \<^verbatim>\<open>SHP\<close> commute with @{const \<phi>}. \<close>

lemma \<phi>_discrete_SHP:
  "\<phi> (dest_SHP (discrete_SHP f)) = P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>k. f k \<omega>))"
  by (auto simp: \<phi>_def P_discrete_def discrete_SHP.rep_eq split: option.split intro!: ext)

lemma \<phi>_assign: "\<phi> (dest_SHP (SHP_assign \<sigma>)) = P_assign \<sigma>"
  by (auto simp: SHP_assign_def P_assign_def \<phi>_discrete_SHP P_discrete_def
           split: option.split intro!: ext)

lemma \<phi>_rand_assign: "\<phi> (dest_SHP (SHP_rand_assign l X)) = P_rand_assign l X"
  by (auto simp: SHP_rand_assign_def P_rand_assign_def \<phi>_discrete_SHP P_discrete_def
           split: option.split intro!: ext)

lemma \<phi>_test: "\<phi> (dest_SHP (SHP_test H)) = P_test H"
  by (auto simp: SHP_test_def P_test_def \<phi>_discrete_SHP P_discrete_def
           split: option.split intro!: ext)

lemma \<phi>_oplus:
  "\<phi> (dest_SHP (SHP_oplus x \<alpha> \<beta>)) = P_oplus x (\<phi> (dest_SHP \<alpha>)) (\<phi> (dest_SHP \<beta>))"
  by (auto simp: \<phi>_def P_oplus_def SHP_oplus.rep_eq split: option.split intro!: ext)

lemma \<phi>_seq:
  "\<phi> (dest_SHP (SHP_seq \<alpha> \<beta>)) = P_seq (\<phi> (dest_SHP \<alpha>)) (\<phi> (dest_SHP \<beta>))"
  by (auto simp: \<phi>_def P_seq_def SHP_seq.rep_eq case_prod_beta
           split: option.split intro!: ext)

lemma \<phi>_cond:
  "\<phi> (dest_SHP (SHP_cond b \<alpha> \<beta>)) = P_cond b (\<phi> (dest_SHP \<alpha>)) (\<phi> (dest_SHP \<beta>))"
  by (auto simp: \<phi>_def P_cond_def SHP_cond.rep_eq split: option.split intro!: ext)

lemma \<phi>_pow:
  "\<phi> (dest_SHP (SHP_pow n \<alpha>)) = P_pow n (\<phi> (dest_SHP \<alpha>))"
  by (induction n) (simp_all add: \<phi>_test \<phi>_seq)

lemma \<phi>_star:
  "\<phi> (dest_SHP (SHP_star \<alpha>)) = P_star (\<phi> (dest_SHP \<alpha>))"
  unfolding P_star_def P_last_def \<phi>_pow[symmetric] SHP_star_rep loop_last_def
  apply (rule ext)
  apply (auto simp: \<phi>_def fun_eq_iff SHP_time.rep_eq SHP_process.rep_eq split: option.splits)
  done

subsection \<open> Formulas \<close>

definition \<zeta> :: "(('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> ereal) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> ereal" where
"\<zeta> f k \<omega> = f (\<lambda>x \<in> {\<omega>}. Some k) \<omega>"

definition wb_SdL :: "(('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> ereal) \<Rightarrow> bool" where
"wb_SdL f = (\<forall>Z \<omega>. (Z \<omega> = None \<longrightarrow> f Z \<omega> = 0) \<and>
            f Z \<omega> = f (\<lambda>x\<in>{\<omega>}. Z x) \<omega>)"

definition \<xi> :: "('s \<Rightarrow> 'a \<Rightarrow> ereal) \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> ereal" where
"\<xi> f Z \<omega> = (case Z \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f x \<omega>)"

text_raw \<open>\DefineSnippet{wb_SdL_bij}{\<close>
lemma wb_SdL_bij: "bij_betw \<xi> UNIV (Collect wb_SdL)"
text_raw \<open>}%EndSnippet\<close>
  apply (rule bij_betwI[where g=\<zeta>])
  unfolding \<xi>_def wb_SdL_def \<zeta>_def apply simp_all
  apply (auto split: option.split intro!: ext)
  apply (metis (mono_tags) restrict_ext singletonD)
  done

text \<open> Platzer's formula operators, on raw functions. \<close>

definition P_fun :: "('s \<Rightarrow> real) \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> ereal" where
"P_fun P Z \<omega> = (case Z \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> P x)"

definition P_iverson :: "('s \<Rightarrow> bool) \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> ereal" where
"P_iverson H Z \<omega> = (if map_option H (Z \<omega>) = Some True then 1 else 0)"

definition P_fdia where
"P_fdia \<alpha> f Z \<omega> = (\<Squnion> {f (fst (\<alpha> Z) t) \<omega> | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> Z) \<omega>})"

text \<open> The order and the pointwise algebra correspond. \<close>

lemma \<xi>_less_eq: "f \<le> g \<longleftrightarrow> (\<forall>Z \<omega>. \<xi> (app_sdl f) Z \<omega> \<le> \<xi> (app_sdl g) Z \<omega>)"
proof
  show "f \<le> g \<Longrightarrow> \<forall>Z \<omega>. \<xi> (app_sdl f) Z \<omega> \<le> \<xi> (app_sdl g) Z \<omega>"
    by (auto simp: \<xi>_def less_eq_sdl.rep_eq le_fun_def split: option.split)
  assume "\<forall>Z \<omega>. \<xi> (app_sdl f) Z \<omega> \<le> \<xi> (app_sdl g) Z \<omega>"
  then have "app_sdl f k \<omega> \<le> app_sdl g k \<omega>" for k \<omega>
    by (erule_tac x="\<lambda>_. Some k" in allE) (simp add: \<xi>_def)
  then show "f \<le> g"
    by (rule SdL_leqI)
qed

lemma \<xi>_plus: "\<xi> (app_sdl (f + g)) Z \<omega> = \<xi> (app_sdl f) Z \<omega> + \<xi> (app_sdl g) Z \<omega>"
  and \<xi>_minus: "\<xi> (app_sdl (f - g)) Z \<omega> = \<xi> (app_sdl f) Z \<omega> - \<xi> (app_sdl g) Z \<omega>"
  and \<xi>_uminus: "\<xi> (app_sdl (- f)) Z \<omega> = - \<xi> (app_sdl f) Z \<omega>"
  and \<xi>_times: "\<xi> (app_sdl (f * g)) Z \<omega> = \<xi> (app_sdl f) Z \<omega> * \<xi> (app_sdl g) Z \<omega>"
  and \<xi>_scaleR: "\<xi> (app_sdl (r *\<^sub>R f)) Z \<omega> = ereal r * \<xi> (app_sdl f) Z \<omega>"
  and \<xi>_sup: "\<xi> (app_sdl (f \<squnion> g)) Z \<omega> = max (\<xi> (app_sdl f) Z \<omega>) (\<xi> (app_sdl g) Z \<omega>)"
  and \<xi>_inf: "\<xi> (app_sdl (f \<sqinter> g)) Z \<omega> = min (\<xi> (app_sdl f) Z \<omega>) (\<xi> (app_sdl g) Z \<omega>)"
  and \<xi>_zero: "\<xi> (app_sdl 0) Z \<omega> = 0"
  by (simp_all add: \<xi>_def plus_sdl.rep_eq minus_sdl.rep_eq uminus_sdl.rep_eq times_sdl.rep_eq
                    scaleR_sdl.rep_eq sup_sdl.rep_eq inf_sdl.rep_eq zero_sdl.rep_eq
               split: option.split)

lemma \<xi>_SdL_fun: "\<xi> (app_sdl (SdL_fun P)) = P_fun P"
  by (auto simp: \<xi>_def P_fun_def SdL_fun.rep_eq split: option.split intro!: ext)

lemma \<xi>_iverson: "\<xi> (app_sdl (iverson H)) = P_iverson H"
  by (auto simp: \<xi>_def P_iverson_def iverson.rep_eq split: option.split intro!: ext)

text \<open> The diamond corresponds. \<close>

lemma \<xi>_fdia:
  "\<xi> (app_sdl (SdL_fdia \<alpha> f)) = P_fdia (\<phi> (dest_SHP \<alpha>)) (\<xi> (app_sdl f))"
proof (intro ext)
  fix Z \<omega>
  show "\<xi> (app_sdl (SdL_fdia \<alpha> f)) Z \<omega> = P_fdia (\<phi> (dest_SHP \<alpha>)) (\<xi> (app_sdl f)) Z \<omega>"
  proof (cases "Z \<omega>")
    case None
    then have "{\<xi> (app_sdl f) (fst (\<phi> (dest_SHP \<alpha>) Z) t) \<omega> |t. 0 \<le> t \<and> ereal t \<le> snd (\<phi> (dest_SHP \<alpha>) Z) \<omega>}
               = {0}"
      by (auto simp: \<phi>_def \<xi>_def)
    with None show ?thesis
      by (simp add: \<xi>_def P_fdia_def)
  next
    case (Some k)
    then show ?thesis
      by (simp add: \<xi>_def P_fdia_def \<phi>_def SdL_fdia.rep_eq)
  qed
qed

end

theory SHP_Platzer
  imports "Shallow_Expressions_Z.Shallow_Expressions_Z" "HOL-Library.Indicator_Function"
begin

unbundle lattice_syntax

definition wb_SHP :: "(('a \<rightharpoonup> 's) \<Rightarrow> ((real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> real))) \<Rightarrow> bool" where
"wb_SHP \<alpha> \<equiv> (\<forall>Z \<omega>. snd (\<alpha> Z) \<omega> \<ge> 0
           \<and> (Z \<omega> = None \<longrightarrow> (\<forall>t. fst (\<alpha> Z) t \<omega> = None) \<and> snd (\<alpha> Z) \<omega> = 0)
           \<and> (\<forall>t. fst (\<alpha> Z) t \<omega> = fst (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) t \<omega>)
           \<and> snd (\<alpha> Z) \<omega> = snd (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) \<omega>)"

definition wb_SHP_alt :: "('s \<Rightarrow> 'a \<Rightarrow> (real \<rightharpoonup> 's) \<times> real) \<Rightarrow> bool" where
"wb_SHP_alt \<alpha> \<equiv> \<forall>k \<omega>. snd (\<alpha> k \<omega>) \<ge> 0"

definition \<psi> :: "(('a \<Rightarrow> 'b option)
    \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'b option) \<times> ('a \<Rightarrow> real))
   \<Rightarrow> 'b \<Rightarrow> 'a \<Rightarrow> (real \<Rightarrow> 'b option) \<times> real" where
"\<psi> \<alpha> k \<omega> \<equiv> let \<alpha>_val = \<alpha> (\<lambda>x \<in> {\<omega>}. Some k)
              in (\<lambda>t. (fst \<alpha>_val) t \<omega>, (snd \<alpha>_val) \<omega>)"

definition \<phi> :: "('b \<Rightarrow> 'a \<Rightarrow> (real \<Rightarrow> 'b option) \<times> real)
   \<Rightarrow> ('a \<Rightarrow> 'b option)
      \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 'b option) \<times> ('a \<Rightarrow> real)" where
"\<phi> \<alpha> Z \<equiv> let \<alpha>_val = (\<lambda>\<omega>. case Z \<omega> of Some k \<Rightarrow> \<alpha> k \<omega> | None \<Rightarrow> (\<lambda>_. None, 0))
                in (\<lambda>t \<omega>. fst (\<alpha>_val \<omega>) t, \<lambda>\<omega>. snd (\<alpha>_val \<omega>))"


text_raw \<open>\DefineSnippet{wb_SHP_bij}{\<close>
lemma wb_SHP_bij: "bij_betw \<phi> (Collect wb_SHP_alt) (Collect wb_SHP)"
text_raw \<open>}%EndSnippet\<close>
proof (rule bij_betwI)
  show "\<psi> \<in> Collect wb_SHP \<rightarrow> Collect wb_SHP_alt"
    unfolding wb_SHP_def wb_SHP_alt_def \<psi>_def by auto
  show "\<phi> \<in> Collect wb_SHP_alt \<rightarrow> Collect wb_SHP"
    unfolding wb_SHP_def wb_SHP_alt_def \<phi>_def by (simp split: option.split)
  show "\<And>x. x \<in> Collect wb_SHP \<Longrightarrow> \<phi> (\<psi> x) = x"
    unfolding wb_SHP_def \<phi>_def \<psi>_def
    apply (safe intro!: ext)
    apply (erule_tac x=Z in allE)
     apply (auto simp: prod_eq_iff intro!: ext split: option.split)[1]
       apply (smt (verit) fst_conv snd_conv restrict_ext singletonD)+
    done
  show "\<And>y. y \<in> Collect wb_SHP_alt \<Longrightarrow> \<psi> (\<phi> y) = y"
    unfolding wb_SHP_alt_def \<psi>_def \<phi>_def by simp
qed

lemma wb_SHP_I[intro!]:
  assumes "\<And>Z \<omega>. Z \<omega> = None \<Longrightarrow> (\<And>t. fst (\<alpha> Z) t \<omega> = None)"
  assumes "\<And>Z \<omega>. Z \<omega> = None \<Longrightarrow> snd (\<alpha> Z) \<omega> = 0"
      and "\<And>Z \<omega>. snd (\<alpha> Z) \<omega> \<ge> 0"
      and "\<And>Z \<omega> t. fst (\<alpha> Z) t \<omega> = fst (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) t \<omega>"
      and "\<And>Z \<omega>. snd (\<alpha> Z) \<omega> = snd (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) \<omega>"
  shows "wb_SHP \<alpha>"
  unfolding wb_SHP_def using assms by force

lemma
  assumes "wb_SHP \<alpha>"
  shows wb_SHP_D1[dest]: "Z \<omega> = None \<Longrightarrow> fst (\<alpha> Z) t \<omega> = None"
    and wb_SHP_D2[dest]: "snd (\<alpha> Z) \<omega> \<ge> 0"
    and wb_SHP_D3[dest]: "\<And>Z \<omega> t. fst (\<alpha> Z) t \<omega> = fst (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) t \<omega>"
    and wb_SHP_D4[dest]: "\<And>Z \<omega>. snd (\<alpha> Z) \<omega> = snd (\<alpha> (\<lambda>\<omega>' \<in> {\<omega>}. Z \<omega>')) \<omega>"
  using assms unfolding wb_SHP_def by auto

typedef ('a, 's) shp = "{\<alpha> :: ('a \<rightharpoonup> 's) \<Rightarrow> ((real \<Rightarrow> 'a \<rightharpoonup> 's) \<times> ('a \<Rightarrow> real)). wb_SHP \<alpha>}"
  morphisms dest_SHP mk_SHP
  by (auto simp: wb_SHP_def intro: exI[where x="(\<lambda>_. (\<lambda>_ _. None, \<lambda>_. 0))"])

setup_lifting type_definition_shp

lift_definition SHP_process :: "('a, 's) shp \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> (real \<Rightarrow> 'a \<rightharpoonup> 's)" is
"\<lambda>\<alpha> Z. fst (dest_SHP \<alpha> Z)" .

lift_definition SHP_time :: "('a, 's) shp \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> ('a \<Rightarrow> real)" is
"\<lambda>\<alpha> Z. snd (dest_SHP \<alpha> Z)" .

lemma SHP_process_mk_SHP [simp]: "wb_SHP (\<lambda>Z. (f Z, g))
   \<Longrightarrow> SHP_process (mk_SHP (\<lambda>Z. (f Z, g))) Z = f Z"
  by (simp add: SHP_process_def mk_SHP_inverse)

lemma SHP_time_mk_SHP [simp]: assumes "wb_SHP (\<lambda>Z. (f Z, g Z))"
  shows "SHP_time (mk_SHP (\<lambda>Z. (f Z, g Z))) Z = g Z"
  by (simp add: SHP_time.rep_eq assms mk_SHP_inverse)

lemma SHP_process_undefined[simp]:
  assumes "Z \<omega> = None"
  shows "SHP_process \<alpha> Z t \<omega> = None"
  using assms by (transfer, metis dest_SHP mem_Collect_eq wb_SHP_D1)

lemma SHP_time_nonneg[simp]: "SHP_time \<alpha> Z \<omega> \<ge> 0"
  apply transfer
  using dest_SHP wb_SHP_D2 by fast

lift_definition discrete_SHP :: "(('a \<rightharpoonup> 's) \<Rightarrow> ('a \<rightharpoonup> 's)) \<Rightarrow> ('a, 's) shp" is
"\<lambda>f Z. (\<lambda>_ \<omega>. if Z \<omega> = None then None else f (restrict Z {\<omega>}) \<omega>, \<lambda>_. 0)"
  by (rule wb_SHP_I; simp)

definition wb_discrete_SHP :: "(('a \<rightharpoonup> 's) \<Rightarrow> ('a \<rightharpoonup> 's)) \<Rightarrow> bool" where
"wb_discrete_SHP f \<equiv> (\<forall>Z \<omega>. (Z \<omega> = None \<longrightarrow> f Z \<omega> = None)
                      \<and> f Z \<omega> = f (restrict Z {\<omega>}) \<omega>)"

lemma wb_discrete_SHP_I[intro]:
  assumes "\<And>Z \<omega>. Z \<omega> = None \<Longrightarrow> f Z \<omega> = None"
      and "\<And>Z \<omega>. f Z \<omega> = f (restrict Z {\<omega>}) \<omega>"
    shows "wb_discrete_SHP f"
  using assms by (simp add: wb_discrete_SHP_def)

lemma
  assumes "wb_discrete_SHP f"
  shows wb_discrete_SHP_D1: "Z \<omega> = None \<Longrightarrow> f Z \<omega> = None"
    and wb_discrete_SHP_D2: "f Z \<omega> = f (restrict Z {\<omega>}) \<omega>"
  using assms unfolding wb_discrete_SHP_def by blast+

lemma SHP_process_discrete_SHP [simp]: 
  assumes "wb_discrete_SHP f"
  shows "SHP_process (discrete_SHP f) Z = (\<lambda>_. f Z)"
proof -
  have "SHP_process (discrete_SHP f) Z = (\<lambda>_ \<omega>. if Z \<omega> = None then None else f (restrict Z {\<omega>}) \<omega>)"
    by (simp add: SHP_process.rep_eq discrete_SHP.rep_eq)
  also have "... = (\<lambda>_. f Z)"
    using assms by (intro ext, simp split: if_split add: wb_discrete_SHP_def)
  finally show ?thesis .
qed

lemma SHP_time_discrete_SHP [simp]: "SHP_time (discrete_SHP P) Z = (\<lambda>_. 0)"
  by (simp add: SHP_time_def discrete_SHP.rep_eq)

definition SHP_assign :: "'s subst \<Rightarrow> ('a, 's) shp" where
"SHP_assign \<sigma> \<equiv> discrete_SHP (\<lambda>Z \<omega>. map_option \<sigma> (Z \<omega>))"

lemma SHP_assign_wb[simp]: "wb_discrete_SHP (\<lambda>Z \<omega>. map_option \<sigma> (Z \<omega>))"
  by auto

lemma SHP_assign_process [simp]: "SHP_process (SHP_assign \<sigma>) Z = (\<lambda>t \<omega>. map_option \<sigma> (Z \<omega>))"
  by (simp add: SHP_assign_def)

lemma SHP_assign_time [simp]: "SHP_time (SHP_assign \<sigma>) Z = (\<lambda>_. 0)"
  by (simp add: SHP_assign_def)

definition SHP_rand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a, 's) shp" where
"SHP_rand_assign l X \<equiv> discrete_SHP (\<lambda>Z \<omega>. map_option (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>)) (Z \<omega>))"

lemma SHP_rand_assign_process [simp]:
  "SHP_process (SHP_rand_assign l X) Z = (\<lambda>t \<omega>. map_option (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>)) (Z \<omega>))"
  by (simp add: SHP_rand_assign_def wb_discrete_SHP_def)

lemma SHP_rand_assign_time [simp]: "SHP_time (SHP_rand_assign l X) Z = (\<lambda>_. 0)"
  by (simp add: SHP_rand_assign_def)

definition SHP_test :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
"SHP_test H \<equiv> discrete_SHP (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>x. if H x then Some x else None))"

lemma SHP_test_wb[simp]: "wb_discrete_SHP (\<lambda>Z \<omega>. Option.bind (Z \<omega>) f)"
  by (simp add: wb_discrete_SHP_def)

(* U is a family of uniform variables on [0,1] which are iid *)
consts U :: "'a \<Rightarrow> real"

lift_definition SHP_oplus :: "real \<Rightarrow> ('a, 's) shp \<Rightarrow> real \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp"
  (infixl "(\<oplus>\<^sub>S)" 55) is
"\<lambda>x \<alpha> y \<beta>. (\<lambda>Z. let (proc_\<alpha>, stop_\<alpha>) = \<alpha> Z;
                    (proc_\<beta>, stop_\<beta>) = \<beta> Z
                 in (\<lambda>t. (\<lambda>\<omega>. if U \<omega> \<le> x then (proc_\<alpha> t) \<omega>
                                          else (proc_\<beta> t) \<omega>),
                             \<lambda>\<omega>. if U \<omega> \<le> x then stop_\<alpha> \<omega> else stop_\<beta> \<omega>))"
  apply (rule wb_SHP_I)
   apply (smt (verit) case_prod_beta' fst_conv wb_SHP_D1)
   apply (simp add: case_prod_beta wb_SHP_def)
  apply (simp add: split_beta wb_SHP_D2)
  apply (smt (z3) wb_SHP_D3 case_prod_beta' fst_conv)
  apply (smt (z3) wb_SHP_D4 case_prod_beta' snd_conv)
  done

lift_definition SHP_seq :: "('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" (infixl "(;;)" 65) is
"\<lambda>\<alpha> \<beta>. (\<lambda>Z. let (proc_\<alpha>, stop_\<alpha>) = \<alpha> Z
              in (\<lambda>t. (\<lambda>\<omega>.
                if t < stop_\<alpha> \<omega>
                  then (proc_\<alpha> t) \<omega>
                  else (fst (\<beta> ((proc_\<alpha> (stop_\<alpha> \<omega>)))) (t - stop_\<alpha> \<omega>)) \<omega>),
              \<lambda>\<omega>. stop_\<alpha> \<omega> + snd (\<beta> ((proc_\<alpha> (stop_\<alpha> \<omega>)))) \<omega>))"
  apply (rule wb_SHP_I)
     apply (simp_all add: case_prod_beta wb_SHP_def)
   apply (metis (no_types, lifting) restrict_ext singletonD)+
  done

primrec SHP_pow :: "nat \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_pow 0 _ = SHP_test (\<lambda>_. True)" |
"SHP_pow (Suc n) \<alpha> = \<alpha> ;; (SHP_pow n \<alpha>)"

(* TODO: process part of this *)
definition SHP_star :: "('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_star \<alpha> = mk_SHP (\<lambda>Z. (\<lambda>t. (\<lambda>\<omega>. None),
              \<lambda>\<omega>. Lim sequentially (\<lambda>n. SHP_time (SHP_pow n \<alpha>) Z \<omega>)))"

type_synonym ('a, 's) SDE = "(real \<Rightarrow> 's subst) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp"

consts SDE :: "(real \<Rightarrow> 's subst) \<comment> \<open> Drift \<close>
            \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> 's) \<comment> \<open> Noise \<close>
            \<Rightarrow> ('s \<Rightarrow> bool) \<comment> \<open> Boundary \<close>
            \<Rightarrow> ('a, 's) shp"

end

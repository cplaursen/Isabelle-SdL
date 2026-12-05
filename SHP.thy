theory SHP
  imports "Shallow_Expressions_Z.Shallow_Expressions_Z" "HOL-Library.Indicator_Function" "HOL-Library.Extended_Real"
begin

unbundle lattice_syntax

text_raw\<open>\DefineSnippet{wb_SHP}{\<close>
definition wb_SHP :: "('s \<Rightarrow> 'a \<Rightarrow> (real \<rightharpoonup> 's) \<times> ereal) \<Rightarrow> bool" where
"wb_SHP \<alpha> \<equiv> \<forall>k \<omega>. snd (\<alpha> k \<omega>) \<ge> 0"
text_raw\<open>}%EndSnippet\<close>

lemma wb_SHP_I[intro!]:
  assumes "\<And>k \<omega>. snd (\<alpha> k \<omega>) \<ge> 0"
  shows "wb_SHP \<alpha>"
  unfolding wb_SHP_def using assms by blast

lemma wb_SHP_D:
  assumes "wb_SHP \<alpha>" shows "snd (\<alpha> k \<omega>) \<ge> 0"
  using assms unfolding wb_SHP_def by auto

text_raw\<open>\DefineSnippet{typdef_shp}{\<close>
typedef ('a, 's) shp = "{\<alpha> :: 's \<Rightarrow> 'a \<Rightarrow> ((real \<rightharpoonup> 's) \<times> ereal). wb_SHP \<alpha>}"
  morphisms dest_SHP mk_SHP

text_raw \<open>}%EndSnippet\<close>
  by (auto simp: wb_SHP_def intro: exI[where x="(\<lambda>_ _. (\<lambda>_. None, 0))"])

setup_lifting type_definition_shp

declare [[coercion dest_SHP]]

lift_definition SHP_process :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> (real \<Rightarrow> 'a \<rightharpoonup> 's)" is
"\<lambda>\<alpha> k. (\<lambda>t \<omega>. fst (\<alpha> k \<omega>) t)" .

lift_definition SHP_time :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> ('a \<Rightarrow> ereal)" is
"\<lambda>\<alpha> k. (\<lambda>\<omega>. snd (\<alpha> k \<omega>))" .

lemma SHP_time_nonneg[simp]: "SHP_time \<alpha> k \<omega> \<ge> 0"
  apply transfer
  using dest_SHP wb_SHP_D by fast

text_raw\<open>\DefineSnippet{discrete_SHP}{\<close>
lift_definition discrete_SHP :: "('s \<Rightarrow> 'a \<rightharpoonup> 's) \<Rightarrow> ('a, 's) shp" is
"\<lambda>f k \<omega>. (\<lambda>_. f k \<omega>, 0)"
  text_raw\<open>}%EndSnippet\<close>
  by (rule wb_SHP_I; simp)

text_raw \<open>\DefineSnippet{SHP_process_discrete_SHP}{\<close>
lemma SHP_process_discrete_SHP [simp]: "SHP_process (discrete_SHP f) k = (\<lambda>_. f k)"
  text_raw \<open>}%EndSnippet\<close>
  by (simp add: SHP_process_def discrete_SHP.rep_eq)

lemma SHP_time_discrete_SHP [simp]: "SHP_time (discrete_SHP P) k = (\<lambda>_. 0)"
  by (simp add: SHP_time_def discrete_SHP.rep_eq)

text_raw \<open>\DefineSnippet{SHP_assign}{\<close>
definition SHP_assign :: "'s subst \<Rightarrow> ('a, 's) shp" where
"SHP_assign \<sigma> \<equiv> discrete_SHP (\<lambda>k \<omega>. Some (\<sigma> k))"
text_raw \<open>}%EndSnippet\<close>

lemma SHP_process_assign: "SHP_process (SHP_assign \<sigma>) k = (\<lambda>_ _. Some (\<sigma> k))"
  unfolding SHP_assign_def by simp

lemma SHP_assign_time [simp]: "SHP_time (SHP_assign \<sigma>) k = (\<lambda>_. 0)"
  by (simp add: SHP_assign_def)

text_raw \<open>\DefineSnippet{SHP_rand_assign}{\<close>
definition SHP_rand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a, 's) shp" where
"SHP_rand_assign l X \<equiv> discrete_SHP (\<lambda>k \<omega>. Some (put\<^bsub>l\<^esub> k (X \<omega>)))"
text_raw \<open>}%EndSnippet\<close>

lemma SHP_rand_assign_process [simp]:
  "SHP_process (SHP_rand_assign l X) k = (\<lambda>t \<omega>. Some (put\<^bsub>l\<^esub> k (X \<omega>)))"
  by (simp add: SHP_rand_assign_def)

lemma SHP_rand_assign_time [simp]: "SHP_time (SHP_rand_assign l X) k = (\<lambda>_. 0)"
  by (simp add: SHP_rand_assign_def)

text_raw \<open>\DefineSnippet{SHP_test}{\<close>
definition SHP_test :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" where
"SHP_test H \<equiv> discrete_SHP (\<lambda>x \<omega>. if H x then Some x else None)"
text_raw \<open>}%EndSnippet\<close>

(* U is a family of uniform variables on [0,1] which are iid *)
consts U :: "'a \<Rightarrow> real"

text_raw \<open>\DefineSnippet{SHP_oplus}{\<close>
lift_definition SHP_oplus :: "real \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp"
  (infixl "(\<oplus>\<^sub>S)" 55) is
"\<lambda>x \<alpha> \<beta>. (\<lambda>k \<omega>. if U \<omega> \<le> x then \<alpha> k \<omega> else \<beta> k \<omega>)"
text_raw \<open>}%EndSnippet\<close>
  apply (rule wb_SHP_I)
    apply (simp add: case_prod_beta wb_SHP_def)
  done

text_raw \<open>\DefineSnippet{SHP_seq}{\<close>
lift_definition SHP_seq :: "('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" (infixl "(;)" 65) is
"\<lambda>\<alpha> \<beta>. (\<lambda>k \<omega>. let (proc_\<alpha>, stop_\<alpha>) = \<alpha> k \<omega>
              in ((\<lambda>t. if ereal t < stop_\<alpha>
                    then proc_\<alpha> t
                    else (case proc_\<alpha> (real_of_ereal stop_\<alpha>) of
                            None \<Rightarrow> None
                          | Some k' \<Rightarrow> fst (\<beta> k' \<omega>) (t - real_of_ereal stop_\<alpha>))),
                  stop_\<alpha> + (case proc_\<alpha> (real_of_ereal stop_\<alpha>) of
                                None \<Rightarrow> 0
                              | Some k' \<Rightarrow> snd (\<beta> k' \<omega>))))"
text_raw \<open>}%EndSnippet\<close>
  by (simp add: case_prod_beta wb_SHP_def split: option.splits)

lift_definition SHP_cond :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" is
"\<lambda>b \<alpha> \<beta>. (\<lambda>k. if b k then \<alpha> k else \<beta> k)"
  by (simp add: wb_SHP_def)

text_raw \<open>\DefineSnippet{SHP_pow}{\<close>
primrec SHP_pow :: "nat \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_pow 0 _ = SHP_test (\<lambda>_. True)" |
"SHP_pow (Suc n) \<alpha> = \<alpha> ; (SHP_pow n \<alpha>)"
text_raw \<open>}%EndSnippet\<close>

text \<open> The body of a loop blocks if it stops at once without a state. \<close>

definition SHP_blocks :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"SHP_blocks \<alpha> k \<omega> \<longleftrightarrow> SHP_time \<alpha> k \<omega> = 0 \<and> SHP_process \<alpha> k 0 \<omega> = None"

text \<open> At time @{term t}, the @{term n}-th power is the last one taken: it reaches @{term t}
  with a state, and the next power reaches @{term t} without one. \<close>

definition loop_last :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
"loop_last \<alpha> k \<omega> t n \<longleftrightarrow>
   ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega> \<and> SHP_process (SHP_pow n \<alpha>) k t \<omega> \<noteq> None \<and>
   ereal t \<le> SHP_time (SHP_pow (Suc n) \<alpha>) k \<omega> \<and> SHP_process (SHP_pow (Suc n) \<alpha>) k t \<omega> = None"

text \<open> Iteration. At time @{term t}, @{term "SHP_star \<alpha>"} follows the least power of
  @{term \<alpha>} whose stop time lies strictly beyond @{term t}. At an iteration boundary,
  where @{term t} is the stop time of the @{term n}-th power, this is a later power,
  which has already moved on from the end state of the @{term n}-th power, so the
  trajectory is right-continuous whenever the powers are. If no power runs strictly
  beyond @{term t}, then @{term t} is the largest stop time, attained by some power; there
  the loop ends where its body blocks: it is in the state of the last iteration actually
  taken, the power that reaches @{term t} with a state while the next power reaches
  @{term t} without one (@{const loop_last}). If the body never blocks at @{term t}
  (a final instant with infinitely many instantaneous iterations, or an idle body) or
  past every power (a Zeno limit), the loop is undefined there. Its stop time is the
  supremum of the powers' stop times, which is @{term \<infinity>} for a loop that runs
  forever. See SOUNDNESS.md, entries 21 and 22, for the previous definition. \<close>

text_raw \<open>\DefineSnippet{SHP_star}{\<close>
definition SHP_star :: "('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_star \<alpha> \<equiv> mk_SHP (\<lambda>k \<omega>.
   (\<lambda>t. if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else if \<exists>n. loop_last \<alpha> k \<omega> t n
         then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> k \<omega> t n) \<alpha>) k t \<omega>
         else None,
    \<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>))"
text_raw \<open>}%EndSnippet\<close>

lemma SHP_star_rep:
  "dest_SHP (SHP_star \<alpha>) = (\<lambda>k \<omega>.
   (\<lambda>t. if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else if \<exists>n. loop_last \<alpha> k \<omega> t n
         then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> k \<omega> t n) \<alpha>) k t \<omega>
         else None,
    \<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>))"
  unfolding SHP_star_def
proof (rule mk_SHP_inverse, simp, rule wb_SHP_I, simp)
  fix k \<omega>
  have "0 \<le> SHP_time (SHP_pow 0 \<alpha>) k \<omega>" by simp
  also have "\<dots> \<le> (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)" by (rule SUP_upper) simp
  finally show "0 \<le> (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)" .
qed

lemma SHP_process_star:
  "SHP_process (SHP_star \<alpha>) k t \<omega> =
   (if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
    then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
    else if \<exists>n. loop_last \<alpha> k \<omega> t n
    then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> k \<omega> t n) \<alpha>) k t \<omega>
    else None)"
  by (simp add: SHP_process.rep_eq SHP_star_rep)

lemma SHP_time_star: "SHP_time (SHP_star \<alpha>) k \<omega> = (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)"
  by (simp add: SHP_time.rep_eq SHP_star_rep)

text \<open> The state of the loop at time @{term t} is the state of some power reaching
  @{term t}, or undefined. \<close>

lemma SHP_process_star_cases:
  "SHP_process (SHP_star \<alpha>) k t \<omega> = None \<or>
   (\<exists>n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega> \<and>
        SHP_process (SHP_star \<alpha>) k t \<omega> = SHP_process (SHP_pow n \<alpha>) k t \<omega>)"
proof (cases "\<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>")
  case True
  then have "ereal t < SHP_time (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k \<omega>"
    by (rule LeastI_ex)
  with True show ?thesis by (auto simp: SHP_process_star intro!: exI[of _ "LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>"])
next
  case F: False
  show ?thesis
  proof (cases "\<exists>n. loop_last \<alpha> k \<omega> t n")
    case True
    then have "loop_last \<alpha> k \<omega> t (LEAST n. loop_last \<alpha> k \<omega> t n)"
      by (rule LeastI_ex)
    with F True show ?thesis
      by (auto simp: SHP_process_star loop_last_def intro!: exI[of _ "LEAST n. loop_last \<alpha> k \<omega> t n"])
  next
    case False
    have "SHP_process (SHP_star \<alpha>) k t \<omega> = None"
      unfolding SHP_process_star using F False by presburger
    then show ?thesis ..
  qed
qed

end

theory SdL_Syntax
  imports "SdL_SDE.SdL_box" "SdL_Fresh.SHP_Fresh"
begin

section \<open> IsaVODEs-style syntax for programs and formulas \<close>

text \<open> Concrete syntax in the style of IsaVODEs, built on Shallow Expressions: expressions
  are lifted implicitly, as in @{text "(e)\<^sub>e"}, and variables are lenses.

  \<^item> Programs: @{text "x ::= e"} (also @{text "(x, y) ::= (e, f)"}), the test @{text "\<questiondown>P?"},
    @{text "IF P THEN \<alpha> ELSE \<beta>"}, @{text "LOOP \<alpha>"} and sequencing @{text "\<alpha> ; \<beta>"}.
  \<^item> SDEs: @{text "{dx = b dt + \<sigma> dW | H}"} for one Brownian driver (@{text H} may be
    omitted), and @{text "{dx = b dt + \<sigma> dW\<^sub>i | H}"} for several drivers, where
    @{text "\<sigma>"} denotes the column map @{text "i \<mapsto> \<sigma>\<^sub>i"}. The name after @{text d} must
    be a lens; for a compound lens, name it first (e.g. @{text "xy \<equiv> x +\<^sub>L y"}).
    Closing with @{text "}\<^sub>F"} gives the fresh SDE. The program denotes the locale constant
    @{text SDE} (or @{text SDE_fresh}) of the current context, so it is used inside the SDE locales.
  \<^item> Formulas: @{text "(e)\<^sub>S"} for the real-valued expression @{text e}, @{text "[P]\<^sub>S"} for
    the Iverson bracket of @{text P}, the diamond @{text "\<langle>\<alpha>\<rangle> f"} and the box
    @{text "|\<alpha>] f"}.

  Assignment, test, conditional and the formula brackets are overloaded: on fresh programs
  (type @{typ "('a, 's) fshp"}) they denote @{const dfassign}, @{const dftest}, the conditional on the
  state component, and @{const lift_sdl} of the formula. The type of the surrounding term
  selects the variant; a term with no other constraint needs a type annotation.

  Sequencing is redeclared at priority 58 (from 65) by the bundle @{text sdl_syntax}, so that an assigned expression may
  contain @{text "+"} and @{text "-"} without parentheses: @{text "x ::= x + 1 ; y ::= 2"}. The
  branches of @{text IF} and the body of @{text LOOP} are atomic, so a sequence there needs
  parentheses. \<close>

subsection \<open> Auxiliary constants \<close>

text \<open> The conditional of the skew product tests the state component. \<close>

abbreviation dfcond :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fshp \<Rightarrow> ('a, 's) fshp \<Rightarrow> ('a, 's) fshp" where
  "dfcond P \<alpha> \<beta> \<equiv> SHP_cond (\<lambda>z. P (fst z)) \<alpha> \<beta>"

abbreviation lift_fun :: "('s \<Rightarrow> real) \<Rightarrow> ('a, 's) fsdl" where
  "lift_fun e \<equiv> lift_sdl (SdL_fun e)"

abbreviation lift_iverson :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) fsdl" where
  "lift_iverson P \<equiv> lift_sdl (iverson P)"

text \<open> One noise column for every driver (with one driver, the index type is @{typ unit}). \<close>

abbreviation (input) sde_noise1 :: "('s \<Rightarrow> 'v) \<Rightarrow> 's \<Rightarrow> 'i \<Rightarrow> 'v" where
  "sde_noise1 \<sigma> \<equiv> \<lambda>k _. \<sigma> k"

subsection \<open> Overloaded constructors \<close>

consts
  sdl_assign :: "'s subst \<Rightarrow> 'p"
  sdl_test :: "('s \<Rightarrow> bool) \<Rightarrow> 'p"
  sdl_cond :: "('s \<Rightarrow> bool) \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'p"
  sdl_expr :: "('s \<Rightarrow> real) \<Rightarrow> 'f"
  sdl_ivr :: "('s \<Rightarrow> bool) \<Rightarrow> 'f"

adhoc_overloading
  sdl_assign \<rightleftharpoons> SHP_assign dfassign and
  sdl_test \<rightleftharpoons> SHP_test dftest and
  sdl_cond \<rightleftharpoons> SHP_cond dfcond and
  sdl_expr \<rightleftharpoons> SdL_fun lift_fun and
  sdl_ivr \<rightleftharpoons> iverson lift_iverson

text \<open> The variants @{const dfcond}, @{const lift_fun} and @{const lift_iverson} are
  abbreviations, but abbreviations are expanded before overloading is resolved. A further
  check phase expands them, so a parsed term contains only the constants of the original
  development. Terms print with their actual constants (@{attribute show_variants}); the print
  rules below restore the syntax where it applies. \<close>

setup \<open>
  Context.theory_map (Syntax_Phases.term_check 2 "sdl_syntax_expand"
    (fn ctxt => map (Proof_Context.expand_abbrevs ctxt)))
\<close>

declare [[show_variants]]

subsection \<open> Programs \<close>

text \<open> Sequencing at priority 58. The change is a bundle: a theory that imports this one
  together with others merges their syntax, which restores the original notation, so each
  importing theory states @{command unbundle} @{text sdl_syntax} after its imports. \<close>

bundle sdl_syntax
begin
no_notation SHP_seq (infixl ";" 65)
notation SHP_seq (infixl ";" 58)
end

unbundle sdl_syntax

syntax
  "_sdl_assign" :: "svid \<Rightarrow> logic \<Rightarrow> logic" ("(2_ ::=/ _)" [86, 59] 59)
  "_sdl_test" :: "logic \<Rightarrow> logic" ("\<questiondown>_?" [0] 1000)
  "_sdl_cond" :: "logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("(IF _/ THEN _/ ELSE _)" [0, 0, 59] 59)
  "_sdl_loop" :: "logic \<Rightarrow> logic" ("LOOP _" [59] 59)

translations
  "_sdl_assign x e" => "CONST sdl_assign (_Subst (_smaplet x e))"
  "_sdl_assign x e" <= "CONST SHP_assign (_Subst (_smaplet x e))"
  "_sdl_assign x e" <= "CONST dfassign (_Subst (_smaplet x e))"
  "_sdl_test P" => "CONST sdl_test (P)\<^sub>e"
  "_sdl_test P" <= "CONST SHP_test (P)\<^sub>e"
  "_sdl_test P" <= "CONST dftest (P)\<^sub>e"
  "_sdl_cond P \<alpha> \<beta>" => "CONST sdl_cond (P)\<^sub>e \<alpha> \<beta>"
  "_sdl_cond P \<alpha> \<beta>" <= "CONST SHP_cond (P)\<^sub>e \<alpha> \<beta>"
  "_sdl_cond P \<alpha> \<beta>" <= "CONST dfcond (P)\<^sub>e \<alpha> \<beta>"
  "_sdl_loop \<alpha>" == "CONST SHP_star \<alpha>"

subsection \<open> SDEs \<close>

syntax
  "_sdl_sde" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW | _}")
  "_sdl_sde_T" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW}")
  "_sdl_sde_md" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW\<^sub>i | _}")
  "_sdl_sde_md_T" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW\<^sub>i}")
  "_sdl_fsde" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW | _}\<^sub>F")
  "_sdl_fsde_T" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW}\<^sub>F")
  "_sdl_fsde_md" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW\<^sub>i | _}\<^sub>F")
  "_sdl_fsde_md_T" :: "id_position \<Rightarrow> logic \<Rightarrow> logic \<Rightarrow> logic" ("{_ = _ dt + _ dW\<^sub>i}\<^sub>F")

text \<open> The translation strips the @{text d} from @{text dx} and builds the program from the
  name @{text SDE} or @{text SDE_fresh}, which the context resolves to its local constant. \<close>

parse_ast_translation \<open>
  let
    fun strip_d (Ast.Variable n) =
          if size n > 1 andalso String.isPrefix "d" n then Ast.Variable (String.extract (n, 1, NONE))
          else error ("SDE syntax: expected d<variable>, found " ^ quote n)
      | strip_d (Ast.Appl (c :: t :: rest)) = Ast.Appl (c :: strip_d t :: rest)
      | strip_d t = raise Ast.AST ("SDE syntax: bad variable", [t]);
    fun qt e = Ast.Appl [Ast.Constant @{syntax_const "_sexp_quote"}, e];
    val true_expr = qt (Ast.Constant @{const_syntax True});
    fun tr fresh multi [x, b, s, h] =
          let
            val noise = if multi then qt s
              else Ast.Appl [Ast.Constant @{const_syntax sde_noise1}, qt s];
          in
            Ast.Appl [Ast.Variable (if fresh then "SDE_fresh" else "SDE"),
              strip_d x, qt b, noise, qt h]
          end
      | tr fresh multi [x, b, s] = tr fresh multi [x, b, s, true_expr]
      | tr _ _ ts = raise Ast.AST ("SDE syntax", ts);
    fun tr' fresh multi _ ts =
      (case ts of [x, b, s] => tr fresh multi [x, b, s, true_expr] | _ => tr fresh multi ts);
  in
    [(@{syntax_const "_sdl_sde"}, tr' false false),
     (@{syntax_const "_sdl_sde_T"}, tr' false false),
     (@{syntax_const "_sdl_sde_md"}, tr' false true),
     (@{syntax_const "_sdl_sde_md_T"}, tr' false true),
     (@{syntax_const "_sdl_fsde"}, tr' true false),
     (@{syntax_const "_sdl_fsde_T"}, tr' true false),
     (@{syntax_const "_sdl_fsde_md"}, tr' true true),
     (@{syntax_const "_sdl_fsde_md_T"}, tr' true true)]
  end
\<close>

subsection \<open> Formulas \<close>

syntax
  "_sdl_expr" :: "logic \<Rightarrow> logic" ("'(_')\<^sub>S")
  "_sdl_ivr" :: "logic \<Rightarrow> logic" ("[_]\<^sub>S")

translations
  "_sdl_expr e" => "CONST sdl_expr (e)\<^sub>e"
  "_sdl_expr e" <= "CONST SdL_fun (e)\<^sub>e"
  "_sdl_expr e" <= "CONST lift_sdl (CONST SdL_fun (e)\<^sub>e)"
  "_sdl_expr e" <= "CONST lift_fun (e)\<^sub>e"
  "_sdl_ivr P" => "CONST sdl_ivr (P)\<^sub>e"
  "_sdl_ivr P" <= "CONST iverson (P)\<^sub>e"
  "_sdl_ivr P" <= "CONST lift_sdl (CONST iverson (P)\<^sub>e)"
  "_sdl_ivr P" <= "CONST lift_iverson (P)\<^sub>e"

notation dfbox ("|_] _" [0, 61] 61)

end

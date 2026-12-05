theory SHP_Fresh_Model
  imports SHP_Fresh "Ito_Integral.Wiener_Shift_Markov"
begin

section \<open>The canonical model of fresh randomness\<close>

text \<open>PLAN.md, step 6F.1: the assumptions of @{locale sdl_fresh} are satisfiable. The
  outcome space is Wiener measure on continuous paths times an i.i.d. stream of uniform
  draws on the unit interval (@{const fresh_model}). The Brownian motion is the
  coordinate process of the path, the filtration is its natural filtration, the time
  shift restarts the path and keeps the stream, the draw shift drops the first draw,
  and the current draw is the first draw. Any state measure may be used.\<close>

text \<open>The locale predicate does not mention the state measure: @{locale sdl_space} puts no
  assumption on it.\<close>

theorem fresh_model_sdl_fresh:
  "sdl_fresh fresh_W fresh_F fresh_shift fresh_drop fresh_draw"
proof (intro sdl_fresh.intro sdl_brownian.intro fresh_outcome.intro sdl_fresh_axioms.intro)
  show "relative_brownian_motion fresh_W fresh_F" by (rule fresh_relative_brownian_motion)
  show "sdl_space (proc_source fresh_W)"
    unfolding fresh_W_source sdl_space_def by (rule prob_space_fresh_model)
  show "fresh_shift 0 \<omega> = \<omega>" for \<omega> by simp
  show "fresh_shift t (fresh_shift s \<omega>) = fresh_shift (s + t) \<omega>" if "0 \<le> s" "0 \<le> t" for s t \<omega>
    using that by (rule fresh_shift_add)
  show "fresh_shift t (fresh_drop \<omega>) = fresh_drop (fresh_shift t \<omega>)" for t \<omega>
    by (rule fresh_shift_drop)
  show "(\<lambda>p. fresh_shift (fst p) (snd p)) \<in> borel \<Otimes>\<^sub>M proc_source fresh_W \<rightarrow>\<^sub>M proc_source fresh_W"
    unfolding fresh_W_source by (rule fresh_shift_joint_measurable)
  show "distr (proc_source fresh_W) (proc_source fresh_W) (fresh_shift t) = proc_source fresh_W"
    if "0 \<le> t" for t
    unfolding fresh_W_source using that by (rule fresh_shift_preserving)
  show "process fresh_W t (fresh_shift s \<omega>) = process fresh_W (s + t) \<omega> - process fresh_W s \<omega>"
    if "0 \<le> s" "0 \<le> t" "\<omega> \<in> space (proc_source fresh_W)" for s t \<omega>
    using that by (simp add: fresh_W_source fresh_W_shift)
  show "prob_space.indep_set (proc_source fresh_W) (sets (fresh_F s))
      (sets (vimage_algebra (space (proc_source fresh_W)) (fresh_shift s) (proc_source fresh_W)))"
    if "0 \<le> s" for s
    unfolding fresh_W_source using that by (rule fresh_shift_indep_past)
  show "fresh_drop \<in> proc_source fresh_W \<rightarrow>\<^sub>M proc_source fresh_W"
    unfolding fresh_W_source by (rule fresh_drop_measurable)
  show "distr (proc_source fresh_W) (proc_source fresh_W) fresh_drop = proc_source fresh_W"
    unfolding fresh_W_source by (rule fresh_drop_preserving)
  show "process fresh_W t (fresh_drop \<omega>) = process fresh_W t \<omega>" for t \<omega>
    by (rule fresh_W_drop)
  show "fresh_draw \<in> borel_measurable (proc_source fresh_W)"
    unfolding fresh_W_source by (rule fresh_draw_measurable)
  show "distr (proc_source fresh_W) borel fresh_draw = uniform_measure lborel {0..1}"
    unfolding fresh_W_source by (rule fresh_draw_uniform)
  show "fresh_draw (fresh_shift t \<omega>) = fresh_draw \<omega>" for t \<omega>
    by (rule fresh_draw_shift)
  show "prob_space.indep_set (proc_source fresh_W)
      (sets (vimage_algebra (space (proc_source fresh_W)) fresh_draw borel))
      (sets (vimage_algebra (space (proc_source fresh_W)) fresh_drop (proc_source fresh_W)))"
    unfolding fresh_W_source by (rule fresh_draw_indep_drop)
qed

interpretation fresh_model: sdl_fresh fresh_W fresh_F S fresh_shift fresh_drop fresh_draw
  for S :: "'s measure"
  by (rule fresh_model_sdl_fresh)

end

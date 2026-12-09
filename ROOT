session SdL_Base in "base" = Ito_Integral +
  description "Upstream dependencies of SdL, as a parent heap for interactive work."
  options [document = false]
  sessions
    Shallow_Expressions_Z
  theories
    "Shallow_Expressions_Z.Shallow_Expressions_Z"

session SdL_Time in "Time" = SdL_Base +
  description "Time-only programs and the shared formula layer, with probability and measurability."
  options [document = false]
  theories
    SHP_Time
    SdL_Formula
    SdL_Time
    SdL_prob
    SdL_Time_measurable

session SdL_Superdense in "Superdense" = SdL_Time +
  description "Superdense traces, the diamond and its measurability."
  options [document = false]
  theories
    SHP
    SdL
    SdL_measurable

session SdL_SDE in "SDE" = SdL_Superdense +
  description "SDE programs with one Brownian driver: kernel, semantics, measurability, Ville bound, traces and boxes."
  options [document = false]
  theories
    SdL_SDE
    SdL_SDE_MD
    SdL_SDE_sem
    SdL_SDE_Kernel_MD
    SdL_SDE_Sem_MD
    SdL_SDE_Measurable_MD
    SdL_SDE_Ville_MD
    SdL_SDE_Scalar
    SdL_SDE_Trace
    SdL_box

session SdL_Fresh in "Fresh" = SdL_SDE +
  description "Fresh randomness (time-only and superdense), the SDE rules and the projection to real time."
  options [document = false]
  theories
    SHP_Fresh_Time
    SdL_SDE_Fresh_MD
    SHP_Time_Iteration
    SHP_Fresh
    SdL_Fresh_SDE
    SdL_SDE_Rules_MD
    SHP_Fresh_Model
    SdL_Projection

session SdL_Multi in "Multi" = SdL_Fresh +
  description "SDE programs with several Brownian drivers, their rules and fresh-randomness model."
  options [document = false]
  theories
    SdL_SDE_Kernel_Multi
    SdL_SDE_Sem_Multi
    SdL_SDE_Measurable_Multi
    SdL_SDE_Ville_Multi
    SdL_SDE_Rules_Multi
    SdL_SDE_Fresh_Multi
    SHP_Fresh_Multi_Model

session SdL = SdL_Multi +
  description "Examples, thermostats and the relation to Platzer's formulation."
  options [document = false]
  directories
    Examples
    Platzer
  theories
    SdL_Time_example
    SdL_Time_example_2D
    SdL_example
    SdL_example_2D
    SdL_Time_thermostat
    SdL_thermostat
    SdL_Platzer_Equiv
    SdL_Platzer
    SdL_Fresh_example
    SdL_Fresh_example_2D
    SdL_example_2noise
    SdL_Fresh_thermostat
    SdL_Fresh_loop
    SdL_Fresh_horizon
    SdL_Fresh_thermostat_clock

session SdL_Syntax in "Syntax" = SdL +
  description "IsaVODEs-style syntax for programs and formulas, with the examples restated."
  options [document = false]
  theories
    SdL_Syntax
    SdL_Syntax_Examples

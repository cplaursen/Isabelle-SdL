Directory of the `SdL_Base` session (see `../ROOT`): a parent heap holding
SdL's upstream dependencies (`Ito_Integral`, and `Shallow_Expressions_Z` from
isabelle-utp), so interactive checks reprocess only SdL's own theories.

Build it with the session directories of its parents:

    isabelle build -b -d <isabelle-utp>/Shallow-Expressions/Z \
      -d ../Brownian_Motion -d ../Ito_Integral -d . SdL_Base

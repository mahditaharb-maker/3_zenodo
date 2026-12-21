import Lake
open Lake DSL

package «diaconescu-lean4» where
  moreServerArgs := #["-DautoImplicit=false"]

@[default_target]
lean_lib «DiaconescuTheorem» where
  roots := #[`DiaconescuTheorem]

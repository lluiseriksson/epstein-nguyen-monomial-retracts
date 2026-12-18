import Lake
open Lake DSL

package «MonomialRetracts» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «MonomialRetracts» where
  roots := #[`MonomialRetracts]

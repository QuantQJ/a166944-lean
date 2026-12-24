import Lake
open Lake DSL

package «a166944» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target]
lean_lib A166944 where
  srcDir := "."
  roots := #[`A166944, `FormalConjecturesVariant, `ChargeTarget]

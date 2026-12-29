/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/Setup/CohenMacaulayBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.LocalProperties.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Tags.StacksAttribute

/-!
# Cohen--Macaulay schemes as bases for Chow homology

A Cohen--Macaulay scheme is locally Noetherian and universally catenary, and the negative of
the dimension of its local ring is a dimension function on it. These are exactly the three data
of a base situation for Chow homology, so every Cohen--Macaulay scheme carries one.

## Main results

* `AlgebraicGeometry.IsCohenMacaulay.isLocallyNoetherian` — local Noetherianity.

## Implementation notes

The Krull dimension in the library takes values in `WithBot ℕ∞`. For the Noetherian nonzero
local rings occurring here it is a finite natural number; `WithBot.unbotD 0` and `ENat.toNat`
express that natural number before coercion to the integers.

The dimension-function axioms are checked through a single local computation: for a
specialization `x ⤳ y` on a Cohen--Macaulay scheme there is a prime `𝔭` of the local ring at
`y` with `dim 𝒪_y = height 𝔭 + dim (𝒪_y / 𝔭)` and `dim 𝒪_x = height 𝔭`, where `𝔭` is the prime
cut out by `x` in an affine neighbourhood of `y`. The first equation is the dimension formula
for a maximal Cohen--Macaulay module, and the quotient term is the coheight of `𝔭`, which is
positive for a nontrivial specialization and equal to one for an immediate one.

Universal catenarity is reduced to the local rings by Stacks 02JA, and a Noetherian local
Cohen--Macaulay ring is universally catenary by Stacks 00NM applied to the ring as a module
over itself.

## References

* [Stacks Project, Tag 0F91](https://stacks.math.columbia.edu/tag/0F91)
-/

@[expose] public section

open TopologicalSpace

universe u

/-! ### Universal catenarity of a Cohen--Macaulay local ring -/

namespace AlgebraicGeometry

/-! ### The base data of a Cohen--Macaulay scheme -/

/-- **Stacks Project, Tag 0F91.** A Cohen--Macaulay scheme is locally Noetherian. -/
@[stacks 0F91 "local Noetherianity"]
theorem IsCohenMacaulay.isLocallyNoetherian {S : Scheme.{u}} (hS : IsCohenMacaulay S) :
    IsLocallyNoetherian S :=
  (((isCohenMacaulay_tfae_stalk S).out 1 2 rfl rfl).mp hS).1

end AlgebraicGeometry

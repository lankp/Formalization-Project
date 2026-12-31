/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/IdentityFourierMukaiKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
import Preliminaries.Tags.StacksAttribute

/-!
# The diagonal Fourier-Mukai kernel

Let `X ⟶ S` be a morphism of schemes. The derived direct image `Δ_*𝒪_X` of the structure sheaf along
the diagonal `Δ : X ⟶ X ×_S X` is, for `X` separated over `S`, a kernel of the identity as a
Fourier-Mukai functor ([Stacks, Tag 0FYV]).

## Main definitions

* `DCAG.Duality.diagonalFourierMukaiKernel` — `Δ_*𝒪_X`, with the structure sheaf placed in degree
  zero.

## Implementation notes

The derived categories are those of `HasDerivedCategory.standard`, as for the Fourier-Mukai
functors.

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Duality

attribute [local instance] HasDerivedCategory.standard

/-- `Δ_*𝒪_X`, the kernel of the identity Fourier-Mukai functor: the derived direct image along
the diagonal `Δ : X ⟶ X ×_S X` of the structure sheaf of `X` placed in degree zero. -/
def diagonalFourierMukaiKernel {X S : Scheme.{u}} (f : X ⟶ S) :
    DerivedCategory (Limits.pullback f f).Modules :=
  (derivedPushforward (Limits.pullback.diagonal f).toLRSHom.toShHom).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))

end DCAG.Duality

end

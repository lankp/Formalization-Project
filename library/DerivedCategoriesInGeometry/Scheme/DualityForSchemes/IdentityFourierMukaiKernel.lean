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
# Uniqueness of the identity Fourier-Mukai kernel

Let `X` be a smooth proper scheme over a field `k` and let `K` be a perfect object of
`D(𝒪_{X ×_k X})`. If the Fourier-Mukai functor `Φ_K` of [Stacks, Tag 0FYQ] induces on
`D_perf(𝒪_X)` an endofunctor isomorphic to the identity, then

`K ≅ Δ_*𝒪_X`,

the derived direct image of the structure sheaf along the diagonal `Δ : X ⟶ X ×_k X`.  This is
[Stacks, Tag 0G0E], proved as `DCAG.Duality.nonempty_iso_diagonalFourierMukaiKernel` in
`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/IdentityKernelStepThree.lean`; this
file defines the
objects in its statement.

## Main definitions

* `DCAG.Duality.diagonalFourierMukaiKernel` — `Δ_*𝒪_X`, the derived direct image along the
  diagonal of the structure sheaf placed in degree zero; the kernel of the identity functor.

## Implementation notes

*Which `IsPerfect`.*  The library states [Stacks, Tag 08CM] twice: as
`DCAG.Cohomology.PerfectComplexes.IsPerfect`, in
`library/Preliminaries/CohomologyOfSheaves/PerfectComplexes/Defs.lean`, at independent
space and section universes, and as `AlgebraicGeometry.RingedSpace.IsPerfect`, in
`library/Preliminaries/CohomologyOfSheaves/PerfectComplexes/BasicProperties.lean`, at a single
universe.  The first is used here, because
it is the one `AlgebraicGeometry.perfectDerived` of
`Scheme/DerivedCategoriesOfVarieties/TransformedDiagonal/Basic.lean` already reads
for a scheme, and this file's `perfectDerivedObjects` agrees with it.

*The model of the derived categories.*  `HasDerivedCategory.standard` is activated as a local
instance, as in
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfVarieties/FourierMukai/Basic.lean`:
the
exactness of `Φ_K`, and the derived pullback it is built from, are available only at that model.
`perfectDerivedObjects` performs the single crossing between the scheme spelling `X.Modules` of
the category of `𝒪_X`-modules and the ringed-space spelling that Tag 08CM is stated in, so no
other declaration in this file mentions both.

*Why the conclusion is `Nonempty`.*  The source says `K` "is isomorphic to" `Δ_*𝒪_X` and names
no isomorphism; `Nonempty (K ≅ _)` is that statement, and the isomorphism of functors in the
hypothesis is read the same way, as in Tag 0FYQ's `AlgebraicGeometry.IsFourierMukaiKernel`.

## References

* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
* [Stacks Project, Tag 0FZP](https://stacks.math.columbia.edu/tag/0FZP)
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

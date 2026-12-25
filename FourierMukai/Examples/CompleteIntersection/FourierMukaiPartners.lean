/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.DerivedPushforwardStructureSheaf
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.FourierMukai.DiagonalKernelIdentity
import StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.DerivedDirectImage

/-!
# Example: a scheme is its own Fourier–Mukai partner

For a separated morphism $f \colon Y \to S$ of finite type to a Noetherian scheme, the structure
sheaf of the diagonal is a kernel on $Y \times_S Y$ whose integral transform is the identity
(Stacks, Tag 0FYV).  Hence $Y$ is a Fourier–Mukai $S$-partner of itself, and the relation
`FourierMukai.CompleteIntersection.AreFourierMukaiPartners` is not vacuous.

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace FourierMukai.CompleteIntersection

/-- A separated scheme locally of finite type over a locally Noetherian scheme $S$ is a
Fourier–Mukai $S$-partner of itself, with kernel the structure sheaf of the diagonal (Stacks,
Tag 0FYV, AxiomMath's `AlgebraicGeometry.fourierMukaiDiagonalKernelIso`). -/
theorem areFourierMukaiPartners_refl {S Y : Scheme.{u}} (f : Y ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] : AreFourierMukaiPartners f f := by
  have : IsLocallyNoetherian (Limits.pullback f f) :=
    LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst f f)
  have := DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms
    (fun M : Y.Modules ↦ M.IsCoherent)
    (Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre Y)
  let e := fourierMukaiDiagonalKernelIso f
  have h (M : BoundedCoherentDerived Y) :
      boundedCoherentDerived Y ((fourierMukai f f (diagonalKernel f)).obj M.obj) :=
    (boundedCoherentDerived Y).prop_of_iso (e.app M.obj).symm M.property
  refine ⟨diagonalKernel f, derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf
    (Limits.pullback.diagonal f), h, ?_⟩
  exact Functor.isEquivalence_of_iso (F := 𝟭 _)
    ((boundedCoherentDerived Y).fullyFaithfulι.whiskeringRight _ |>.preimageIso
      (Functor.isoWhiskerLeft (boundedCoherentDerived Y).ι e.symm))

end FourierMukai.CompleteIntersection

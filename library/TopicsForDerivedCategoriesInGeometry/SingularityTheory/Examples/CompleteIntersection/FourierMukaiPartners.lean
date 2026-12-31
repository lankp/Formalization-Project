/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedPushforwardStructureSheaf

/-!
# Example: a scheme is its own Fourier–Mukai partner

For a separated morphism $f \colon Y \to S$ locally of finite type with $Y$ locally Noetherian, the
structure sheaf of the diagonal is a kernel on $Y \times_S Y$ whose integral transform is the
identity (Stacks, Tag 0FYV).  Hence $Y$ is a Fourier–Mukai $S$-partner of itself, and the relation
`DCAG.CompleteIntersection.AreFourierMukaiPartners` is not vacuous.

## Main results

* `DCAG.CompleteIntersection.areFourierMukaiPartners_refl`: let $f \colon Y \to S$ be
  separated and locally of finite type, with $Y$ locally Noetherian; then $Y$ is a Fourier–Mukai
  $S$-partner of itself, with kernel the structure sheaf of the diagonal (Stacks, Tag 0FYV,
  AxiomMath's `AlgebraicGeometry.fourierMukaiDiagonalKernelIso`).

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

/-- Let $f \colon Y \to S$ be separated and locally of finite type, with $Y$ locally Noetherian.
Then $Y$ is a Fourier–Mukai $S$-partner of itself, with kernel the structure sheaf of the diagonal
(Stacks, Tag 0FYV, AxiomMath's `AlgebraicGeometry.fourierMukaiDiagonalKernelIso`). -/
theorem areFourierMukaiPartners_refl {S Y : Scheme.{u}} (f : Y ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] : AreFourierMukaiPartners f f := by
  have : IsLocallyNoetherian (Limits.pullback f f) :=
    LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst f f)
  have := DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms
    (fun M : Y.Modules ↦ M.IsCoherent)
    (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre Y)
  let e := fourierMukaiDiagonalKernelIso f
  have h (M : BoundedCoherentDerived Y) :
      boundedCoherentDerived Y ((fourierMukai f f (diagonalKernel f)).obj M.obj) :=
    (boundedCoherentDerived Y).prop_of_iso (e.app M.obj).symm M.property
  have h₀ := derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf
    (Limits.pullback.diagonal f)
  rw [derivedPushforwardStructureSheaf_eq] at h₀
  refine areFourierMukaiPartners_iff.2 ⟨diagonalKernel f, h₀, h, ?_⟩
  exact Functor.isEquivalence_of_iso (F := 𝟭 _)
    ((boundedCoherentDerived Y).fullyFaithfulι.whiskeringRight _ |>.preimageIso
      (Functor.isoWhiskerLeft (boundedCoherentDerived Y).ι e.symm))

end DCAG.CompleteIntersection

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/
InvertibleDerivedSheafHomCounitOnASite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; joined with a theorem of
`SliceDerivedSheafHomTransposeIsIso`; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Monoidal.CounitAtAnInvertibleObject
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.InternalHom.SliceDerivedSheafHomTranspose
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence

/-!
# Invertible objects of the derived category of a ringed site

Let `(C, O)` be a ringed site. If `L ∈ D(O)` is invertible for `- ⊗ᴸ -`, then the evaluation
`RSheafHom(L, M) ⊗ᴸ L ⟶ M` is an isomorphism for every `M`. An object of `D(O)` is invertible if it
is so on a covering by subobjects of the terminal object.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedSheafHomCounit_of_isInvertible`: the evaluation of an
  invertible object is an isomorphism.
* `DCAG.Cohomology.SliceDerivedSheafHom.isInvertible_of_isInvertible_restriction`: invertibility is
  local.

## References

* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance] HasDerivedCategory.standard

/-- If `L ∈ D(O)` is invertible, then the evaluation `RSheafHom(L, M) ⊗ᴸ L ⟶ M` is an isomorphism.
-/
theorem AlgebraicGeometry.RingedSite.isIso_derivedSheafHomCounit_of_isInvertible
    (X : RingedSite.{u, u, u}) (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (hL : letI := derivedTensorMonoidal X; MonoidalCategory.IsInvertible L) :
    IsIso (derivedSheafHomCounit X L M) := by
  let := derivedTensorMonoidal X
  exact MonoidalCategory.isIso_of_isInvertible_of_tensorHomBijective (derivedSheafHomCounit X L M)
    (fun Z ↦ DCAG.Cohomology.SliceDerivedSheafHom.bijective_derivedSheafHomCounit X Z L M) hL

namespace DCAG.Cohomology.SliceDerivedSheafHom

/-- Let `Y` be a covering by subobjects of the terminal object. If every restriction `L|_{Y i}` is
an invertible object of `D(O_{Y i})`, then `L` is an invertible object of `D(O)`. -/
theorem isInvertible_of_isInvertible_restriction
    (X : RingedSite.{u, u, u}) [HasBinaryProducts X.C]
    {ι : Type*} {Y : ι → X.C} (hY : X.J.CoversTop Y)
    [∀ i, IsIso (Over.forgetAdjStar (Y i)).unit]
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (hL : ∀ i, letI := RingedSite.derivedTensorMonoidal (X.over (Y i))
      MonoidalCategory.IsInvertible ((restrictD X (Y i)).obj L)) :
    letI := RingedSite.derivedTensorMonoidal X
    MonoidalCategory.IsInvertible L := by
  let := RingedSite.derivedTensorMonoidal X
  let := RingedSite.derivedTensorSymmetric X
  have : IsIso (RingedSite.derivedSheafHomCounit X L
      (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))))) :=
    isIso_of_isIso_mapDerivedCategory_overFunctor hY _ fun i ↦
      (isIso_map_derivedSheafHomCounit_iff X (Y i) L _).2
        (RingedSite.isIso_derivedSheafHomCounit_of_isInvertible _ _ _ (hL i))
  exact MonoidalCategory.isInvertible_of_tensorIsoUnit
    (RingedSite.derivedTensorBraiding X L _ ≪≫ asIso (RingedSite.derivedSheafHomCounit X L _))

end DCAG.Cohomology.SliceDerivedSheafHom

end

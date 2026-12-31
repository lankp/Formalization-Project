/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingComplexUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDualizingSlice
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal
import Preliminaries.ModulesOnSites.ExtensionByZeroUnitIso

/-!
# Uniqueness of dualizing complexes on a locally Noetherian scheme

If `K` and `K'` are dualizing complexes on a locally Noetherian scheme `X`, then `K' ≅ K ⊗^𝐋 L` for
an invertible object `L` of `D(𝒪_X)`.

## Main results

* `DCAG.Duality.isIso_derivedSheafHomCounit_of_isDualizingComplex`: the evaluation `R𝓗om(K, K') ⊗^𝐋
  K ⟶ K'` is an isomorphism.
* `DCAG.Duality.isInvertible_derivedSheafHom_of_isDualizingComplex`: `R𝓗om(K, K')` is invertible.
* `DCAG.Duality.exists_isInvertible_tensor_iso_of_isDualizingComplex`: uniqueness.

## References

* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard

section Scheme

variable {X : Scheme.{u}}

/-- Sheafification on the site of opens of a scheme. -/
local instance hasSheafifyOpensScheme' (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance

/-- Sheafification on a slice of the site of opens of a scheme. -/
local instance hasSheafifyOverOpens' (X : Scheme.{u}) (U : X.Opens) :
    HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} := inferInstance

/-- The affine opens of a scheme cover the top of its ringed site. -/
private theorem coversTop_affineOpens (X : Scheme.{u}) :
    (DCAG.SheafOfModules.ringedSite X.sheaf).J.CoversTop
      (fun V : X.affineOpens ↦ (V : X.Opens)) :=
  (Opens.coversTop_iff _ _).2 (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top X))

/-- For dualizing complexes `K` and `K'` on a locally Noetherian scheme, the evaluation morphism
`R𝓗om(K, K') ⊗^𝐋 K ⟶ K'` is an isomorphism. -/
theorem isIso_derivedSheafHomCounit_of_isDualizingComplex [IsLocallyNoetherian X]
    (K K' : DerivedCategory X.Modules) (hK : IsDualizingComplex K)
    (hK' : IsDualizingComplex K') :
    IsIso (RingedSite.derivedSheafHomCounit (DCAG.SheafOfModules.ringedSite X.sheaf) K K') := by
  refine DCAG.Cohomology.isIso_of_isIso_mapDerivedCategory_overFunctor
    (coversTop_affineOpens X) _ fun V ↦ ?_
  exact (DCAG.Cohomology.SliceDerivedSheafHom.isIso_map_derivedSheafHomCounit_iff
    (DCAG.SheafOfModules.ringedSite X.sheaf) (V : X.Opens) K K').2
      (isIso_derivedSheafHomCounit_restrictD_of_isDualizingComplex (V : X.Opens) V.2 K K' hK
        hK').1

/-- For dualizing complexes `K` and `K'` on a locally Noetherian scheme, `R𝓗om(K, K')` is an
invertible object of `D(𝒪_X)`, for the monoidal structure of the ringed site of `X`. -/
theorem isInvertible_derivedSheafHom_of_isDualizingComplex [IsLocallyNoetherian X]
    (K K' : DerivedCategory X.Modules) (hK : IsDualizingComplex K)
    (hK' : IsDualizingComplex K') :
    letI := RingedSite.derivedTensorMonoidal (DCAG.SheafOfModules.ringedSite X.sheaf)
    MonoidalCategory.IsInvertible
      (((RingedSite.derivedSheafHomBifunctor (DCAG.SheafOfModules.ringedSite X.sheaf)).obj
        (op K)).obj K') := by
  refine DCAG.Cohomology.SliceDerivedSheafHom.isInvertible_of_isInvertible_restriction
    (DCAG.SheafOfModules.ringedSite X.sheaf) (coversTop_affineOpens X) _ fun V ↦ ?_
  exact @MonoidalCategory.isInvertible_of_iso _ _
    (RingedSite.derivedTensorMonoidal
      ((DCAG.SheafOfModules.ringedSite X.sheaf).over (V : X.Opens))) _ _
    (DCAG.Cohomology.SliceDerivedSheafHom.derivedSheafHomRestrictionTransposeIso
      (DCAG.SheafOfModules.ringedSite X.sheaf) (V : X.Opens) K K').symm
    (isIso_derivedSheafHomCounit_restrictD_of_isDualizingComplex (V : X.Opens) V.2 K K' hK
      hK').2

/-- **[Stacks, Tag 0ATP].** Let `K` and `K'` be dualizing complexes on a locally Noetherian scheme
`X`. Then `K' ≅ K ⊗^𝐋_{𝒪_X} L` for some invertible object `L` of `D(𝒪_X)`. -/
@[stacks 0ATP]
theorem exists_isInvertible_tensor_iso_of_isDualizingComplex [IsLocallyNoetherian X]
    (K K' : DerivedCategory X.Modules) (hK : IsDualizingComplex K)
    (hK' : IsDualizingComplex K') :
    letI := Scheme.Modules.derivedMonoidal X
    ∃ L : DerivedCategory X.Modules,
      MonoidalCategory.IsInvertible L ∧ Nonempty (K' ≅ K ⊗ L) := by
  have hev := isIso_derivedSheafHomCounit_of_isDualizingComplex K K' hK hK'
  have hinv := isInvertible_derivedSheafHom_of_isDualizingComplex K K' hK hK'
  let := Scheme.Modules.derivedMonoidal X
  let e := DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso X.sheaf
    (DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct.{u, u + 1}
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (DCAG.SheafOfModules.ringedSite X.sheaf)))
  refine ⟨((RingedSite.derivedSheafHomBifunctor (DCAG.SheafOfModules.ringedSite X.sheaf)).obj
      (op K)).obj K', ?_, ⟨?_⟩⟩
  · exact @MonoidalCategory.isInvertible_of_tensorComparison_of_braided _ _
      (RingedSite.derivedTensorMonoidal (DCAG.SheafOfModules.ringedSite X.sheaf)) _ _
      (Scheme.Modules.derivedMonoidal X) (Scheme.Modules.derivedSymmetric X).toBraidedCategory
      (𝟭 _)
      (fun A B ↦ ((e.app A).app B).symm)
      (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf).symm _ hinv
  · exact (((e.app K).app _) ≪≫
      @BraidedCategory.braiding _ _
        (RingedSite.derivedTensorMonoidal (DCAG.SheafOfModules.ringedSite X.sheaf))
        (RingedSite.derivedTensorSymmetric
          (DCAG.SheafOfModules.ringedSite X.sheaf)).toBraidedCategory K _ ≪≫
      @asIso _ _ _ _ (RingedSite.derivedSheafHomCounit (DCAG.SheafOfModules.ringedSite X.sheaf)
        K K') hev).symm

end Scheme

end DCAG.Duality

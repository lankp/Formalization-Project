/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormulaCoproducts

/-!
# Fourier–Mukai functors commute with direct sums

Let `f : X ⟶ S` and `g : Y ⟶ S` be morphisms of schemes, `f` quasi-compact and quasi-separated, and
`K` an object of `D_QCoh(𝒪_{X ×_S Y})`. The functor `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with
direct sums, since each of the functors `Lpr₁^*`, `- ⊗ᴸ K` and `Rpr_{2,*}` does, and it is exact.

## Main definitions

* `AlgebraicGeometry.fourierMukaiQCoh`: the functor `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.instPreservesColimitsOfShapeFourierMukaiQCoh`: the statement above.

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Duality.DerivedPushforward

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- For `f : X ⟶ S` and `g : Y ⟶ S`, the first step `Lpr₁^* : D(𝒪_X) ⥤ D(𝒪_{X ×_S Y})` of a
Fourier–Mukai functor commutes with direct sums. -/
theorem preservesColimitsOfShape_fourierMukaiPullback (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (fourierMukaiPullback f g) :=
  (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    (pullback.fst f g).toLRSHom.toShHom).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- The second step `- ⊗ᴸ K` of the Fourier–Mukai functor with kernel `K` on `X ×_S Y` commutes with
direct sums. -/
theorem preservesColimitsOfShape_fourierMukaiTensor
    (K : DerivedCategory (pullback f g).Modules) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (fourierMukaiTensor f g K) :=
  (DCAG.Cohomology.ProjectionFormulaCoproducts.preservesColimitsOfSize_tensor_flip_obj
    ⟨_, _, (pullback f g).toRingedSpace.sheaf⟩
      K).preservesColimitsOfShape

variable [QuasiCompact f] [QuasiSeparated f]

/-- The functor `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, for `K` with quasi-coherent cohomology and
`f : X ⟶ S` quasi-compact and quasi-separated. An abbreviation of `fourierMukaiOn`, so that
lemmas on that functor apply. -/
noncomputable abbrev fourierMukaiQCoh (K : DerivedCategory (pullback f g).Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback f g).Modules j).obj
      K).IsQuasicoherent) :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤ DCAG.Duality.quasiCoherentDerivedCategory Y :=
  fourierMukaiOn f g K
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf))
    (DerivedCategoryB.derivedCategoryB (A := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf))
    fun M ↦ isQuasicoherent_homology_fourierMukai f g K hK M.obj M.property

/-- The functor `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with the shifts. -/
noncomputable instance instCommShiftFourierMukaiQCoh (K : DerivedCategory (pullback f g).Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback f g).Modules j).obj
      K).IsQuasicoherent) : (fourierMukaiQCoh f g K hK).CommShift ℤ :=
  instCommShiftFourierMukaiOn f g K _ _ _

/-- The functor `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` is exact. -/
instance instIsTriangulatedFourierMukaiQCoh (K : DerivedCategory (pullback f g).Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback f g).Modules j).obj
      K).IsQuasicoherent) : (fourierMukaiQCoh f g K hK).IsTriangulated :=
  isTriangulated_fourierMukaiOn f g K _ _ _

/-- **Fourier–Mukai functors commute with direct sums**: the functor
`Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`, for `K` with quasi-coherent cohomology and `f : X ⟶ S`
quasi-compact and quasi-separated. -/
instance instPreservesColimitsOfShapeFourierMukaiQCoh (K : DerivedCategory (pullback f g).Modules)
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback f g).Modules j).obj
      K).IsQuasicoherent) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (fourierMukaiQCoh f g K hK) := by
  let P := DerivedCategoryB.derivedCategoryB (A := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)
  let W := pullback f g
  let R := DerivedCategoryB.derivedCategoryB (A := W.Modules)
    (SheafOfModules.isQuasicoherent W.ringCatSheaf)
  have hX : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderCoproducts_derivedQuasicoherent X J
  have hW : R.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderCoproducts_derivedQuasicoherent W J
  have := preservesColimitsOfShape_fourierMukaiPullback f g J
  have := preservesColimitsOfShape_fourierMukaiTensor f g K J
  let T : DCAG.Duality.quasiCoherentDerivedCategory X ⥤
      DCAG.Duality.quasiCoherentDerivedCategory W :=
    R.lift (P.ι ⋙ fourierMukaiPullback f g ⋙ fourierMukaiTensor f g K) fun M ↦
      TorFormula.isQuasicoherent_homology_derivedTensor W _ K
        (DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel (pullback.fst f g)
          M.obj M.property) hK
  have hT : PreservesColimitsOfShape (Discrete J) (T ⋙ R.ι) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (P.ι ⋙ fourierMukaiPullback f g ⋙ fourierMukaiTensor f g K))
  have : PreservesColimitsOfShape (Discrete J) T :=
    preservesColimitsOfShape_of_reflects_of_preserves T R.ι
  have := preservesColimitsOfShape_discrete_qcqsQuasiCoherentDerivedPushforward (pullback.snd f g) J
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete J)
    (T ⋙ qcqsQuasiCoherentDerivedPushforward (pullback.snd f g)))

end AlgebraicGeometry

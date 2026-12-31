/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/PerfectDirectImageLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived direct image of a perfect complex, for the locally small derived categories

Let `f : X ⟶ S` be a perfect proper morphism to a Noetherian scheme.  Then `Rf_*` carries perfect
objects of `D(𝒪_X)` to perfect objects of `D(𝒪_S)` ([Stacks, Tag 0B6G]), also for the locally small
derived categories.

## Main results

* `DCAG.Cohomology.PerfectComplexes.isPerfect_Q_transfer`: perfectness of the object given by a
  complex does not depend on the choice of the derived category.
* `isPerfect_derivedPushforward_of_isPerfect_locallySmall`, in the namespace
  `DCAG.AlgebraicGeometry.PerfectProperDirectImage`: `Rf_*` preserves perfect objects.

## References

* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
-/

-- The locally small models of derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe w w' u

namespace DCAG.Cohomology.PerfectComplexes

/-- Perfectness of the object given by a complex does not depend on the choice of the derived
category. -/
theorem isPerfect_Q_transfer {X : RingedSpace.{u, u}}
    (inst₁ : HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X))
    (inst₂ : HasDerivedCategory.{w'} (StrictlyPerfect.OXMod.{u, u} X))
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ)
    (h : @IsPerfect X inst₁ ((@DerivedCategory.Q _ _ _ inst₁).obj K)) :
    @IsPerfect X inst₂ ((@DerivedCategory.Q _ _ _ inst₂).obj K) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := h
  exact ⟨L, hL, ⟨DerivedCategory.transferQObjIso inst₁ inst₂ L K e⟩⟩

end DCAG.Cohomology.PerfectComplexes

namespace DCAG.AlgebraicGeometry.PerfectProperDirectImage

open DCAG.Cohomology.PerfectComplexes DCAG.Cohomology.PerfectComplexTriangles

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **`Rf_*` preserves perfect objects** of the locally small derived categories, for a perfect
proper morphism `f : X ⟶ S` to a Noetherian scheme.  See also [Stacks, Tag 0B6G] and
[SGA 6, IV, 3.3.2]. -/
theorem isPerfect_derivedPushforward_of_isPerfect_locallySmall [IsNoetherian S] [Perfect f]
    [IsProper f] (E : DerivedCategory X.Modules)
    (hE : IsPerfect (X := X.toRingedSpace) E) :
    IsPerfect (X := S.toRingedSpace) ((DCAG.Duality.derivedPushforward f).obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have hstd : @IsPerfect S.toRingedSpace (HasDerivedCategory.standard S.Modules)
      ((derivedPushforwardModules f).obj
        ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard X.Modules)).obj K)) :=
    isPerfect_derivedPushforward_of_isPerfect f _
      (isPerfect_Q_transfer _ _ K (isPerfect_of_iso eQ.symm hE))
  obtain ⟨I, s, hI, hs⟩ := AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X K
  let eStd := (derivedPushforwardModules f).mapIso
      ((@DerivedCategory.quotientCompQhIso X.Modules _ _
        (HasDerivedCategory.standard X.Modules)).app K).symm ≪≫
    @DCAG.Duality.derivedPushforwardObjIso X S f (HasDerivedCategory.standard X.Modules)
      (HasDerivedCategory.standard S.Modules) K I s hI hs
  let eLS := (DCAG.Duality.derivedPushforward f).mapIso
      (eQ.symm ≪≫ ((DerivedCategory.quotientCompQhIso X.Modules).app K).symm) ≪≫
    DCAG.Duality.derivedPushforwardObjIso f s hI hs
  exact isPerfect_of_iso eLS.symm (isPerfect_Q_transfer (HasDerivedCategory.standard S.Modules)
    (Scheme.Modules.hasDerivedCategory S) _
    (@isPerfect_of_iso S.toRingedSpace (HasDerivedCategory.standard S.Modules) _ _ eStd hstd))

end DCAG.AlgebraicGeometry.PerfectProperDirectImage

end

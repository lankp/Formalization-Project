/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/FiniteTypeOverFieldDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StructureSheafDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteTypeOverField
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.LongExactSequence.Triangulated
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedUniqueness
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedLocalization
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap

/-!
# The structure sheaf of a Gorenstein scheme over a field

Let `X` be a Gorenstein scheme locally of finite type over a field.  Then `𝒪_X`, in degree zero, is
a dualizing complex on `X`: the ring of sections over an affine open is of finite type over the
field, so it has a dualizing complex, and a Gorenstein ring with a dualizing complex is one itself.

## Main results

* `DCAG.Duality.exists_isDualizingComplex_sections_overField`: the ring of sections over an affine
  open of a scheme locally of finite type over a field has a dualizing complex.
* `DCAG.Duality.isDualizingComplex_unit_overField`: `𝒪_X` in degree zero is a dualizing complex.

## References

* [Stacks Project, Tag 0BFQ](https://stacks.math.columbia.edu/tag/0BFQ)
* [Stacks Project, Tag 0BFR](https://stacks.math.columbia.edu/tag/0BFR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u w

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **The ring of sections over an affine open of a scheme locally of finite type over a field has a
dualizing complex.** See also [Stacks, Tag 0BFR (5)]. -/
theorem exists_isDualizingComplex_sections_overField
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] :
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), Dualizing.IsDualizingComplex ω := by
  have hft : (f.appLE ⊤ U (by simp)).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top _) hU (by simp)
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  have hftA : RingHom.FiniteType (algebraMap k Γ(X, U)) := by
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom).FiniteType
    exact hft.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let : Algebra.FiniteType k Γ(X, U) := (RingHom.finiteType_algebraMap).mp hftA
  exact DCAG.Algebraization.exists_isDualizingComplex_of_finiteType_field k Γ(X, U)

/-- **The structure sheaf of a Gorenstein scheme locally of finite type over a field, in degree
zero, is a dualizing complex.** See also [Stacks, Tag 0BFQ (2)]. -/
theorem isDualizingComplex_unit_overField
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    [AlgebraicGeometry.IsGorenstein X] [HasDerivedCategory.{w} X.Modules] :
    IsDualizingComplex ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) := by
  intro U hU
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω⟩ := exists_isDualizingComplex_sections_overField f U hU
  refine ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} Γ(X, U)) 0).obj
    (ModuleCat.of Γ(X, U) Γ(X, U)),
    (Dualizing.exists_isDualizingComplex_iff_regularModule.{u, u} Γ(X, U)
      (isGorensteinRing_sections U hU)).mp ⟨ω, hω⟩, ⟨?_⟩⟩
  refine ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor U.toScheme.Modules 0).mapIso
      (Scheme.Modules.restrictUnitIso U.ι ≪≫
        (Scheme.Modules.restrictUnitIso hU.isoSpec.hom).symm ≪≫
        (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso
          (tildeSelf (R := Γ(X, U))).symm) ≪≫
    (((tilde.functor Γ(X, U) ⋙
      Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategorySingleFunctor 0).app _).symm

end DCAG.Duality

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/EffectiveCartierDerivedSheafHomIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.EffectiveCartierDerivedSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerived
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportQuasicoherent
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafHomExactness
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafFromStructureSheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFromSingle
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexSingleSource
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexVanishingDifferential
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.Divisors.IdealSheafSequence.Basic

/-!
# The derived dual of the structure sheaf of an effective Cartier divisor

Let `i : D ⟶ X` be the closed immersion of an effective Cartier divisor with normal sheaf `𝒩 = i^*
𝒪_X(D)`.  Then `R𝓗om(i_* 𝒪_D, 𝒪_X) ≅ (i_* 𝒩)[-1]` in `D(𝒪_X)`.  Dualizing `0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D
⟶ 0` gives the triangle of the normal exact sequence.

## Main definitions

* `DCAG.Divisors.idealShortComplex`: the sequence `0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D ⟶ 0`.
* `DCAG.Divisors.derivedDual`: the functor `R𝓗om(-, 𝒪_X)` on `D(𝒪_X)`.
* `DCAG.Divisors.idealDerivedSheafHomIso`: the isomorphism `R𝓗om(i_* 𝒪_D, 𝒪_X) ≅ (i_* 𝒩)[-1]`
  ([Stacks, Tag 0B4B]).

## Main results

* `DCAG.Divisors.internalHomPre_divisorIdealMap_eq`: the dual of `ℐ_D ⟶ 𝒪_X` is the canonical
  section of `𝒪_X(D)`.

## References

* [Stacks Project, Tag 0B4B](https://stacks.math.columbia.edu/tag/0B4B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite RingedSpaceModuleAdjunction

attribute [local instance 10000] HasDerivedCategory.standard

universe u d

/-! ### The unit section of `𝓗om(𝒪_X, 𝒪_X)` -/

section UnitIso

variable {Y : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Y)
  (U : TopologicalSpace.Opens Y)

/-- The unit section over `U` corresponds to the identity of `𝒪_U`. -/
theorem unitOverAddEquiv_symm_one :
    (DCAG.SheafOfModules.unitOverAddEquiv Rc (SheafOfModules.unit (structureSheaf Rc)) U).symm
        (1 : (structureSheaf Rc).obj.obj (op U)) =
      𝟙 ((SheafOfModules.unit (structureSheaf Rc)).over U) :=
  (DCAG.SheafOfModules.unitOverAddEquiv Rc
      (SheafOfModules.unit (structureSheaf Rc)) U).injective
    (((DCAG.SheafOfModules.unitOverAddEquiv Rc
      (SheafOfModules.unit (structureSheaf Rc)) U).apply_symm_apply _).trans rfl)

/-- The isomorphism `𝒪_X ≅ 𝓗om(𝒪_X, 𝒪_X)` takes the unit section to the identity. -/
theorem internalHomSheafUnitIso_inv_app_one :
    (DCAG.SheafOfModules.internalHomSheafHom Rc (SheafOfModules.unit (structureSheaf Rc))
          (SheafOfModules.unit (structureSheaf Rc))).sectionsEquiv U
        (((DCAG.SheafOfModules.internalHomSheafUnitIso Rc
            (SheafOfModules.unit (structureSheaf Rc))).inv.val.app (op U))
          (1 : (structureSheaf Rc).obj.obj (op U))) =
      𝟙 ((SheafOfModules.unit (structureSheaf Rc)).over U) := by
  refine (SheafHom.isPostcomp_postcomp (𝟙 (SheafOfModules.unit (structureSheaf Rc)))
    (DCAG.SheafOfModules.unitSheafHom Rc (SheafOfModules.unit (structureSheaf Rc)))
    (DCAG.SheafOfModules.internalHomSheafHom Rc (SheafOfModules.unit (structureSheaf Rc))
      (SheafOfModules.unit (structureSheaf Rc))) U
    (1 : (structureSheaf Rc).obj.obj (op U))).trans ?_
  rw [show SheafOfModules.Hom.over (𝟙 (SheafOfModules.unit (structureSheaf Rc))) U = 𝟙 _ from
    (SheafOfModules.overFunctor (structureSheaf Rc) U).map_id _, Category.comp_id]
  exact unitOverAddEquiv_symm_one Rc U

/-- The isomorphism `𝒪_X ≅ 𝓗om(𝒪_X, 𝒪_X)` takes the unit section to the identity, as a family of
maps of sections. -/
theorem internalHomSheafUnitIso_inv_val_app_one :
    ((DCAG.SheafOfModules.internalHomSheafUnitIso Rc
          (SheafOfModules.unit (structureSheaf Rc))).inv.val.app (op U))
        (1 : (structureSheaf Rc).obj.obj (op U)) =
      𝟙 (((SheafOfModules.unit (structureSheaf Rc)).over U).val) :=
  (congrArg SheafOfModules.Hom.val (internalHomSheafUnitIso_inv_app_one Rc U)).trans rfl

end UnitIso

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]

/-! ### The ideal inclusion as the canonical section -/

/-- The map `𝒪_X ≅ 𝓗om(𝒪_X, 𝒪_X) ⟶ 𝓗om(ℐ_D, 𝒪_X) = 𝒪_X(D)` induced by `ℐ_D ⟶ 𝒪_X` is multiplication
by the canonical section of `𝒪_X(D)`, the first map of the normal exact sequence. -/
theorem internalHomPre_divisorIdealMap_eq :
    (DCAG.SheafOfModules.internalHomSheafUnitIso X.sheaf
        ((normalShortComplex D).X₁)).inv ≫
      AlgebraicGeometry.RingedSite.internalHomPre (DCAG.SheafOfModules.ringedSite X.sheaf)
        (C := (normalShortComplex D).X₁) (DCAG.IdealSheafSequence.divisorIdealMap D) =
      (normalShortComplex D).f :=
  (invertibleSheaf' D).unitHomEquiv.injective
    (Eq.trans
      (PresheafOfModules.sections_ext _ _ (fun U ↦
        (congrArg (fun t ↦ (AlgebraicGeometry.RingedSite.internalHomPre
              (DCAG.SheafOfModules.ringedSite X.sheaf) (C := (normalShortComplex D).X₁)
              (DCAG.IdealSheafSequence.divisorIdealMap D)).val.app U t)
          (internalHomSheafUnitIso_inv_val_app_one X.sheaf U.unop)).trans rfl))
      ((invertibleSheaf' D).unitHomEquiv.apply_symm_apply (canonicalSection' D)).symm)

/-- The structure sheaf is an invertible module. -/
local instance isInvertible_unitModule :
    DCAG.SheafOfModules.IsInvertible (DCAG.SheafOfModules.ringedSite X.sheaf).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).property
      (SheafOfModules.unit (structureSheafRing X.toRingedSpace)) :=
  DCAG.SheafOfModules.isInvertible_unit _ _

/-- The first term of the normal exact sequence, the structure sheaf, is invertible. -/
local instance isInvertible_normalShortComplex_X₁ :
    DCAG.SheafOfModules.IsInvertible (DCAG.SheafOfModules.ringedSite X.sheaf).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O).property
      ((normalShortComplex D).X₁) :=
  DCAG.SheafOfModules.isInvertible_unit _ _

/-! ### The ideal sequence and the triangle it gives -/

/-- The complex `0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D ⟶ 0`. -/
def idealShortComplex : ShortComplex X.Modules :=
  ShortComplex.mk (DCAG.IdealSheafSequence.divisorIdealMap D)
    (DCAG.IdealSheafSequence.divisorQuotientMap D)
    (DCAG.IdealSheafSequence.divisorIdeal_shortExact D).choose

omit [IsEffectiveCartierDivisor D] in
/-- The sequence `0 ⟶ ℐ_D ⟶ 𝒪_X ⟶ i_* 𝒪_D ⟶ 0` is exact. -/
@[sga "6 X 5.2.2"]
theorem idealShortComplex_shortExact : (idealShortComplex D).ShortExact :=
  (DCAG.IdealSheafSequence.divisorIdeal_shortExact D).choose_spec

/-- The functor `R𝓗om(-, 𝒪_X)` on `D(𝒪_X)`. -/
abbrev derivedDual : (DerivedCategory X.Modules)ᵒᵖ ⥤ DerivedCategory X.Modules :=
  (DCAG.SheafOfModules.derivedSheafHom X.sheaf).flip.obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj ((normalShortComplex D).X₁))

/-- `R𝓗om(ℐ_D, 𝒪_X) ≅ 𝒪_X(D)`. -/
def idealDualIso :
    (derivedDual D).obj (op ((DerivedCategory.singleFunctor X.Modules 0).obj
        (negativeTwist' D))) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (normalShortComplex D).X₂ :=
  AlgebraicGeometry.RingedSite.derivedSheafHomSingleIsoOfIsInvertible
    (DCAG.SheafOfModules.ringedSite X.sheaf) (negativeTwist' D) ((normalShortComplex D).X₁)
    (DCAG.SheafOfModules.derivedInternalHom X.sheaf)

/-- `R𝓗om(𝒪_X, 𝒪_X) ≅ 𝓗om(𝒪_X, 𝒪_X)`. -/
def structureDualIsoAux :
    (derivedDual D).obj (op ((DerivedCategory.singleFunctor X.Modules 0).obj
        ((normalShortComplex D).X₁))) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj
        (AlgebraicGeometry.RingedSite.internalHomSheaf
          (DCAG.SheafOfModules.ringedSite X.sheaf) ((normalShortComplex D).X₁)
          ((normalShortComplex D).X₁)) :=
  AlgebraicGeometry.RingedSite.derivedSheafHomSingleIsoOfIsInvertible
    (DCAG.SheafOfModules.ringedSite X.sheaf) ((normalShortComplex D).X₁)
    ((normalShortComplex D).X₁) (DCAG.SheafOfModules.derivedInternalHom X.sheaf)

/-- `R𝓗om(𝒪_X, 𝒪_X) ≅ 𝒪_X`. -/
def structureDualIso :
    (derivedDual D).obj (op ((DerivedCategory.singleFunctor X.Modules 0).obj
        ((normalShortComplex D).X₁))) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (normalShortComplex D).X₁ :=
  structureDualIsoAux D ≪≫ (DerivedCategory.singleFunctor X.Modules 0).mapIso
    (DCAG.SheafOfModules.internalHomSheafUnitIso X.sheaf ((normalShortComplex D).X₁))

/-- Under `R𝓗om(𝒪_X, 𝒪_X) ≅ 𝒪_X` and `R𝓗om(ℐ_D, 𝒪_X) ≅ 𝒪_X(D)`, the dual of `ℐ_D ⟶ 𝒪_X` is the
first map of the normal exact sequence. -/
theorem structureDualIso_comp :
    (derivedDual D).map ((DerivedCategory.singleFunctor X.Modules 0).map
          (idealShortComplex D).f).op ≫ (idealDualIso D).hom =
      (structureDualIso D).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0).map (normalShortComplex D).f := by
  have h := (Iso.inv_comp_eq _).mp (internalHomPre_divisorIdealMap_eq D)
  exact Eq.trans
    (AlgebraicGeometry.RingedSite.derivedSheafHomSingleIsoOfIsInvertible_naturality_source
      (DCAG.SheafOfModules.ringedSite X.sheaf) (B := (normalShortComplex D).X₁)
      (DCAG.SheafOfModules.derivedInternalHom X.sheaf)
      (DCAG.IdealSheafSequence.divisorIdealMap D))
    (Eq.trans
      (congrArg (fun t ↦ (structureDualIsoAux D).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0).map t) h)
      (Eq.trans
        (congrArg (fun t ↦ (structureDualIsoAux D).hom ≫ t)
          ((DerivedCategory.singleFunctor X.Modules 0).map_comp _ _))
        (Category.assoc _ _ _).symm))

/-- `R𝓗om(i_* 𝒪_D, 𝒪_X) ≅ (i_* 𝒩)[-1]` for the normal sheaf `𝒩` of an effective Cartier divisor `D`,
as objects of `D(𝒪_X)`. -/
@[stacks 0B4B "after direct image to `X`"]
def idealDerivedSheafHomIso :
    (derivedDual D).obj (op ((DerivedCategory.singleFunctor X.Modules 0).obj
        (idealShortComplex D).X₃)) ≅
      (DerivedCategory.singleFunctor X.Modules 1).obj (normalShortComplex D).X₃ := by
  have hR := (DCAG.SheafOfModules.exists_distinguished_derivedSheafHom_first X.sheaf
    ((DerivedCategory.singleFunctor X.Modules 0).obj ((normalShortComplex D).X₁))
    (idealShortComplex_shortExact D).singleTriangle
    (idealShortComplex_shortExact D).singleTriangle_distinguished).choose_spec
  have e := isoTriangleOfIso₁₂ _ (normalShortComplex_shortExact D).singleTriangle
    (rot_of_distTriang _ hR)
    (normalShortComplex_shortExact D).singleTriangle_distinguished
    (structureDualIso D) (idealDualIso D) (structureDualIso_comp D)
  exact ((shiftFunctorCompIsoId (DerivedCategory X.Modules) (1 : ℤ) (-1)
      (by ring)).app _).symm ≪≫
    (shiftFunctor (DerivedCategory X.Modules) (-1 : ℤ)).mapIso (Triangle.π₃.mapIso e) ≪≫
    ((DerivedCategory.singleFunctors X.Modules).shiftIso (-1) 1 0 (by ring)).app _

/-! ### Descending along the closed immersion -/

/-- `Ri_* 𝒪_D` is `i_* 𝒪_D` in degree zero. -/
def pushforwardStructureSheafIso :
    (modulePushforward (closedQuotient D).i).mapDerivedCategory.obj
        (AlgebraicGeometry.RingedSite.derivedStructureSheaf
          (DCAG.SheafOfModules.ringedSite (closedQuotient D).Z.sheaf)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (idealShortComplex D).X₃ :=
  ((modulePushforward (closedQuotient D).i).mapDerivedCategorySingleFunctor 0).app
    (SheafOfModules.unit (structureSheafRing D.subscheme.toRingedSpace))

end DCAG.Divisors

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/AssociatedShiftFunctionRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Normalization of the stalks of a complex is local

Let `j : Y ⟶ X` be an open immersion of locally Noetherian schemes and `E` a complex on `X`.  A
shift of the stalk of `E|_Y` at `y` is a normalized dualizing complex if and only if the same shift
of the stalk of `E` at `j(y)` is.

## Main results

* `Dualizing.isNormalizedDualizingComplex_restrictScalars_of_bijective`: normalized dualizing
  complexes under restriction of scalars along an isomorphism of rings.
* `DCAG.Duality.isNormalizedDualizingComplex_derivedStalkOfComplex_restrict_iff`: the equivalence.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w w'

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

/-- Restriction of scalars along an isomorphism of Noetherian local rings preserves normalized
dualizing complexes. -/
theorem isNormalizedDualizingComplex_restrictScalars_of_bijective {A B : Type u} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) (M : DerivedCategory (ModuleCat.{u} B))
    (hM : IsNormalizedDualizingComplex.{u, u} M) :
    IsNormalizedDualizingComplex.{u, u}
      ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.obj M) := by
  let e : A ≃+* B := RingEquiv.ofBijective φ hφ
  let : Algebra B A := e.symm.toRingHom.toAlgebra
  have hflat : (algebraMap B A).Flat := RingHom.Flat.of_bijective e.symm.bijective
  have : Module.Flat B A := hflat
  have : IsLocalHom (algebraMap B A) := IsLocalHom.of_surjective _ e.symm.surjective
  have hmax : (IsLocalRing.maximalIdeal B).map (algebraMap B A) = IsLocalRing.maximalIdeal A :=
    IsLocalRing.map_ringEquiv_maximalIdeal e.symm
  have h := isNormalizedDualizingComplex_extendScalars_of_flat.{u, u, u} hmax M hM
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap B A)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _ hflat
  have eF : ModuleCat.extendScalars.{u, u, u} (algebraMap B A) ≅
      ModuleCat.restrictScalars.{u} φ :=
    DCAG.Duality.extendScalarsSymmIsoRestrictScalars e ≪≫
      ModuleCat.restrictScalarsCongr (by ext; rfl)
  exact (isNormalizedDualizingComplex_congr.{u, u}
    ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ eF).app M)).mp h

end Dualizing

namespace DCAG.Duality

open DCAG.DerivedCategoryComparisons

section OpenImmersion

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

/-- The restriction of a complex along `j`. -/
abbrev restrictComplex (E : CochainComplex X.Modules ℤ) : CochainComplex Y.Modules ℤ :=
  ((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- The stalk of `E` at `j(y)` is the stalk of `E|_Y` at `y`, with scalars restricted along
`𝒪_{X,j(y)} ≅ 𝒪_{Y,y}`. -/
theorem nonempty_derivedStalkOfComplex_iso_restrictScalars (y : Y)
    (E : CochainComplex X.Modules ℤ) :
    Nonempty (derivedStalkOfComplex (j y) E ≅
      (ModuleCat.restrictScalars.{u} (j.stalkMap y).hom).mapDerivedCategory.obj
        (derivedStalkOfComplex y (restrictComplex j E))) := by
  let R := ModuleCat.restrictScalars.{u} (j.stalkMap y).hom
  have eC : ((modulesStalkFunctor (j y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E ≅
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((modulesStalkFunctor y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (restrictComplex j E)) :=
    (NatIso.mapHomologicalComplex (restrictStalkModuleNatIso j y) (ComplexShape.up ℤ)).symm.app E
  exact ⟨DerivedCategory.Q.mapIso eC ≪≫ (R.mapDerivedCategoryFactors.app _).symm⟩

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- For an open immersion `j : Y ⟶ X` and `y` in `Y`, the shift by `-n` of the stalk of `E|_Y` at
`y` is a normalized dualizing complex if and only if that of the stalk of `E` at `j(y)` is. -/
theorem isNormalizedDualizingComplex_derivedStalkOfComplex_restrict_iff (y : Y)
    (E : CochainComplex X.Modules ℤ) (n : ℤ) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
        ((derivedStalkOfComplex y (restrictComplex j E))⟦-n⟧) ↔
      Dualizing.IsNormalizedDualizingComplex.{u, u} ((derivedStalkOfComplex (j y) E)⟦-n⟧) := by
  have hbij : Function.Bijective (j.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (j.stalkMap y)
  let R := ModuleCat.restrictScalars.{u} (j.stalkMap y).hom
  obtain ⟨e⟩ := nonempty_derivedStalkOfComplex_iso_restrictScalars j y E
  have eS : (derivedStalkOfComplex (j y) E)⟦-n⟧ ≅
      R.mapDerivedCategory.obj ((derivedStalkOfComplex y (restrictComplex j E))⟦-n⟧) :=
    (shiftFunctor _ (-n)).mapIso e ≪≫ ((R.mapDerivedCategory.commShiftIso (-n)).app _).symm
  refine ⟨fun h ↦ (Dualizing.isNormalizedDualizingComplex_congr.{u, u} eS).mpr
    (Dualizing.isNormalizedDualizingComplex_restrictScalars_of_bijective _ hbij _ h), fun h ↦ ?_⟩
  let ψ : X.presheaf.stalk (j y) ≃+* Y.presheaf.stalk y := RingEquiv.ofBijective _ hbij
  let R' := ModuleCat.restrictScalars.{u} ψ.symm.toRingHom
  have h' := Dualizing.isNormalizedDualizingComplex_restrictScalars_of_bijective
    ψ.symm.toRingHom ψ.symm.bijective _ ((Dualizing.isNormalizedDualizingComplex_congr.{u, u}
      eS).mp h)
  have eId : R ⋙ R' ≅ 𝟭 _ :=
    (ModuleCat.restrictScalarsComp' ψ.symm.toRingHom (j.stalkMap y).hom (RingHom.id _)
      (by ext a; exact (ψ.apply_symm_apply a).symm)).symm ≪≫ ModuleCat.restrictScalarsId _
  refine (Dualizing.isNormalizedDualizingComplex_congr.{u, u} ?_).mp h'
  exact (mapDerivedCategoryCompIso R R').symm.app _ ≪≫
    (mapDerivedCategoryIsoOfNatIso _ _ eId).app _ ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso.app _

end OpenImmersion

end DCAG.Duality

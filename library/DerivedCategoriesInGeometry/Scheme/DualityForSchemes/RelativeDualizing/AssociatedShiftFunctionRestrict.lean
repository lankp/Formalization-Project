/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/AssociatedShiftFunctionRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

/-!
# The dimension function of a complex is local

Let `j : Y ⟶ X` be an open immersion of locally Noetherian schemes and `K ∈ D(𝒪_X)`. The stalk of
`K|_Y` at `y` is the stalk of `K` at `j y`, read over `𝒪_{Y,y} ≅ 𝒪_{X,j y}`, so a shift of one is
a normalized dualizing complex exactly when the same shift of the other is. Hence the function
`δ` of [Stacks, Tag 0AWF] of `K|_Y` is the restriction of that of `K`.

## Main results

* `Dualizing.isNormalizedDualizingComplex_restrictScalars_of_bijective` — a normalized dualizing
  complex stays normalized under restriction of scalars along a ring isomorphism.
* `DCAG.Duality.isNormalizedDualizingComplex_derivedStalkOfComplex_restrict_iff` — the stalk of
  the restriction of a complex is normalized exactly when the stalk of the complex is.

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
* [Stacks Project, Tag 0AWD](https://stacks.math.columbia.edu/tag/0AWD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w w'

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

/-- **Restriction of scalars along a ring isomorphism preserves normalized dualizing complexes.**
For a bijective ring map `φ : A → B` of Noetherian local rings, restriction of scalars along `φ`
is extension of scalars along `φ⁻¹`, a flat local map carrying the maximal ideal onto the maximal
ideal, so [Stacks, Tag 0AWD] applies. -/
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
    extendScalars_preservesFiniteLimits_of_flat' _ hflat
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

/-- The degreewise restriction of a complex along `j`. -/
abbrev restrictComplex (E : CochainComplex X.Modules ℤ) : CochainComplex Y.Modules ℤ :=
  ((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- **The stalk of a restricted complex.** The derived stalk of `E` at `j y` is the restriction of
scalars along the stalk map of the derived stalk of `E|_Y` at `y`. -/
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

/-- **Normalization of a stalk is local.** For an open immersion `j : Y ⟶ X`, a complex `E` on
`X`, `y ∈ Y` and `n ∈ ℤ`, the shifted derived stalk of `E|_Y` at `y` is a normalized dualizing
complex over `𝒪_{Y,y}` exactly when the shifted derived stalk of `E` at `j y` is one over
`𝒪_{X,j y}`. -/
theorem isNormalizedDualizingComplex_derivedStalkOfComplex_restrict_iff (y : Y)
    (E : CochainComplex X.Modules ℤ) (n : ℤ) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
        ((derivedStalkOfComplex y (restrictComplex j E))⟦-n⟧) ↔
      Dualizing.IsNormalizedDualizingComplex.{u, u} ((derivedStalkOfComplex (j y) E)⟦-n⟧) := by
  have := isIso_stalkMap_of_isOpenImmersion j y
  have hbij : Function.Bijective (j.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (j.stalkMap y)
  let R := ModuleCat.restrictScalars.{u} (j.stalkMap y).hom
  obtain ⟨e⟩ := nonempty_derivedStalkOfComplex_iso_restrictScalars j y E
  have eS : (derivedStalkOfComplex (j y) E)⟦-n⟧ ≅
      R.mapDerivedCategory.obj ((derivedStalkOfComplex y (restrictComplex j E))⟦-n⟧) :=
    (shiftFunctor _ (-n)).mapIso e ≪≫ ((R.mapDerivedCategory.commShiftIso (-n)).app _).symm
  refine ⟨fun h => (Dualizing.isNormalizedDualizingComplex_congr.{u, u} eS).mpr
    (Dualizing.isNormalizedDualizingComplex_restrictScalars_of_bijective _ hbij _ h), fun h => ?_⟩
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

end

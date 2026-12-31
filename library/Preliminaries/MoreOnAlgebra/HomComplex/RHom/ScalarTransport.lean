/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/ScalarRestrictionComponent.lean
StacksFrontier/Homology/HomComplex/RHom/ScalarRestrictionTransport.lean
StacksFrontier/Homology/HomComplex/RHom/ScalarTransportReconciliation.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexChangeOfRings.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.Categories.Localization.EquivalenceAdjunction
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedInternalHom

/-!
# Derived Hom in a free universe of modules

Derived Hom is constructed for a ring and modules in one universe.  For modules in a larger universe
the ring is lifted, by the equivalence `D(R) ≌ D(ULift R)`.

## Main definitions

* `DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence`: the equivalence.
* `DCAG.DerivedHom.ScalarTransportedInternalHom.hom`: derived Hom in a free universe.
* `DCAG.DerivedHom.BaseChange.scalarRestrictionIso`: restriction of scalars commutes with the lift.

## Main results

* `DCAG.DerivedHom.BaseChange.scalarRestrictionIso_hom_app_Q`: its value on a complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe u v w uR uA uM

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedHom

namespace ScalarTransportedInternalHom

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- The derived equivalence induced by the isomorphism `ULift.{v} R ≃+* R`.  The universes of the
ring, of the modules and of the morphisms in the derived category are independent. -/
def scalarEquivalence :
    DerivedCategory (ModuleCat.{max u v} R) ≌
      DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)) :=
  CategoryTheory.Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv : ULift.{v} R ≃+* R))

/-- The functor of `scalarEquivalence R` is additive. -/
instance : (scalarEquivalence.{u, v, w} R).functor.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{v} R ≃+* R).toRingHom).mapDerivedCategory.Additive

/-- The inverse of `scalarEquivalence R` is additive. -/
instance : (scalarEquivalence.{u, v, w} R).inverse.Additive :=
  inferInstanceAs (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{v} R ≃+* R).symm.toRingHom).mapDerivedCategory.Additive

/-- Derived internal Hom for modules in a free universe: lift the scalars, apply the derived
internal Hom of the common universe, and restrict the scalars back to `R`. -/
def hom :
    (DerivedCategory (ModuleCat.{max u v} R))ᵒᵖ × DerivedCategory (ModuleCat.{max u v} R) ⥤
      DerivedCategory (ModuleCat.{max u v} R) :=
  Functor.prod (scalarEquivalence R).functor.op (scalarEquivalence R).functor ⋙
    (derivedHomAdjunction (R := ULift.{v} R)).hom ⋙ (scalarEquivalence R).inverse

/-- For a K-injective target the Hom complex computes derived internal Hom.  It is an abbreviation:
the comparison that belongs to the adjunction. -/
abbrev Model.homComplexIso {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
    (L I : CochainComplex (ModuleCat.{u} R) ℤ) [I.IsKInjective] :
    (DerivedInternalHom.Model.hom R).obj
        (Opposite.op (DerivedCategory.Q.obj L), DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (CochainComplex.HomComplexR R L I) :=
  (DerivedInternalHom.Model.adjunction R).homIso L I

/-- The derived internal Hom `hom R` agrees with that of `derivedHomAdjunctionOverRing R`. -/
theorem hom_obj (L M : DerivedCategory (ModuleCat.{max u v} R)) :
    (hom.{u, v, w} R).obj (Opposite.op L, M) =
      (derivedHomAdjunctionOverRing.{u, v, w} R).hom.obj (Opposite.op L, M) :=
  rfl

/-- The equivalence of complexes of modules given by `ULift.{v} R ≃+* R`.  It is an abbreviation so
that the lemmas on equivalences of complexes apply. -/
abbrev uliftComplexEquivalence :=
  (uliftModuleEquivalence.{u, max u v, v} R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The adjunction of the equivalence of derived categories which an exact equivalence induces. -/
private theorem mapDerivedCategoryEquivalenceOfEquivalence_toAdjunction_eq
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (e : C ≌ D)
    [e.functor.Additive] [e.inverse.Additive]
    [Limits.PreservesFiniteLimits e.functor] [Limits.PreservesFiniteColimits e.functor]
    [Limits.PreservesFiniteLimits e.inverse] [Limits.PreservesFiniteColimits e.inverse] :
    (CategoryTheory.Equivalence.mapDerivedCategory e).toAdjunction =
      DCAG.Localization.adjunctionOfSquares (e.mapHomologicalComplex (ComplexShape.up ℤ))
        DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        e.functor.mapDerivedCategory e.inverse.mapDerivedCategory
        e.functor.mapDerivedCategoryFactors e.inverse.mapDerivedCategoryFactors :=
  let ec := e.mapHomologicalComplex (ComplexShape.up ℤ)
  DCAG.Localization.equivalence_toAdjunction ec
    DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    e.functor.mapDerivedCategory e.inverse.mapDerivedCategory
    e.functor.mapDerivedCategoryFactors e.inverse.mapDerivedCategoryFactors
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.inverse.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ec.unitIso.symm _ ≪≫ Functor.leftUnitor _)

private theorem derivedScalarEquivalence_toAdjunction_eq :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction =
      DCAG.Localization.adjunctionOfSquares (uliftComplexEquivalence.{u, v} R)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors :=
  mapDerivedCategoryEquivalenceOfEquivalence_toAdjunction_eq _

private theorem scalarEquivalence_toAdjunction_eq :
    (scalarEquivalence.{u, v, w} R).toAdjunction =
      DCAG.Localization.adjunctionOfSquares (uliftComplexEquivalence.{u, v} R).symm
        DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors :=
  DCAG.Localization.equivalence_toAdjunction (uliftComplexEquivalence.{u, v} R).symm
    _ _ _ _ _ _ _ _ _

private theorem derivedScalarEquivalence_toAdjunction_eq_symm :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction =
      (scalarEquivalence.{u, v, w} R).symm.toAdjunction := by
  have key := DCAG.Localization.adjunctionOfSquares_unit_comp_symm_counit
    (uliftComplexEquivalence.{u, v} R)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} (ULift.{v} R)) (ComplexShape.up ℤ))
    DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))
    (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory
    (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory
    (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors
    (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors
  rw [← congrArg Adjunction.unit (derivedScalarEquivalence_toAdjunction_eq.{u, v, w} R),
    ← congrArg Adjunction.counit (scalarEquivalence_toAdjunction_eq.{u, v, w} R)] at key
  exact Adjunction.ext ((Iso.comp_hom_eq_id (scalarEquivalence.{u, v, w} R).counitIso).1 key)

/-- The unit of `derivedScalarEquivalence` is the inverse counit of `scalarEquivalence`. -/
theorem derivedScalarEquivalence_unitIso :
    (derivedScalarEquivalence.{u, v, w} R).unitIso =
      (scalarEquivalence.{u, v, w} R).counitIso.symm :=
  Iso.ext (congrArg Adjunction.unit (derivedScalarEquivalence_toAdjunction_eq_symm.{u, v, w} R))

/-- The counit of `derivedScalarEquivalence` is the inverse unit of `scalarEquivalence`. -/
theorem derivedScalarEquivalence_counit_app (M : DerivedCategory (ModuleCat.{max u v} R)) :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction.counit.app M =
      (scalarEquivalence.{u, v, w} R).unitIso.inv.app M :=
  congr(($(derivedScalarEquivalence_toAdjunction_eq_symm.{u, v, w} R)).counit.app M)

/-- The counit of the inverse of `derivedScalarEquivalence` is the counit of
`scalarEquivalence`. -/
theorem derivedScalarEquivalence_symm_counit_app
    (Z : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    (derivedScalarEquivalence.{u, v, w} R).symm.toAdjunction.counit.app Z =
      (scalarEquivalence.{u, v, w} R).counitIso.hom.app Z :=
  congr(($(derivedScalarEquivalence_unitIso.{u, v, w} R)).inv.app Z)

/-- The counit of `derivedScalarEquivalence` on the image of a complex, in terms of the counit of
the equivalence of complexes. -/
theorem derivedScalarEquivalence_counit_app_Q
    (Y : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (derivedScalarEquivalence.{u, v, w} R).toAdjunction.counit.app (DerivedCategory.Q.obj Y) =
      (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategory.map
          ((uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors.hom.app Y) ≫
        (uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors.hom.app
            ((uliftComplexEquivalence.{u, v} R).inverse.obj Y) ≫
          DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} R).counitIso.hom.app Y) := by
  rw [derivedScalarEquivalence_toAdjunction_eq.{u, v, w} R]
  exact DCAG.Localization.adjunctionOfSquares_counit_app _ _ _ _ _ _ _ _ _ Y

/-- The counit of the inverse of `derivedScalarEquivalence` on the image of a complex, in terms of
the inverse unit of the equivalence of complexes. -/
theorem derivedScalarEquivalence_symm_counit_app_Q
    (X : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
    (derivedScalarEquivalence.{u, v, w} R).symm.toAdjunction.counit.app
        (DerivedCategory.Q.obj X) =
      (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategory.map
          ((uliftModuleEquivalence.{u, max u v, v} R).functor.mapDerivedCategoryFactors.hom.app X) ≫
        (uliftModuleEquivalence.{u, max u v, v} R).inverse.mapDerivedCategoryFactors.hom.app
            ((uliftComplexEquivalence.{u, v} R).functor.obj X) ≫
          DerivedCategory.Q.map ((uliftComplexEquivalence.{u, v} R).unitIso.inv.app X) := by
  refine (derivedScalarEquivalence_symm_counit_app.{u, v, w} R _).trans <|
    congr(($(scalarEquivalence_toAdjunction_eq.{u, v, w} R)).counit.app (DerivedCategory.Q.obj X))
      |>.trans ?_
  exact DCAG.Localization.adjunctionOfSquares_counit_app _ _ _ _ _ _ _ _ _ X

end ScalarTransportedInternalHom

namespace BaseChange

open ScalarTransportedInternalHom DCAG.DerivedCategoryComparisons

/-- The inverse of `scalarEquivalence B` on complexes: derived restriction of scalars along
`ULift.ringEquiv.symm`. -/
def scalarEquivalenceInverseFactors (B : Type u) [CommRing B] :
    DerivedCategory.Q ⋙ (scalarEquivalence.{u, v} B).inverse ≅
      (ModuleCat.restrictScalars.{max u v}
          (ULift.ringEquiv : ULift.{v} B ≃+* B).symm.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (ModuleCat.restrictScalars.{max u v}
    (ULift.ringEquiv : ULift.{v} B ≃+* B).symm.toRingHom).mapDerivedCategoryFactors

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- Restriction of scalars along `f` commutes with the lift of scalars. -/
@[no_expose]
def scalarRestrictionIso :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    (scalarEquivalence.{uA, max uR uA uM} A).inverse ⋙
        (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory ≅
      (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory ⋙
        (scalarEquivalence.{uR, max uR uA uM} R).inverse := by
  intro f'
  let upR := (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).symm.toRingHom
  let upA := (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom
  exact (DerivedCategoryComparisons.mapDerivedCategoryCompIso
      (ModuleCat.restrictScalars.{max uR uA uM} upA)
      (ModuleCat.restrictScalars.{max uR uA uM} f)).symm ≪≫
    mapDerivedCategoryIsoOfNatIso _ _
      ((ModuleCat.restrictScalarsComp.{max uR uA uM} f upA).symm ≪≫
        ModuleCat.restrictScalarsComp'.{max uR uA uM} upR f' (upA.comp f) rfl) ≪≫
    DerivedCategoryComparisons.mapDerivedCategoryCompIso
      (ModuleCat.restrictScalars.{max uR uA uM} f')
      (ModuleCat.restrictScalars.{max uR uA uM} upR)

private lemma comp_iso_cancel {C : Type*} [Category* C] {X₁ X₂ X₃ X₃' X₄ X₄' X₅ X₆ Z : C}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (i : X₃' ≅ X₃) (c : X₃ ⟶ X₄) (c₁ : X₃ ⟶ Z) (c₂ : Z ⟶ X₄)
    (j : X₄' ≅ X₄) (d : X₄ ⟶ X₅) (e : X₅ ⟶ X₆) (h : c = c₁ ≫ c₂) :
    (a ≫ b ≫ i.inv) ≫ (i.hom ≫ c ≫ j.inv) ≫ j.hom ≫ d ≫ e = a ≫ b ≫ c₁ ≫ c₂ ≫ d ≫ e := by
  simp [h]

/-- `scalarRestrictionIso f` on the image of a complex. -/
theorem scalarRestrictionIso_hom_app_Q
    (X : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    let upR := (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).symm.toRingHom
    let upA := (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).symm.toRingHom
    let U := ModuleCat.restrictScalars.{max uR uA uM} f
    let U' := ModuleCat.restrictScalars.{max uR uA uM} f'
    let RA := ModuleCat.restrictScalars.{max uR uA uM} upA
    (scalarRestrictionIso.{uR, uA, uM} f).hom.app (DerivedCategory.Q.obj X) =
      (U.mapDerivedCategory.map
          ((scalarEquivalenceInverseFactors.{uA, max uR uA uM} A).hom.app X) ≫
        U.mapDerivedCategoryFactors.hom.app
            ((RA.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
              (ModuleCat.restrictScalarsComp f upA).symm (ComplexShape.up ℤ)).hom.app X) ≫
            DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
                (ModuleCat.restrictScalarsComp' upR f' (upA.comp f)
                  (RingHom.ext fun _ ↦ rfl)).symm (ComplexShape.up ℤ)).inv.app X) ≫
              (scalarEquivalenceInverseFactors.{uR, max uR uA uM} R).inv.app
                  ((U'.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
                (scalarEquivalence.{uR, max uR uA uM} R).inverse.map
                  (U'.mapDerivedCategoryFactors.inv.app X) :
        ((scalarEquivalence.{uA, max uR uA uM} A).inverse ⋙ U.mapDerivedCategory).obj
            (DerivedCategory.Q.obj X) ⟶
          (U'.mapDerivedCategory ⋙ (scalarEquivalence.{uR, max uR uA uM} R).inverse).obj
            (DerivedCategory.Q.obj X)) := by
  intro f' upR upA U U' RA
  refine congr($(mapDerivedCategoryCompIso_inv_app_Q RA U X) ≫
    $(mapDerivedCategoryIsoOfNatIso_hom_app_Q _ _ _ X) ≫
      $(mapDerivedCategoryCompIso_hom_app_Q U' _ X)).trans ?_
  refine comp_iso_cancel _ _ ((RA ⋙ U).mapDerivedCategoryFactors.app X) _ _ _
    ((U' ⋙ _).mapDerivedCategoryFactors.app X) _ _ ?_
  exact (congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun _ ↦ rfl)).trans
    (DerivedCategory.Q.map_comp
      ((Functor.mapHomologicalComplexCompIso
        (ModuleCat.restrictScalarsComp f upA).symm (ComplexShape.up ℤ)).hom.app X)
      ((Functor.mapHomologicalComplexCompIso (ModuleCat.restrictScalarsComp' upR f' (upA.comp f)
        (RingHom.ext fun _ ↦ rfl)).symm (ComplexShape.up ℤ)).inv.app X))

/-- The inverse of the comparison of restriction of scalars with the lift of scalars, transported to
the other side of the two equivalences. -/
theorem scalarRestrictionTransportedIso_inv_app
    (M : DerivedCategory (ModuleCat.{max uR uA uM} A)) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    let E := scalarEquivalence.{uR, max uR uA uM} R
    let S := scalarEquivalence.{uA, max uR uA uM} A
    let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
    let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
    let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫ (Functor.associator _ _ _).symm)
    τ.inv.app M =
      E.counitIso.inv.app (V.obj (S.functor.obj M)) ≫
        E.functor.map (δ.inv.app (S.functor.obj M) ≫ U.map (S.unitIso.inv.app M)) := by
  intro f' E S U V δ τ
  simp [τ, Iso.compInverseIso_inv_app, Iso.inverseCompIso_hom_app]

end BaseChange

end DCAG.DerivedHom

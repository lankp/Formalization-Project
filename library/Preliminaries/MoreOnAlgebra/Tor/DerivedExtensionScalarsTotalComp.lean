/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsTotalComp.lean
StacksFrontier/Homology/Tor/DerivedExtensionScalarsCongr.lean
StacksFrontier/Homology/Tor/DerivedExtensionScalarsComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Functoriality of derived extension of scalars in the ring

Derived extension of scalars along the identity is the identity functor, and `(- ⊗ᴸ_A B) ⊗ᴸ_B C` is
`- ⊗ᴸ_A C` for `f : A →+* B` and `g : B →+* C`, naturally. Both isomorphisms come from the universal
property of the total left derived functor: the comparisons with degreewise extension of scalars are
isomorphisms on K-flat complexes, and extension of scalars preserves K-flatness.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsComp`: the isomorphism `(-
  ⊗ᴸ_A B) ⋙ (- ⊗ᴸ_B C) ≅ - ⊗ᴸ_A C`.
* `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalarsId`: the isomorphism of the
  identity functor with derived extension of scalars along the identity.
* `CochainComplex.DerivedExtensionScalars.extendScalarsComparison`: the comparison, its target
  written as a composite.
* `DCAG.DerivedExtensionScalarsComp.derivedExtensionScalarsCompIso`: the first isomorphism for
  modules in the universe of the rings.

## Implementation notes

`HasDerivedCategory` carries the localized category as data, so each ring has its own model.

## References

* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v wA wB wC wD

namespace CochainComplex.DerivedExtensionScalars

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- Degreewise extension of scalars along a composite, followed by localization, is the composite of
the two. -/
def extensionOfScalarsComplexComp
    [HasDerivedCategory.{wC} (ModuleCat.{max u v} C)] (f : A →+* B) (g : B →+* C) :
    extensionOfScalarsComplex.{u, u, v} (g.comp f) ≅
      (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        extensionOfScalarsComplex.{u, u, v} g :=
  Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (ComplexShape.up ℤ))
    DerivedCategory.Q

/-- Degreewise extension of scalars along the identity, followed by localization, is localization.
-/
def extensionOfScalarsComplexId (R : Type u) [CommRing R]
    [HasDerivedCategory.{wA} (ModuleCat.{max u v} R)] :
    extensionOfScalarsComplexGeneral.{u, v, u} (RingHom.id R) ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} R) :=
  Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsId.{u, max u v} R) (ComplexShape.up ℤ))
    DerivedCategory.Q

section Comp

variable [HasDerivedCategory.{wA} (ModuleCat.{max u v} A)]
  [HasDerivedCategory.{wB} (ModuleCat.{max u v} B)]
  [HasDerivedCategory.{wC} (ModuleCat.{max u v} C)]

/-- The comparison of the composite of two derived extensions of scalars with degreewise extension
of scalars along the composite. -/
private def compComparison (f : A →+* B) (g : B →+* C) :
    DerivedCategory.Q ⋙ ((totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
      (totalDerivedExtensionScalars.{u, u, v} g).functor) ⟶
        extensionOfScalarsComplexGeneral.{u, v, u} (g.comp f) :=
  Functor.whiskerRight (totalDerivedExtensionScalars.{u, u, v} f).comparison
      (totalDerivedExtensionScalars.{u, u, v} g).functor ≫
    Functor.whiskerLeft ((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (totalDerivedExtensionScalars.{u, u, v} g).comparison ≫
    (extensionOfScalarsComplexComp.{u, v, wC} f g).inv

/-- The value of the composite comparison on a complex. -/
private lemma compComparison_app (f : A →+* B) (g : B →+* C)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (compComparison.{u, v} f g).app P =
      (totalDerivedExtensionScalars.{u, u, v} g).functor.map
          ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) ≫
        (totalDerivedExtensionScalars.{u, u, v} g).comparison.app
          (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        (extensionOfScalarsComplexComp.{u, v, wC} f g).inv.app P :=
  rfl

/-- The map from the composite of two derived extensions of scalars to the one along the composite,
by the universal property. -/
private def compHom (f : A →+* B) (g : B →+* C) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
      (totalDerivedExtensionScalars.{u, u, v} g).functor ⟶
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor :=
  (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.leftDerivedLift
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (.up ℤ)) _
    (compComparison f g)

/-- The map `compHom` followed by the comparison is `compComparison`. -/
private lemma compHom_fac (f : A →+* B) (g : B →+* C)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (compHom.{u, v} f g).app (DerivedCategory.Q.obj P) ≫
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P =
    (compComparison.{u, v} f g).app P :=
  (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.leftDerived_fac_app
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (.up ℤ)) _
    (compComparison f g) P

/-- The map `compHom` is an isomorphism: the comparisons are isomorphisms on K-flat complexes, and
every object is the image of one. -/
private lemma isIso_compHom_app (f : A →+* B) (g : B →+* C)
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    IsIso ((compHom.{u, v} f g).app X) := by
  have hα (P : CochainComplex (ModuleCat.{max u v} A) ℤ) (hP : P.KFlat) :
      IsIso ((compHom.{u, v} f g).app (DerivedCategory.Q.obj P)) := by
    have hD := (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison_isIso_of_kFlat P hP
    have hfP := (totalDerivedExtensionScalars.{u, u, v} f).comparison_isIso_of_kFlat P hP
    have hgP := (totalDerivedExtensionScalars.{u, u, v} g).comparison_isIso_of_kFlat
      (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P)
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, v} f P hP)
    have t₁ : IsIso ((totalDerivedExtensionScalars.{u, u, v} g).functor.map
      ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P)) := inferInstance
    have t₃ : IsIso ((extensionOfScalarsComplexComp.{u, v, wC} f g).inv.app P) := inferInstance
    have : IsIso ((compComparison.{u, v} f g).app P) := by
      rw [compComparison_app]
      exact IsIso.comp_isIso' t₁ (IsIso.comp_isIso' hgP t₃)
    rw [← compHom_fac] at this
    exact IsIso.of_isIso_comp_right _
      ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P)
  obtain ⟨P, p, hP, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, v}
    (DerivedCategory.Q.objPreimage X)
  exact (NatTrans.isIso_app_iff_of_iso (compHom.{u, v} f g)
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)).mp (hα P hP)

/-- Derived extension of scalars along `f : A →+* B` and then along `g : B →+* C` is derived
extension of scalars along `g.comp f`. -/
@[no_expose]
def totalDerivedExtensionScalarsComp (f : A →+* B) (g : B →+* C) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, v} g).functor ≅
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor :=
  @asIso _ _ _ _ (compHom.{u, v} f g)
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ (compHom.{u, v} f g)
      fun X ↦ isIso_compHom_app.{u, v} f g X)

/-- The isomorphism `totalDerivedExtensionScalarsComp` is compatible with the comparisons of the
three functors with degreewise extension of scalars. -/
theorem totalDerivedExtensionScalarsComp_hom_app_comp_comparison (f : A →+* B) (g : B →+* C)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (totalDerivedExtensionScalarsComp.{u, v} f g).hom.app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P =
      (totalDerivedExtensionScalars.{u, u, v} g).functor.map
          ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) ≫
        (totalDerivedExtensionScalars.{u, u, v} g).comparison.app
          (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P) ≫
        (extensionOfScalarsComplexComp.{u, v, wC} f g).inv.app P :=
  compHom_fac f g P

end Comp

section Unit

variable [HasDerivedCategory.{wA} (ModuleCat.{max u v} A)]
  [HasDerivedCategory.{wB} (ModuleCat.{max u v} B)]

/-- Derived extension of scalars along the identity of `R` is the identity functor of `D(R)`. -/
@[no_expose]
def totalDerivedExtensionScalarsId (R : Type u) [CommRing R]
    [HasDerivedCategory.{wA} (ModuleCat.{max u v} R)] :
    𝟭 (DerivedCategory (ModuleCat.{max u v} R)) ≅
      (totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)).functor := by
  let D := totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)
  let e : DerivedCategory.Q ⋙ 𝟭 (DerivedCategory (ModuleCat.{max u v} R)) ≅
      extensionOfScalarsComplexGeneral.{u, v, u} (RingHom.id R) :=
    (Functor.rightUnitor _) ≪≫ (extensionOfScalarsComplexId.{u, v, wA} R).symm
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) _ e
  change 𝟭 _ ≅ D.functor
  letI : D.functor.IsLeftDerivedFunctor D.comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) := D.isLeftDerived
  exact Functor.leftDerivedUnique D.functor (𝟭 _) e.hom D.comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ))

end Unit

/-- The comparison of derived extension of scalars along `ψ` with degreewise extension of scalars,
its target written as a composite with the localization functor. -/
def extendScalarsComparison (ψ : A →+* C)
    [HasDerivedCategory.{wA} (ModuleCat.{u} A)] [HasDerivedCategory.{wC} (ModuleCat.{u} C)] :
    DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} ψ).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (totalDerivedExtensionScalars.{u, u, u} ψ).comparison

end CochainComplex.DerivedExtensionScalars

namespace DCAG.DerivedExtensionScalarsComp

open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)

/-- Degreewise extension of scalars along `f` and then along `g`, followed by localization, is
degreewise extension of scalars along `g ∘ f`. -/
def extensionScalarsComplexCompIso :
    (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        extensionOfScalarsComplex.{u, u, u} g ≅
      extensionOfScalarsComplex.{u, u, u} (g.comp f) :=
  Functor.isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm
      (ComplexShape.up ℤ)) DerivedCategory.Q

/-- The isomorphism `totalDerivedExtensionScalarsComp` for modules in the universe of the rings and
the standard models of the derived categories. -/
def derivedExtensionScalarsCompIso :
    (totalDerivedExtensionScalars.{u, u, u} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} g).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} (g.comp f)).functor :=
  totalDerivedExtensionScalarsComp.{u, u} f g

/-- The isomorphism `derivedExtensionScalarsCompIso` is compatible with the comparisons of the three
functors with degreewise extension of scalars. -/
theorem derivedExtensionScalarsCompIso_hom_app_comp_comparison
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedExtensionScalarsCompIso f g).hom.app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, u} (g.comp f)).comparison.app P =
      (totalDerivedExtensionScalars.{u, u, u} g).functor.map
          ((totalDerivedExtensionScalars.{u, u, u} f).comparison.app P) ≫
        (totalDerivedExtensionScalars.{u, u, u} g).comparison.app
          (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        (extensionScalarsComplexCompIso f g).hom.app P :=
  totalDerivedExtensionScalarsComp_hom_app_comp_comparison.{u, u} f g P

end DCAG.DerivedExtensionScalarsComp

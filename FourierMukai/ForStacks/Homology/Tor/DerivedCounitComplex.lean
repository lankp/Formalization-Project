/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Homology.HomComplex.RHom.HomModuleBaseChange

/-!
# The counit of derived extension of scalars on complexes

Let `f : A →+* B` be a homomorphism of commutative rings, `N` a complex of `B`-modules and
`w : W ⟶ N` a quasi-isomorphism of complexes of `A`-modules from a K-flat complex `W` to the
restriction of `N`.  Then `B ⊗[A] W` computes `B ⊗ᴸ_A N`, and the counit `B ⊗ᴸ_A N ⟶ N` of
derived extension and restriction of scalars is the morphism `B ⊗[A] W ⟶ N` of complexes adjoint
to `w`.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.restrictAdjunction`: AxiomMath's adjunction between
  derived extension and derived restriction of scalars (Stacks 0GMT), for the chosen model.
* `CochainComplex.DerivedExtensionScalars.extensionIsoOfKFlat`: the isomorphism of `B ⊗[A] W`
  with `B ⊗ᴸ_A N`.

## Main results

* `CochainComplex.DerivedExtensionScalars.extensionIsoOfKFlat_hom_comp_counit`: the counit.

## References

* [Stacks, Tag 0GMT]
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- Derived extension of scalars along `f` is left adjoint to derived restriction of scalars
(AxiomMath's `derivedExtensionScalarsAdjunction`, Stacks 0GMT, for the chosen model). -/
def restrictAdjunction :
    (totalDerivedExtensionScalars.{u, u, u} f).functor ⊣
      (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory :=
  letI c : DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q := (totalDerivedExtensionScalars.{u, u, u} f).comparison
  haveI : (totalDerivedExtensionScalars.{u, u, u} f).functor.IsLeftDerivedFunctor c
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived
  derivedExtensionScalarsAdjunction.{u, u, u} f (totalDerivedExtensionScalars.{u, u, u} f).functor c

/-- On a complex, the unit of derived extension and restriction of scalars is the termwise unit
(AxiomMath's `unit_app_Q_comp_map_comparison`). -/
lemma restrictAdjunction_unit_app_Q (W : CochainComplex (ModuleCat.{u} A) ℤ) :
    (restrictAdjunction f).unit.app (DerivedCategory.Q.obj W) ≫
        (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} f).comparison.app W) =
      DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
          f).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app W) ≫
        (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.inv.app
          (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj W) :=
  letI := f.toAlgebra
  letI c : DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    (totalDerivedExtensionScalars.{u, u, u} f).comparison
  haveI : (totalDerivedExtensionScalars.{u, u, u} f).functor.IsLeftDerivedFunctor c
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) :=
    (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived
  StacksDraft.DerivedHom.HomModuleBaseChange.unit_app_Q_comp_map_comparison (R := A) (A := B)
    (totalDerivedExtensionScalars.{u, u, u} f).functor c W

variable {W : CochainComplex (ModuleCat.{u} A) ℤ} (hW : W.KFlat)
  {N : CochainComplex (ModuleCat.{u} B) ℤ}
  (w : W ⟶ ((ModuleCat.restrictScalars.{u, u, u} f).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj N)
  [QuasiIso w]

/-- A quasi-isomorphism `w : W ⟶ N` of complexes of `A`-modules to the restriction of a complex
of `B`-modules, as an isomorphism of the derived category. -/
def restrictIsoOfQuasiIso :
    DerivedCategory.Q.obj W ≅ (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.obj
      (DerivedCategory.Q.obj N) :=
  asIso (DerivedCategory.Q.map w) ≪≫
    (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.symm.app N

include hW in
/-- For a K-flat complex `W` of `A`-modules, termwise extension of scalars computes the derived
one. -/
lemma isIso_comparison_app : IsIso ((totalDerivedExtensionScalars.{u, u, u} f).comparison.app W) :=
  (totalDerivedExtensionScalars.{u, u, u} f).comparison_isIso_of_kFlat W hW

/-- For a quasi-isomorphism `w : W ⟶ N` from a K-flat complex, the complex `B ⊗[A] W` computes
`B ⊗ᴸ_A N`. -/
def extensionIsoOfKFlat :
    DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj W) ≅
      (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
        ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.obj
          (DerivedCategory.Q.obj N)) :=
  haveI := isIso_comparison_app f hW
  (asIso ((totalDerivedExtensionScalars.{u, u, u} f).comparison.app W)).symm ≪≫
    (totalDerivedExtensionScalars.{u, u, u} f).functor.mapIso (restrictIsoOfQuasiIso f w)

/-- The diagram chase in the proof of `extensionIsoOfKFlat_hom_comp_counit`. -/
private lemma extensionIsoOfKFlat_hom_comp_counit_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z T X' : 𝒟}
    (η : X ⟶ Y) (c' : Y ⟶ Z) (a' : Z ⟶ T) (q : X ⟶ X') (s : X' ⟶ Z) (e : η ≫ c' = q ≫ s) :
    η ≫ c' ≫ a' = q ≫ s ≫ a' := by
  rw [reassoc_of% e]

/-- Under `B ⊗[A] W ≅ B ⊗ᴸ_A N`, the counit `B ⊗ᴸ_A N ⟶ N` is the morphism of complexes adjoint to
`w : W ⟶ N`. -/
lemma extensionIsoOfKFlat_hom_comp_counit :
    (extensionIsoOfKFlat f hW w).hom ≫
        (restrictAdjunction f).counit.app (DerivedCategory.Q.obj N) =
      DerivedCategory.Q.map ((((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
        f).mapHomologicalComplex (ComplexShape.up ℤ)).homEquiv W N).symm w) := by
  have := isIso_comparison_app f hW
  let G := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory
  let adj := restrictAdjunction f
  let adj₀ := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let c := (totalDerivedExtensionScalars.{u, u, u} f).comparison.app W
  let a := (adj₀.homEquiv W N).symm w
  let v := (restrictIsoOfQuasiIso f w).hom
  have ha : adj₀.unit.app W ≫ ((ModuleCat.restrictScalars.{u, u, u} f).mapHomologicalComplex
      (ComplexShape.up ℤ)).map a = w :=
    (adj₀.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have hu := restrictAdjunction_unit_app_Q f W
  have nat := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.inv.naturality a
  have h₁ : adj.homEquiv _ _ (c ≫ DerivedCategory.Q.map a) = v :=
    (adj.homEquiv_unit _ _ _).trans ((congrArg (_ ≫ ·) (G.map_comp _ _)).trans
      ((extensionIsoOfKFlat_hom_comp_counit_diagram _ _ _ _ _ hu).trans
        ((congrArg (_ ≫ ·) nat.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map ha)))))))
  have h₂ : (totalDerivedExtensionScalars.{u, u, u} f).functor.map v ≫ adj.counit.app _ =
      c ≫ DerivedCategory.Q.map a := by
    rw [← h₁]
    exact (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  exact (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq c).2 h₂)

end CochainComplex.DerivedExtensionScalars

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/FiniteMapDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.CommutativeAlgebra.Ext.DerivedHomFiniteness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.BoundedBelowCoherent
public import Preliminaries.MoreOnAlgebra.Dualizing.CoextendRestrictComparison.HomologyExt
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite

/-!
# Derived coextension of a dualizing complex along a finite homomorphism

Let `f : A → B` be a finite homomorphism of Noetherian rings and `ω` a dualizing complex over `A`.
Then `RHom_A(B, ω)` has finite injective dimension and finite cohomology. If its endomorphisms are
`B` and its other self-extensions vanish, it is a dualizing complex.

## Main results

* `Dualizing.isDerivedHomothetyQuasiIso_of_end`: the condition on the homothety of an object, from
  its endomorphisms and self-extensions.
* `Dualizing.finiteCohomology_derivedHom_obj`: the cohomology of `RHom_A(B, ω)` is finite.
* `Dualizing.isDualizingComplex_derivedHom_of_finite_of_end`: the last statement.

## References

* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A72](https://stacks.math.columbia.edu/tag/0A72)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

section Endomorphisms

variable {B : Type u} [CommRing B]

/-- An isomorphism of two objects of the derived category of `B` gives a linear isomorphism of their
endomorphisms. -/
noncomputable def endLinearEquivOfIso {X Y : DerivedCategory (ModuleCat.{max v u} B)}
    (e : X ≅ Y) : End X ≃ₗ[B] End Y :=
  End.linearEquiv ≪≫ₗ (LinearEquiv.ofLinearMap (M := X ⟶ X) (M₂ := Y ⟶ Y)
    ((Linear.leftComp B Y e.inv).comp (Linear.rightComp B X e.hom))
    ((Linear.leftComp B X e.hom).comp (Linear.rightComp B Y e.inv))
    (by
      ext g
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        Linear.leftComp, Linear.rightComp, LinearMap.coe_mk, AddHom.coe_mk]
      simp)
    (by
      ext f
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        Linear.leftComp, Linear.rightComp, LinearMap.coe_mk, AddHom.coe_mk]
      simp)) ≪≫ₗ End.linearEquiv.symm

end Endomorphisms

section Homothety

variable {B : Type u} [CommRing B]

/-- Let `J` be a bounded below complex of injectives. If there is no nonzero morphism from `J` to
`J⟦n⟧` in the derived category, then `Hⁿ` of the Hom complex of `J` vanishes. -/
theorem isZero_homology_homComplexR_of_subsingleton
    (J : CochainComplex (ModuleCat.{max v u} B) ℤ) (a n : ℤ) [J.IsStrictlyGE a]
    [∀ i, Injective (J.X i)]
    (h : Subsingleton (DerivedCategory.Q.obj J ⟶
      (shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) n).obj
        (DerivedCategory.Q.obj J))) :
    IsZero ((CochainComplex.HomComplexR B J J).homology n) := by
  have eSrc : DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleCat.{max v u} B) (.up ℤ)).obj J) ≅
        DerivedCategory.Q.obj J :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{max v u} B)).app J
  have eTgt : DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleCat.{max v u} B) (.up ℤ)).obj (J⟦n⟧)) ≅
        (shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) n).obj
          (DerivedCategory.Q.obj J) :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{max v u} B)).app (J⟦n⟧) ≪≫
      (DerivedCategory.Q.commShiftIso n).app J
  have hsub : Subsingleton
      (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat.{max v u} B) (.up ℤ)).obj J) ⟶
        DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat.{max v u} B) (.up ℤ)).obj (J⟦n⟧))) :=
    Equiv.subsingleton (Iso.homCongr eSrc eTgt)
  have hcc : Subsingleton (CochainComplex.HomComplex.CohomologyClass J J n) :=
    ⟨fun x y ↦ (homComplex_represents_derivedHom J a n).1 (Subsingleton.elim _ _)⟩
  have hadd : Subsingleton ((CochainComplex.HomComplex J J).homology n : Type _) :=
    (CochainComplex.HomComplex.homologyAddEquiv J J n).toEquiv.subsingleton
  let V := forget₂ (ModuleCat.{max v u} B) AddCommGrpCat
  let H := CochainComplex.HomComplexR B J J
  have hsurj : Function.Surjective
      (ConcreteCategory.hom ((H.sc n).mapHomologyIso V).hom) :=
    (ConcreteCategory.bijective_of_isIso ((H.sc n).mapHomologyIso V).hom).2
  have : Subsingleton ((V.obj (H.homology n) : AddCommGrpCat) : Type _) :=
    @Function.Surjective.subsingleton _ _ _ hadd hsurj
  exact ModuleCat.isZero_of_subsingleton _

/-- If the endomorphisms of `L` are `B`, as a `B`-module, and there is no nonzero morphism from `L`
to `L⟦n⟧` for `n ≠ 0`, then the homothety `B ⟶ RHom_B(L, L)` is a quasi-isomorphism. -/
theorem isDerivedHomothetyQuasiIso_of_end {L : DerivedCategory (ModuleCat.{max v u} B)}
    (e₀ : End L ≃ₗ[B] B)
    (hvanish : ∀ n : ℤ, n ≠ 0 → Subsingleton
      (L ⟶ (shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) n).obj L)) :
    IsDerivedHomothetyQuasiIso L := by
  rintro J ⟨e⟩ hinj ⟨a, b, hGE, hLE⟩
  have := hinj
  have := hGE
  have := hLE
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J a
  refine quasiIso_homothety_of_rankOne J
    ((homologyZeroEndLinearEquiv J).trans ((endLinearEquivOfIso e).trans e₀)) fun n hn ↦ ?_
  refine isZero_homology_homComplexR_of_subsingleton J a n ?_
  have := hvanish n hn
  exact Equiv.subsingleton
    (Iso.homCongr e ((shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) n).mapIso e))

end Homothety

section FiniteMap

variable {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]

omit [IsNoetherianRing B] in
/-- The cohomology of `RHom_A(B, ω)` is finite over `B`. -/
theorem finiteCohomology_derivedHom_obj (f : A →+* B) (hf : f.Finite)
    {K : DerivedCategory (ModuleCat.{max v u} A)} (hK : IsDualizingComplex K) (i : ℤ) :
    Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) i).obj
      ((derivedHom.{u, v, u} f).obj K)) :=
  (isBoundedBelowCoherent_obj_rightDerivedCoextendScalars f hf (derivedHom.{u, v, u} f)
    ((coextendScalarsToDerivedCategory.{u, v} f).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (.up ℤ)))
    (derivedCategoryBPlus_of_isDualizingComplex hK)).2 i

/-- If the homothety of `RHom_A(B, ω)` is a quasi-isomorphism, then `RHom_A(B, ω)` is a dualizing
complex. -/
theorem isDualizingComplex_derivedHom_of_finite_of_homothetyQuasiIso (f : A →+* B) (hf : f.Finite)
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (hhom : IsDerivedHomothetyQuasiIso ((derivedHom.{u, v, u} f).obj K)) :
    IsDualizingComplex ((derivedHom.{u, v, u} f).obj K) where
  finiteInjectiveDimension :=
    hasFiniteInjectiveDimension_derivedHom_obj f hK.finiteInjectiveDimension
  finiteCohomology := finiteCohomology_derivedHom_obj f hf hK
  homothetyQuasiIso := hhom

/-- If the endomorphisms of `RHom_A(B, ω)` are `B`, as a `B`-module, and there is no nonzero
morphism from it to its shift by `n ≠ 0`, then `RHom_A(B, ω)` is a dualizing complex. -/
theorem isDualizingComplex_derivedHom_of_finite_of_end (f : A →+* B) (hf : f.Finite)
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (e₀ : End ((derivedHom.{u, v, u} f).obj K) ≃ₗ[B] B)
    (hvanish : ∀ n : ℤ, n ≠ 0 → Subsingleton ((derivedHom.{u, v, u} f).obj K ⟶
      (shiftFunctor (DerivedCategory (ModuleCat.{max v u} B)) n).obj
        ((derivedHom.{u, v, u} f).obj K))) :
    IsDualizingComplex ((derivedHom.{u, v, u} f).obj K) :=
  isDualizingComplex_derivedHom_of_finite_of_homothetyQuasiIso f hf K hK
    (isDerivedHomothetyQuasiIso_of_end e₀ hvanish)

end FiniteMap

end Dualizing

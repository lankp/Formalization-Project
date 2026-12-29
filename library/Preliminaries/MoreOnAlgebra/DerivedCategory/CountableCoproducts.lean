/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/CountableCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.CompletePartialOrder

/-!
# Countable coproducts in the derived category of modules

Homology of cochain complexes of `R`-modules commutes with countable coproducts, so
quasi-isomorphisms are stable under countable coproducts. Using that a product of localization
functors with left calculi of fractions is again a localization, this file shows that the
localization functor `DerivedCategory.Q` preserves colimits of shape `Discrete ℕ`.

## Main results

* `functorPi_isLocalization_of_leftCoF`: a product of localization functors at morphism
  properties with left calculi of fractions is a localization at the product property.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.MappingTelescope

universe w u

variable {R : Type u} [Ring R]

/-- If each `Wq j` admits a left calculus of fractions, then so does the product morphism
property `MorphismProperty.pi Wq`. -/
theorem pi_hasLeftCalculusOfFractions {J : Type*} {C : J → Type*} [∀ j, Category (C j)]
    (Wq : ∀ j, MorphismProperty (C j)) [∀ j, (Wq j).HasLeftCalculusOfFractions] :
    (MorphismProperty.pi Wq).HasLeftCalculusOfFractions := by
  have hid : (MorphismProperty.pi Wq).ContainsIdentities :=
    ⟨fun X j => (Wq j).id_mem (X j)⟩
  have hcomp : (MorphismProperty.pi Wq).IsStableUnderComposition :=
    ⟨fun f g hf hg j => (Wq j).comp_mem (f j) (g j) (hf j) (hg j)⟩
  have hmult : (MorphismProperty.pi Wq).IsMultiplicative := ⟨⟩
  refine ⟨?_, ?_⟩
  · intro X Y φ
    choose ψ hψ using fun j =>
      MorphismProperty.HasLeftCalculusOfFractions.exists_leftFraction (W := Wq j)
        (MorphismProperty.RightFraction.mk (φ.s j) (φ.hs j) (φ.f j))
    exact ⟨MorphismProperty.LeftFraction.mk
      (fun j => (ψ j).f) (fun j => (ψ j).s) (fun j => (ψ j).hs), funext hψ⟩
  · intro X' X Y f₁ f₂ s hs heq
    choose Y' t ht hcancel using fun j =>
      MorphismProperty.HasLeftCalculusOfFractions.ext (W := Wq j)
        (f₁ j) (f₂ j) (s j) (hs j) (funext_iff.mp heq j)
    exact ⟨Y', t, ht, funext hcancel⟩

/-- The lift of a functor `F` inverting `W` through the localization construction agrees with
`F` on the images of morphisms under `W.Q`. -/
theorem lift_map_Q_map {C D : Type*} [Category C] [Category D] {W : MorphismProperty C}
    (F : C ⥤ D) (hF : W.IsInvertedBy F) {A B : C} (h : A ⟶ B) :
    (Localization.Construction.lift F hF).map (W.Q.map h) = F.map h := by
  simpa using Functor.congr_hom (Localization.Construction.fac F hF) h

/-- The lift of a functor `F` inverting `W` through the localization construction sends the
image of a left fraction under `W.Q` to its image under `F`. -/
theorem lift_map_leftFraction_map {C D : Type*} [Category C] [Category D]
    {W : MorphismProperty C} (F : C ⥤ D) (hF : W.IsInvertedBy F) {A B : C}
    (φ : W.LeftFraction A B) (hQ : W.IsInvertedBy W.Q) :
    (Localization.Construction.lift F hF).map (φ.map W.Q hQ) = φ.map F hF := by
  have i1 := hF φ.s φ.hs
  have := hQ φ.s φ.hs
  have i2 : IsIso ((Localization.Construction.lift F hF).map (W.Q.map φ.s)) := inferInstance
  rw [MorphismProperty.LeftFraction.map, MorphismProperty.LeftFraction.map, Functor.map_comp,
    Functor.map_inv, lift_map_Q_map]
  congr 1
  exact (@IsIso.inv_eq_inv _ _ _ _ _ _ i2 i1).mpr (lift_map_Q_map F hF φ.s)

/-- The `j`-th component of the image of a left fraction for `MorphismProperty.pi Wq` under
`Functor.pi Lh` is the image under `Lh j` of its `j`-th component. -/
theorem leftFraction_map_pi_apply {J : Type*} {C D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (Lh : ∀ j, C j ⥤ D j) (Wq : ∀ j, MorphismProperty (C j)) [∀ j, (Lh j).IsLocalization (Wq j)]
    (inverts : (MorphismProperty.pi Wq).IsInvertedBy (Functor.pi Lh)) {A B : ∀ j, C j}
    (φ : (MorphismProperty.pi Wq).LeftFraction A B) (j : J) :
    (φ.map (Functor.pi Lh) inverts) j
      = (MorphismProperty.LeftFraction.mk (φ.f j) (φ.s j) (φ.hs j)).map (Lh j)
          (Localization.inverts (Lh j) (Wq j)) := by
  have ij : IsIso ((Lh j).map (φ.s j)) := Localization.inverts (Lh j) (Wq j) _ (φ.hs j)
  simp only [MorphismProperty.LeftFraction.map]
  exact (@IsIso.eq_comp_inv _ _ _ _ _ _ ij _ _).mpr
    (congr_fun (MorphismProperty.LeftFraction.map_comp_map_s φ (Functor.pi Lh) inverts) j)

/-- Let each `Lh j` be a localization functor at `Wq j`, where `Wq j` admits a left calculus of
fractions. Then the functor `(MorphismProperty.pi Wq).Localization ⥤ ∀ j, D j` induced by
`Functor.pi Lh` is full. -/
theorem functorPi_lift_full {J : Type*} {C D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (Lh : ∀ j, C j ⥤ D j) (Wq : ∀ j, MorphismProperty (C j))
    [∀ j, (Lh j).IsLocalization (Wq j)] [∀ j, (Wq j).HasLeftCalculusOfFractions]
    (inverts : (MorphismProperty.pi Wq).IsInvertedBy (Functor.pi Lh)) :
    (Localization.Construction.lift (Functor.pi Lh) inverts).Full := by
  have := pi_hasLeftCalculusOfFractions Wq
  have hfac := Localization.Construction.fac (Functor.pi Lh) inverts
  refine ⟨fun {X Y} f => ?_⟩
  obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi Wq)).surjective X
  obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi Wq)).surjective Y
  set f' : (Functor.pi Lh).obj A ⟶ (Functor.pi Lh).obj B :=
    eqToHom (Functor.congr_obj hfac A).symm ≫ f ≫ eqToHom (Functor.congr_obj hfac B) with hf'
  choose ψ hψ using fun j => Localization.exists_leftFraction (Lh j) (Wq j) (f' j)
  let φ : (MorphismProperty.pi Wq).LeftFraction A B :=
    MorphismProperty.LeftFraction.mk (fun j => (ψ j).f) (fun j => (ψ j).s) (fun j => (ψ j).hs)
  have hmaps : φ.map (Functor.pi Lh) inverts = f' := by
    funext j
    rw [leftFraction_map_pi_apply Lh Wq inverts φ j, hψ j]
  refine ⟨φ.map _ (Localization.inverts (MorphismProperty.pi Wq).Q (MorphismProperty.pi Wq)), ?_⟩
  rw [lift_map_leftFraction_map, hmaps, hf']
  simp

/-- Let each `Lh j` be a localization functor at `Wq j`, where `Wq j` admits a left calculus of
fractions. Then the functor `(MorphismProperty.pi Wq).Localization ⥤ ∀ j, D j` induced by
`Functor.pi Lh` is faithful. -/
theorem functorPi_lift_faithful {J : Type*} {C D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (Lh : ∀ j, C j ⥤ D j) (Wq : ∀ j, MorphismProperty (C j))
    [∀ j, (Lh j).IsLocalization (Wq j)] [∀ j, (Wq j).HasLeftCalculusOfFractions]
    (inverts : (MorphismProperty.pi Wq).IsInvertedBy (Functor.pi Lh)) :
    (Localization.Construction.lift (Functor.pi Lh) inverts).Faithful := by
  have := pi_hasLeftCalculusOfFractions Wq
  refine ⟨fun {X Y} f g hfg => ?_⟩
  obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi Wq)).surjective X
  obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi Wq)).surjective Y
  obtain ⟨φf, rfl⟩ := Localization.exists_leftFraction (MorphismProperty.pi Wq).Q
      (MorphismProperty.pi Wq) f
  obtain ⟨φg, rfl⟩ := Localization.exists_leftFraction (MorphismProperty.pi Wq).Q
      (MorphismProperty.pi Wq) g
  rw [lift_map_leftFraction_map, lift_map_leftFraction_map] at hfg
  have hrel : ∀ j, MorphismProperty.LeftFractionRel
      (MorphismProperty.LeftFraction.mk (φf.f j) (φf.s j) (φf.hs j))
      (MorphismProperty.LeftFraction.mk (φg.f j) (φg.s j) (φg.hs j)) := fun j => by
    rw [← MorphismProperty.LeftFraction.map_eq_iff (Lh j) (Wq j),
      ← leftFraction_map_pi_apply Lh Wq inverts, ← leftFraction_map_pi_apply Lh Wq inverts, hfg]
  choose Z t₁ t₂ hs hf hw using hrel
  exact (MorphismProperty.LeftFraction.map_eq_iff _ (MorphismProperty.pi Wq) φf φg).mpr
    ⟨Z, t₁, t₂, funext hs, funext hf, hw⟩

/-- For an arbitrary index type `J`, if each `Lh j` is a localization functor at a morphism
property `Wq j` admitting a left calculus of fractions, then `Functor.pi Lh` is a localization
functor at `MorphismProperty.pi Wq`. -/
theorem functorPi_isLocalization_of_leftCoF {J : Type*} {C D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (Lh : ∀ j, C j ⥤ D j) (Wq : ∀ j, MorphismProperty (C j))
    [∀ j, (Lh j).IsLocalization (Wq j)] [∀ j, (Wq j).HasLeftCalculusOfFractions] :
    (Functor.pi Lh).IsLocalization (MorphismProperty.pi Wq) := by
  have inverts : (MorphismProperty.pi Wq).IsInvertedBy (Functor.pi Lh) :=
    MorphismProperty.IsInvertedBy.pi Wq Lh (fun j => Localization.inverts (Lh j) (Wq j))
  apply Functor.IsLocalization.mk inverts
  have hfac := Localization.Construction.fac (Functor.pi Lh) inverts
  have hessSurj : (Localization.Construction.lift (Functor.pi Lh) inverts).EssSurj := by
    refine ⟨fun Y => ?_⟩
    have hes : ∀ j, (Lh j).EssSurj := fun j => Localization.essSurj (Lh j) (Wq j)
    let X : ∀ j, C j := fun j => ((hes j).mem_essImage (Y j)).choose
    have hiso : ∀ j, (Lh j).obj (X j) ≅ Y j :=
      fun j => ((hes j).mem_essImage (Y j)).choose_spec.some
    exact ⟨(MorphismProperty.pi Wq).Q.obj X, ⟨eqToIso (Functor.congr_obj hfac X) ≪≫
      { hom := fun j => (hiso j).hom
        inv := fun j => (hiso j).inv
        hom_inv_id := funext fun j => (hiso j).hom_inv_id
        inv_hom_id := funext fun j => (hiso j).inv_hom_id }⟩⟩
  exact Functor.IsEquivalence.mk (functorPi_lift_faithful Lh Wq inverts)
    (functorPi_lift_full Lh Wq inverts) hessSurj

end DCAG.MappingTelescope

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/WeakGeneratorIsoCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Preliminaries.DerivedCategories.Generators

/-!
# Weak generators detect isomorphisms

Let `D` be a pretriangulated category with a weak generator.

## Main results

* `CategoryTheory.ObjectProperty.IsWeakTriangulatedGenerator.isIso_of_bijective_comp`: a morphism
  `K ⟶ X` is an isomorphism if `Hom(P, K) ⟶ Hom(P, X)` is bijective for all shifts `P` of objects of
  the generator.
* `CategoryTheory.Adjunction.isIso_unit_app_of_isWeakTriangulatedGenerator`: the unit of an
  adjunction is an isomorphism at a weak generator `E` if the left adjoint is bijective on
  `Hom(E, E[n])` for all `n`.

## References

* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

section BijectiveMap

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (F : D ⥤ C)

/-- If `F` is bijective on `Hom(X, Y)`, then on `Hom(X', Y')` for `X ≅ X'` and `Y ≅ Y'`. -/
theorem Functor.bijective_map_of_iso {X Y X' Y' : D} (eX : X ≅ X') (eY : Y ≅ Y')
    (h : Function.Bijective (fun f : X ⟶ Y ↦ F.map f)) :
    Function.Bijective (fun f : X' ⟶ Y' ↦ F.map f) := by
  have hfun : (fun f : X' ⟶ Y' ↦ F.map f) ∘ (Iso.homCongr eX eY) =
      (Iso.homCongr (F.mapIso eX) (F.mapIso eY)) ∘ (fun f : X ⟶ Y ↦ F.map f) := by
    funext f
    simp only [Function.comp_apply, Iso.homCongr_apply, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp]
  refine (Equiv.bijective_comp (Iso.homCongr eX eY) (fun f : X' ⟶ Y' ↦ F.map f)).1 ?_
  rw [hfun]
  exact (Equiv.comp_bijective (fun f : X ⟶ Y ↦ F.map f)
    (Iso.homCongr (F.mapIso eX) (F.mapIso eY))).2 h

variable [HasShift C ℤ] [HasShift D ℤ]

/-- If `F` commutes with shifts and is bijective on `Hom(X, Y)`, then on `Hom(X[n], Y[n])`. -/
theorem Functor.bijective_map_shift [F.CommShift ℤ] (n : ℤ) {X Y : D}
    (h : Function.Bijective (fun f : X ⟶ Y ↦ F.map f)) :
    Function.Bijective (fun f : (X⟦n⟧ : D) ⟶ Y⟦n⟧ ↦ F.map f) := by
  let eD := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).homEquiv (X := X) (Y := Y)
  let eC := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).homEquiv (X := F.obj X)
    (Y := F.obj Y)
  have hfun : (fun f : (X⟦n⟧ : D) ⟶ Y⟦n⟧ ↦ F.map f) ∘ eD =
      (eC.trans
          (Iso.homCongr ((F.commShiftIso n).app X).symm ((F.commShiftIso n).app Y).symm)) ∘
        (fun f : X ⟶ Y ↦ F.map f) := by
    funext f
    change F.map ((shiftFunctor D n).map f) = (F.commShiftIso n).hom.app X ≫
      (shiftFunctor C n).map (F.map f) ≫ (F.commShiftIso n).inv.app Y
    rw [← Category.assoc, ← F.commShiftIso_hom_naturality f n, Category.assoc,
      Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  refine (Equiv.bijective_comp eD
    (fun f : (X⟦n⟧ : D) ⟶ Y⟦n⟧ ↦ F.map f)).1 ?_
  rw [hfun]
  exact (Equiv.comp_bijective (fun f : X ⟶ Y ↦ F.map f) _).2 h

end BijectiveMap

section Detection

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `G` be a weak generator of `D` and let `b : K ⟶ X` be a morphism such that
`Hom(P, K) ⟶ Hom(P, X)` is bijective for every object `P` isomorphic to a shift of an object of `G`.
Then `b` is an isomorphism. -/
theorem ObjectProperty.IsWeakTriangulatedGenerator.isIso_of_bijective_comp
    {G : ObjectProperty D} (hG : G.IsWeakTriangulatedGenerator) {K X : D} (b : K ⟶ X)
    (h : ∀ ⦃P : D⦄, (G.shiftClosure ℤ) P →
      Function.Bijective (fun f : P ⟶ K ↦ f ≫ b)) :
    IsIso b := by
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle b
  have h₁₂ : b ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₃₁ : k ≫ b⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hinj : ∀ ⦃P : D⦄, (G.shiftClosure ℤ) P →
      ∀ ζ : P ⟶ K⟦(1 : ℤ)⟧, ζ ≫ b⟦(1 : ℤ)⟧' = 0 → ζ = 0 := by
    intro P hP ζ hζ
    have e : (P⟦(-1 : ℤ)⟧ : D)⟦(1 : ℤ)⟧ ≅ P :=
      (shiftFunctorCompIsoId D (-1 : ℤ) (1 : ℤ) (by simp)).app P
    obtain ⟨u, hu⟩ : ∃ u : (P⟦(-1 : ℤ)⟧ : D) ⟶ K, u⟦(1 : ℤ)⟧' = e.hom ≫ ζ :=
      ⟨(shiftFunctor D (1 : ℤ)).preimage _, (shiftFunctor D (1 : ℤ)).map_preimage _⟩
    have hub : u ≫ b = 0 := by
      refine (shiftFunctor D (1 : ℤ)).map_injective ?_
      rw [Functor.map_comp, hu, Category.assoc, hζ, Limits.comp_zero,
        (shiftFunctor D (1 : ℤ)).map_zero]
    have hu0 : u = 0 :=
      (h ((G.shiftClosure ℤ).le_shift (-1 : ℤ) _ hP)).1
        (by simpa using hub)
    rw [← cancel_epi e.hom, Limits.comp_zero, ← hu, hu0,
      (shiftFunctor D (1 : ℤ)).map_zero]
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hG Z fun {P} ξ hP ↦ ?_)
  have hξk : ξ ≫ k = 0 := by
    refine hinj hP _ ?_
    rw [Category.assoc, h₃₁, Limits.comp_zero]
  obtain ⟨η, hη⟩ := Triangle.coyoneda_exact₃ _ hT ξ hξk
  obtain ⟨μ, hμ⟩ := (h hP).2 η
  have hηg : η ≫ g = 0 := by rw [← hμ]; exact (Category.assoc μ b g).trans (by rw [h₁₂, comp_zero])
  exact hη.trans hηg

end Detection

namespace Adjunction

section Bijective

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {F : D ⥤ C} {G : C ⥤ D}

/-- For an adjunction `F ⊣ G`, the map `Hom(P, X) ⟶ Hom(P, G (F X))` given by the unit is bijective
if and only if `F` is bijective on `Hom(P, X)`. -/
theorem bijective_comp_unit_app_iff (adj : F ⊣ G) (P X : D) :
    Function.Bijective (fun f : P ⟶ X ↦ f ≫ adj.unit.app X) ↔
      Function.Bijective (fun f : P ⟶ X ↦ F.map f) := by
  have hfun : (fun f : P ⟶ X ↦ f ≫ adj.unit.app X) =
      (adj.homEquiv P (F.obj X)) ∘ (fun f : P ⟶ X ↦ F.map f) := by
    funext f
    change f ≫ adj.unit.app X = adj.unit.app P ≫ G.map (F.map f)
    exact adj.unit.naturality f
  rw [hfun, Equiv.comp_bijective]

end Bijective

section Triangulated

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasShift C ℤ] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : D ⥤ C} {G : C ⥤ D}

/-- Let `F ⊣ G` be an adjunction such that `F` commutes with shifts, and let `E` be a weak
generator. If `F` is bijective on `Hom(E, E[n])` for all `n`, then the unit is an isomorphism at
`E`. -/
theorem isIso_unit_app_of_isWeakTriangulatedGenerator (adj : F ⊣ G) [F.CommShift ℤ] {E : D}
    (hE : (ObjectProperty.singleton E).IsWeakTriangulatedGenerator)
    (h : ∀ n : ℤ, Function.Bijective (fun f : E ⟶ E⟦n⟧ ↦ F.map f)) :
    IsIso (adj.unit.app E) := by
  refine hE.isIso_of_bijective_comp _ fun {P} hP ↦ ?_
  obtain ⟨Y, n, e, hY⟩ := hP
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
  refine (adj.bijective_comp_unit_app_iff P E).2 ?_
  refine F.bijective_map_of_iso e.symm (Iso.refl E) ?_
  exact F.bijective_map_of_iso (Iso.refl _)
    ((shiftFunctorCompIsoId D (-n) n (by simp)).app E) (F.bijective_map_shift n (h (-n)))

end Triangulated

end Adjunction

end CategoryTheory

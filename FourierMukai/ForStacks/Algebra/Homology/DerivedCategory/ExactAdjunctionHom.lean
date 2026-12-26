/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Functor.MapBijective
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryIsIsoOnComplexes

/-!
# Morphisms of derived categories under an exact left adjoint

Let $L \dashv R$ be an adjunction of exact functors between abelian categories and $N$ an object at
which the unit $N \to R(L(N))$ is an isomorphism.  Then $L$ is bijective on the morphisms $K \to
N[n]$ of the derived category.

## Main results

* `CategoryTheory.Adjunction.isIso_mapDerivedCategory_unit_app_Q`: the unit of the derived
  adjunction at a complex on whose terms the unit is an isomorphism.
* `CategoryTheory.Adjunction.map_bijective_mapDerivedCategory_shift_single`: the bijection.

## Tags

derived category, exact functor, adjunction
-/

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.Adjunction

variable {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* B] [Abelian B]
  [HasDerivedCategory B] {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (adj : L ⊣ R)

/-- The unit of the derived adjunction of an adjunction $L \dashv R$ of exact functors is an
isomorphism at a complex on whose terms the unit of $L \dashv R$ is an isomorphism. -/
theorem isIso_mapDerivedCategory_unit_app_Q (K : CochainComplex A ℤ)
    (h : ∀ n, IsIso (adj.unit.app (K.X n))) :
    IsIso (adj.mapDerivedCategory.unit.app (DerivedCategory.Q.obj K)) := by
  rw [mapDerivedCategoryAdjunction_unit_app_Q]
  have : ∀ n, IsIso (((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K).f n) := h
  have := HomologicalComplex.Hom.isIso_of_components
    ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K)
  infer_instance

/-- Let $L \dashv R$ be an adjunction of exact functors between abelian categories and $N$ an object
at which the unit $N \to R(L(N))$ is an isomorphism.  For every object $K$ of the derived category
and every integer $n$, the map $\operatorname{Hom}(K, N[n]) \to \operatorname{Hom}(L(K), L(N[n]))$
is bijective. -/
theorem map_bijective_mapDerivedCategory_shift_single (N : A) [IsIso (adj.unit.app N)]
    (K : DerivedCategory A) (n : ℤ) : Function.Bijective (L.mapDerivedCategory.map :
      (K ⟶ ((DerivedCategory.singleFunctor A 0).obj N)⟦n⟧) → _) := by
  let e : ((DerivedCategory.singleFunctor A 0).obj N)⟦n⟧ ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single A (ComplexShape.up ℤ) (-n)).obj N) :=
    ((DerivedCategory.singleFunctors A).shiftIso n (-n) 0 (by lia)).app N ≪≫
      (DerivedCategory.singleFunctorIsoCompQ A (-n)).app N
  rw [Functor.map_bijective_congr (Iso.refl _) (Iso.refl K) e]
  have := adj.isIso_mapDerivedCategory_unit_app_Q
    ((HomologicalComplex.single A (ComplexShape.up ℤ) (-n)).obj N) fun m ↦ by
      by_cases hm : m = -n
      · subst hm
        exact (NatTrans.isIso_app_iff_of_iso adj.unit
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n) N)).2 ‹_›
      · have h0 := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-n) N m hm
        have h1 := (L ⋙ R).map_isZero h0
        exact ⟨h1.to_ _, h0.eq_of_src _ _, h1.eq_of_src _ _⟩
  exact adj.mapDerivedCategory.map_bijective_of_isIso_unit _ _

end CategoryTheory.Adjunction

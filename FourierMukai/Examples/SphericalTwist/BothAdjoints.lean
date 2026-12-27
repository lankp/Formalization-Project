/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Examples.SphericalTwist.Family
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.DeducingFullyFaithfulness.SpanningSet
public import StacksFrontier.CategoryTheory.Triangulated.AdjointsForExactFunctors

/-!
# The twist along a spherical family, from a left and a right adjoint

Let `X n`, `n : ℤ`, be a spherical family (`SphericalTwist.IsSphericalFamily`) of a pretriangulated
category, and let `T` be an exact functor with a left and a right adjoint and with distinguished
triangles `⊕ₙ Hom(X n, F) ⊗ X n ⟶ F ⟶ T F ⟶`, natural in `F`.  Then `T` is an equivalence.  This
is the last step of the proof of [GL26, Theorem 1.7] (`thm:elliptic_fibration_autoequivalence`),
after Huybrechts, *Fourier–Mukai transforms in algebraic geometry*, Proposition 8.6.

## Main results

* `EvaluationData.nonempty_fullyFaithful_of_isSphericalFamily`: `T` is fully faithful.
* `EvaluationData.isZero_of_isZero_rightAdjoint_obj`: the right adjoint of `T` kills no nonzero
  object.
* `EvaluationData.isEquivalence_of_isSphericalFamily_of_isRightAdjoint`: `T` is an equivalence.

## Implementation notes

### Proof

Let `Ω` consist of the `X n` and of the objects `F` with `Hom(X n, F) = 0` for all `n`
(`spanningClass`).  It is a spanning class, and `T` is bijective on the groups `Hom(A, B[i])` for
`A, B ∈ Ω`; as `T` has both adjoints, it is fully faithful (Stacks 0G24, AxiomMath's
`AlgebraicGeometry.fullyFaithful_of_bijective_on_spanning_set`).  A fully faithful exact functor
whose right adjoint has zero kernel is an equivalence (Stacks 09J1, AxiomMath's
`isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero`).

## References

* [GL26, Theorem 1.7]
* [Stacks Project, Tags 0G24, 09J1]

## Tags

spherical twist, spanning class, autoequivalence, triangulated category
-/

@[expose] public section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace FourierMukai.Examples.SphericalTwist

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The class of the objects `X n` and of the objects `F` with `Hom(X n, F) = 0` for all `n`. -/
def spanningClass (X : ℤ → C) : Set C :=
  Set.range X ∪ {F | ∀ (n : ℤ) (a : X n ⟶ F), a = 0}

/-- Every member `X n` of the family lies in `spanningClass X`. -/
theorem mem_spanningClass (X : ℤ → C) (n : ℤ) : X n ∈ spanningClass X :=
  Or.inl ⟨n, rfl⟩

/-- An object `F` such that every morphism `X n ⟶ F`, for every `n`, is zero lies in
`spanningClass X`. -/
theorem mem_spanningClass_of_orth {X : ℤ → C} {F : C} (hF : ∀ (n : ℤ) (a : X n ⟶ F), a = 0) :
    F ∈ spanningClass X :=
  Or.inr hF

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

namespace EvaluationData

variable {X : ℤ → C} {d : ℤ} {θ : ∀ j : ℤ, X j ⟶ X (j + d)} (D : EvaluationData X)
  (T : C ⥤ C) (ι : 𝟭 C ⟶ T) (δ : T ⟶ D.G ⋙ shiftFunctor C (1 : ℤ))
  (hT : ∀ F : C, Triangle.mk (D.ev.app F) (ι.app F) (δ.app F) ∈ distTriang C)

include hT in
/-- `Hom(E, A) ⟶ Hom(T E, T A)` is bijective for `E` in the spanning class. -/
theorem bijective_map_of_mem_spanningClass (hX : IsSphericalFamily X d θ) {E : C}
    (hE : E ∈ spanningClass X) (A : C) : Function.Bijective fun a : E ⟶ A ↦ T.map a := by
  obtain ⟨i, rfl⟩ | hE := hE
  · obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + d := ⟨i - d, by lia⟩
    exact D.bijective_map_family T ι δ hT hX j A
  · exact D.bijective_map_of_orth T ι δ hT hX hE A

include hT in
/-- **The twist along a spherical family is fully faithful** ([GL26, Theorem 1.7], last step): `T`
is bijective on the groups `Hom(A, B[i])` for `A`, `B` in the spanning class, and has a left and a
right adjoint (Stacks 0G24).  The hypothesis `hto` says that an object without nonzero morphisms to
the `X n` has none from them. -/
theorem nonempty_fullyFaithful_of_isSphericalFamily (hX : IsSphericalFamily X d θ)
    (hto : ∀ F : C, (∀ (n : ℤ) (b : F ⟶ X n), b = 0) → ∀ (n : ℤ) (a : X n ⟶ F), a = 0)
    [T.CommShift ℤ] [T.IsTriangulated] [T.IsLeftAdjoint] [T.IsRightAdjoint] :
    Nonempty T.FullyFaithful := by
  have h0 (A B : C) (h : Subsingleton (A ⟶ B⟦(0 : ℤ)⟧)) (a : A ⟶ B) : a = 0 := by
    rw [← cancel_mono ((shiftFunctorZero C ℤ).inv.app B)]
    exact h.elim _ _
  refine AlgebraicGeometry.fullyFaithful_of_bijective_on_spanning_set T (spanningClass X)
    (fun K hK ↦ ?_) (fun K hK ↦ ?_) fun E hE E' _ i ↦ ?_
  · have hK' : K ∈ spanningClass X := mem_spanningClass_of_orth fun n a ↦
      h0 _ _ (hK _ (mem_spanningClass X n) 0) a
    exact (IsZero.iff_id_eq_zero K).2 (h0 _ _ (hK K hK' 0) _)
  · have hK' : K ∈ spanningClass X := mem_spanningClass_of_orth <| hto K fun n b ↦
      h0 _ _ (hK _ (mem_spanningClass X n) 0) b
    exact (IsZero.iff_id_eq_zero K).2 (h0 _ _ (hK K hK' 0) _)
  · exact ((T.commShiftIso i).app E').homToEquiv.bijective.comp
      (D.bijective_map_of_mem_spanningClass T ι δ hT hX hE _)

include hT in
/-- **The right adjoint `H` of the twist kills no nonzero object** ([GL26, Theorem 1.7], last
step): if `H G ≅ 0`, then `Hom(T A, G) = 0` for all `A`; for `A = X n` this gives
`Hom(X n, G) = 0`, so `G ≅ T G`, and for `A = G` it gives `Hom(G, G) = 0`. -/
theorem isZero_of_isZero_rightAdjoint_obj (hX : IsSphericalFamily X d θ) {H : C ⥤ C}
    (adj : T ⊣ H) {G : C} (hG : IsZero (H.obj G)) : IsZero G := by
  have h (A : C) (a : T.obj A ⟶ G) : a = 0 :=
    (adj.homEquiv A G).injective (hG.eq_of_tgt _ _)
  have horth (n : ℤ) (a : X n ⟶ G) : a = 0 := by
    obtain ⟨-, w, -, -⟩ := D.exists_iso_twist T ι δ hT hX (n - 1)
    obtain ⟨e⟩ := hX.shift (n - 1) n (by lia)
    rw [← cancel_epi (w.inv ≫ e.hom), h _ ((w.inv ≫ e.hom) ≫ a), comp_zero]
  have := D.isIso_app_of_orth T ι δ hT horth
  have hid : ι.app G ≫ inv (ι.app G) = 0 := by rw [h G (inv (ι.app G)), comp_zero]
  exact (IsZero.iff_id_eq_zero G).2 ((IsIso.hom_inv_id (ι.app G)).symm.trans hid)

include hT in
/-- **The twist along a spherical family is an equivalence**, if it is exact and has a left and a
right adjoint ([GL26, Theorem 1.7], last step): it is fully faithful, and its right adjoint kills
no nonzero object (Stacks 09J1). -/
theorem isEquivalence_of_isSphericalFamily_of_isRightAdjoint (hX : IsSphericalFamily X d θ)
    (hto : ∀ F : C, (∀ (n : ℤ) (b : F ⟶ X n), b = 0) → ∀ (n : ℤ) (a : X n ⟶ F), a = 0)
    [T.CommShift ℤ] [T.IsTriangulated] [T.IsLeftAdjoint] [T.IsRightAdjoint] :
    T.IsEquivalence := by
  obtain ⟨hff⟩ := D.nonempty_fullyFaithful_of_isSphericalFamily T ι δ hT hX hto
  have := hff.full
  have := hff.faithful
  let adj := Adjunction.ofIsLeftAdjoint T
  let : T.rightAdjoint.CommShift ℤ := adj.rightAdjointCommShift ℤ
  let : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero T T.rightAdjoint adj
    fun _ h ↦ D.isZero_of_isZero_rightAdjoint_obj T ι δ hT hX adj h

end EvaluationData

end FourierMukai.Examples.SphericalTwist

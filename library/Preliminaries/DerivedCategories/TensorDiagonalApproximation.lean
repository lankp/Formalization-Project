/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/TensorDiagonalApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Preliminaries.Categories.Monoidal.ComparisonMapDualTest
import Preliminaries.DerivedCategories.CompactObjects.CellStructure

/-!
# The tensor–hom morphism for objects approximated by dualizable objects

Let `C` be a pretriangulated monoidal category, `Q` an object and `W` a right adjoint of `- ⊗ Q`.
The morphism `J ⊗ W(K) ⟶ W(J ⊗ K)` is `CategoryTheory.Adjunction.tensorRightDiagonal`. It is an
isomorphism if `Q` is dualizable.

## Main definitions

* `CategoryTheory.Adjunction.tensorRightMate`: the morphism `W(K) ⟶ W'(K)` given by a morphism
  `Q' ⟶ Q`.

## Main results

* `CategoryTheory.Adjunction.tensorRightDiagonal_comp_tensorRightMate`: the morphism
  `J ⊗ W(K) ⟶ W(J ⊗ K)` is natural in `Q`.
* `CategoryTheory.Adjunction.tensorRightDiagonal_tensorRightAdjunction`: for a dualizable object it
  is the associator.
* `CategoryTheory.Adjunction.bijective_comp_tensorRightDiagonal_of_approximation`: let `Q` be
  approximated by dualizable objects, up to cones in arbitrarily low degrees. If `K` is bounded
  below and `J ⊗ -` lowers degrees by a bounded amount, then the morphism is bijective on the
  morphisms from the unit.

## References

* [Stacks Project, Tag 0ATK](https://stacks.math.columbia.edu/tag/0ATK)
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory Pretriangulated

/-! ### Two exactness consequences in a pretriangulated category -/

namespace Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `A ⟶ B ⟶ Z ⟶ A⟦1⟧` be a distinguished triangle. If all morphisms from `U` to `Z` and to
`Z⟦-1⟧` are zero, then `Hom(U, A) ⟶ Hom(U, B)` is bijective. -/
theorem bijective_comp_mor₁_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C) {U : C}
    (h₁ : ∀ z : U ⟶ T.obj₃, z = 0) (h₂ : ∀ z : U ⟶ T.obj₃⟦(-1 : ℤ)⟧, z = 0) :
    Function.Bijective (fun x : U ⟶ T.obj₁ ↦ x ≫ T.mor₁) := by
  refine ⟨fun x x' hxx' ↦ ?_, fun y ↦ ?_⟩
  · have h0 : (x - x') ≫ T.mor₁ = 0 := by
      simp only [Preadditive.sub_comp]
      exact sub_eq_zero.mpr hxx'
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T.invRotate (inv_rot_of_distTriang _ hT)
      (x - x' : U ⟶ T.invRotate.obj₂) h0
    have hz : x - x' = 0 := hg.trans (by rw [h₂ g]; exact Limits.zero_comp)
    exact sub_eq_zero.mp hz
  · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT y (h₁ _)
    exact ⟨x, hx.symm⟩

/-- Let `A ⟶ B ⟶ Z ⟶ A⟦1⟧` be a distinguished triangle. If `Hom(U, A) ⟶ Hom(U, B)` is surjective and
`Hom(U, A⟦1⟧) ⟶ Hom(U, B⟦1⟧)` is injective, then all morphisms from `U` to `Z` are zero. -/
theorem eq_zero_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C) {U : C}
    (hsurj : ∀ y : U ⟶ T.obj₂, ∃ x : U ⟶ T.obj₁, x ≫ T.mor₁ = y)
    (hinj : ∀ t : U ⟶ T.obj₁⟦(1 : ℤ)⟧, t ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 → t = 0) (z : U ⟶ T.obj₃) :
    z = 0 := by
  have h₁ : z ≫ T.mor₃ = 0 :=
    hinj _ (by rw [assoc, comp_distTriang_mor_zero₃₁ _ hT, comp_zero])
  obtain ⟨y, rfl⟩ := Triangle.coyoneda_exact₃ _ hT z h₁
  obtain ⟨x, rfl⟩ := hsurj y
  rw [assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

end Pretriangulated

namespace Adjunction

variable {C : Type*} [Category C] [MonoidalCategory C]

/-! ### The mate of a morphism `Q' ⟶ Q` -/

section Mate

variable {Q Q' : C} {W W' : C ⥤ C} (adjQ : tensorRight Q ⊣ W) (adjQ' : tensorRight Q' ⊣ W')
  (u : Q' ⟶ Q)

/-- The morphism `W(K) ⟶ W'(K)` given by `u : Q' ⟶ Q`, adjoint to `W(K) ⊗ Q' ⟶ W(K) ⊗ Q ⟶ K`. -/
def tensorRightMate (K : C) : W.obj K ⟶ W'.obj K :=
  adjQ'.homEquiv _ _ (W.obj K ◁ u ≫ adjQ.counit.app K)

/-- The morphism `tensorRightMate` is adjoint to `W(K) ⊗ Q' ⟶ W(K) ⊗ Q ⟶ K`. -/
@[reassoc]
lemma tensorRightMate_whiskerRight_comp_counit (K : C) :
    tensorRightMate adjQ adjQ' u K ▷ Q' ≫ adjQ'.counit.app K =
      W.obj K ◁ u ≫ adjQ.counit.app K := by
  have h := (adjQ'.homEquiv _ _).symm_apply_apply (W.obj K ◁ u ≫ adjQ.counit.app K)
  rw [Adjunction.homEquiv_counit] at h
  exact h

/-- Let `x : T ⟶ W(K)` be adjoint to `T ⊗ Q ⟶ K`. Then the composite of `x` with `tensorRightMate`
is adjoint to `T ⊗ Q' ⟶ T ⊗ Q ⟶ K`. -/
lemma homEquiv_symm_comp_tensorRightMate {T K : C} (x : T ⟶ W.obj K) :
    (adjQ'.homEquiv _ _).symm (x ≫ tensorRightMate adjQ adjQ' u K) =
      T ◁ u ≫ (adjQ.homEquiv _ _).symm x := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  rw [comp_whiskerRight, assoc, tensorRightMate_whiskerRight_comp_counit,
    whisker_exchange_assoc]

/-- The morphism `J ⊗ W(K) ⟶ W(J ⊗ K)` is natural in `Q`. -/
lemma tensorRightDiagonal_comp_tensorRightMate (J K : C) :
    adjQ.tensorRightDiagonal J K ≫ tensorRightMate adjQ adjQ' u (J ⊗ K) =
      J ◁ tensorRightMate adjQ adjQ' u K ≫ adjQ'.tensorRightDiagonal J K := by
  apply (adjQ'.homEquiv _ _).symm.injective
  rw [homEquiv_symm_comp_tensorRightMate, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit]
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
  rw [tensorRightDiagonal_whiskerRight_comp_counit, comp_whiskerRight, assoc,
    tensorRightDiagonal_whiskerRight_comp_counit, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, tensorRightMate_whiskerRight_comp_counit,
    MonoidalCategory.whiskerLeft_comp, associator_naturality_right_assoc]

end Mate

/-- For an exact pairing the morphism `J ⊗ W(K) ⟶ W(J ⊗ K)` is the associator. -/
lemma tensorRightDiagonal_tensorRightAdjunction (Q Q'' : C) [ExactPairing Q Q''] (J K : C) :
    (tensorRightAdjunction Q Q'').tensorRightDiagonal J K = (α_ J K Q'').inv := by
  refine ((tensorRightAdjunction Q Q'').eq_tensorRightDiagonal _ ?_).symm
  dsimp only [Functor.flip_obj_map, curriedTensor_map_app, Functor.flip_obj_obj,
    curriedTensor_obj_obj]
  rw [tensorRightAdjunction_counit_app, tensorRightAdjunction_counit_app]
  monoidal

/-! ### Approximation by dualizable objects -/

section Approximation

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ X : C, (tensorRight X).PreservesZeroMorphisms]

omit [∀ X : C, (tensorRight X).PreservesZeroMorphisms] in
/-- Let `T ⊗ Q' ⟶ T ⊗ Q ⟶ T ⊗ C'' ⟶ (T ⊗ Q')⟦1⟧` be a distinguished triangle. If all morphisms
from `(T ⊗ C'')⟦-1⟧` to `L` are zero, then `Hom(T, W(L)) ⟶ Hom(T, W'(L))` is surjective. -/
private lemma exists_comp_tensorRightMate_eq {Q Q' C'' : C} {W W' : C ⥤ C}
    (adjQ : tensorRight Q ⊣ W) (adjQ' : tensorRight Q' ⊣ W') (u : Q' ⟶ Q) {v : Q ⟶ C''} {T L : C}
    (hT : ∃ w : T ⊗ C'' ⟶ (T ⊗ Q')⟦(1 : ℤ)⟧, Triangle.mk (T ◁ u) (T ◁ v) w ∈ distTriang C)
    (h : ∀ f : (T ⊗ C'')⟦(-1 : ℤ)⟧ ⟶ L, f = 0) (y : T ⟶ W'.obj L) :
    ∃ x : T ⟶ W.obj L, x ≫ tensorRightMate adjQ adjQ' u L = y := by
  obtain ⟨w, hw⟩ := hT
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hw)
    ((adjQ'.homEquiv _ _).symm y : T ⊗ Q' ⟶ L) (h _)
  refine ⟨adjQ.homEquiv _ _ (g : T ⊗ Q ⟶ L), (adjQ'.homEquiv _ _).symm.injective ?_⟩
  rw [homEquiv_symm_comp_tensorRightMate]
  exact (T ◁ u ≫= (adjQ.homEquiv T L).symm_apply_apply _).trans hg.symm

/-- Let `T ⊗ Q' ⟶ T ⊗ Q ⟶ T ⊗ C'' ⟶ (T ⊗ Q')⟦1⟧` be a distinguished triangle. If all morphisms
from `T ⊗ C''` to `L` are zero, then `Hom(T, W(L)) ⟶ Hom(T, W'(L))` is injective. -/
private lemma eq_zero_of_comp_tensorRightMate_eq_zero {Q Q' C'' : C} {W W' : C ⥤ C}
    (adjQ : tensorRight Q ⊣ W) (adjQ' : tensorRight Q' ⊣ W') (u : Q' ⟶ Q) {v : Q ⟶ C''} {T L : C}
    (hT : ∃ w : T ⊗ C'' ⟶ (T ⊗ Q')⟦(1 : ℤ)⟧, Triangle.mk (T ◁ u) (T ◁ v) w ∈ distTriang C)
    (h : ∀ f : T ⊗ C'' ⟶ L, f = 0) (s : T ⟶ W.obj L)
    (hs : s ≫ tensorRightMate adjQ adjQ' u L = 0) : s = 0 := by
  obtain ⟨w, hw⟩ := hT
  have hs' : T ◁ u ≫ (adjQ.homEquiv _ _).symm s = 0 := by
    rw [← homEquiv_symm_comp_tensorRightMate adjQ adjQ', hs, Adjunction.homEquiv_counit,
      Functor.map_zero, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hw _ hs'
  apply (adjQ.homEquiv _ _).symm.injective
  rw [hg, h g, comp_zero, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ X : C, (tensorRight X).PreservesZeroMorphisms] in
/-- If `Q'` has the dual `Q''`, then `J ⊗ (K ⊗ Q'') ⟶ (J ⊗ K) ⊗ Q''` induces a bijection on the
morphisms from every object. -/
private lemma bijective_comp_tensorRightDiagonal {Q' Q'' : C} [ExactPairing Q' Q''] (J K : C)
    {T : C} : Function.Bijective (fun φ : T ⟶ J ⊗ (tensorRight Q'').obj K ↦
      φ ≫ (tensorRightAdjunction Q' Q'').tensorRightDiagonal J K) := by
  have : IsIso ((tensorRightAdjunction Q' Q'').tensorRightDiagonal J K) := by
    rw [tensorRightDiagonal_tensorRightAdjunction]
    infer_instance
  exact ((asIso ((tensorRightAdjunction Q' Q'').tensorRightDiagonal J K)).homToEquiv).bijective

/-- Let `W` be right adjoint to `- ⊗ Q`. Let `LE p` and `GE q` be properties of the objects of `C`,
to be read as being concentrated in the degrees `≤ p` and `≥ q`: the shift by `-1` raises the
degrees by one, `LE p ⊗ LE q ⊆ LE (p + q)`, the unit lies in `LE 0`, one has `Hom(LE p, GE q) = 0`
for `p < q`, and the objects right orthogonal to `LE (q - 1)` lie in `GE q`. Let the tensor product
with an object on the left be exact. Suppose that for every `N` there is a distinguished triangle
`Q' ⟶ Q ⟶ C'' ⟶ Q'⟦1⟧` with `Q'` dualizable and `C''` in `LE (-N)`. If `K` lies in `GE b` and
`J ⊗ GE m ⊆ GE (m + a)` for all `m`, then the morphism `J ⊗ W(K) ⟶ W(J ⊗ K)` induces a bijection on
the morphisms from the unit. -/
theorem bijective_comp_tensorRightDiagonal_of_approximation {Q : C} {W : C ⥤ C}
    (adjQ : tensorRight Q ⊣ W) (LE GE : ℤ → C → Prop)
    (hLEshift : ∀ (p : ℤ) (X : C), LE p X → LE (p + 1) (X⟦(-1 : ℤ)⟧))
    (hLEtensor : ∀ (p q : ℤ) (X Y : C), LE p X → LE q Y → LE (p + q) (X ⊗ Y))
    (hLEunit : LE 0 (𝟙_ C))
    (hGEshift : ∀ (m : ℤ) (X : C), GE m X → GE (m + 1) (X⟦(-1 : ℤ)⟧))
    (horth : ∀ (p q : ℤ) (X Y : C), p < q → LE p X → GE q Y → ∀ f : X ⟶ Y, f = 0)
    (hdetect : ∀ (m : ℤ) (Z : C), (∀ T : C, LE (m - 1) T → ∀ f : T ⟶ Z, f = 0) → GE m Z)
    (htensor : ∀ (T : C) (Tr : Triangle C), Tr ∈ distTriang C →
      ∃ w : T ⊗ Tr.obj₃ ⟶ (T ⊗ Tr.obj₁)⟦(1 : ℤ)⟧,
        Triangle.mk (T ◁ Tr.mor₁) (T ◁ Tr.mor₂) w ∈ distTriang C)
    (happrox : ∀ N : ℤ, ∃ (Q' Q'' C'' : C) (_ : ExactPairing Q' Q'') (u : Q' ⟶ Q) (v : Q ⟶ C'')
      (w : C'' ⟶ Q'⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang C ∧ LE (-N) C'')
    (J K : C) (a b : ℤ) (hJ : ∀ (m : ℤ) (X : C), GE m X → GE (m + a) (J ⊗ X)) (hK : GE b K) :
    Function.Bijective (fun φ : 𝟙_ C ⟶ J ⊗ W.obj K ↦ φ ≫ adjQ.tensorRightDiagonal J K) := by
  obtain ⟨Q', Q'', C'', hP, u, v, w, hT, hC⟩ := happrox (2 - a - b)
  let adj' := tensorRightAdjunction Q' Q''
  let r := tensorRightMate adjQ adj' u
  have hcone : ∀ (c : ℤ) (L : C), GE c L → ∀ (Z : C) (g : (tensorRight Q'').obj L ⟶ Z)
      (h : Z ⟶ (W.obj L)⟦(1 : ℤ)⟧), Triangle.mk (r L) g h ∈ distTriang C →
      GE (c + (2 - a - b) - 1) Z := fun c L hL Z g h hZ ↦
    hdetect _ Z fun T hT' z ↦ Pretriangulated.eq_zero_of_distTriang hZ
      (exists_comp_tensorRightMate_eq adjQ adj' u (htensor T _ hT)
        (horth _ c _ L (by lia) (hLEshift _ _ (hLEtensor _ _ T C'' hT' hC)) hL))
      (fun t ht ↦ eq_zero_of_comp_shift_map_eq_zero (b := r L)
        (eq_zero_of_comp_tensorRightMate_eq_zero adjQ adj' u (htensor (T⟦(-1 : ℤ)⟧) _ hT)
          (horth _ c _ L (by lia) (hLEtensor _ _ _ C'' (hLEshift _ T hT') hC) hL)) t ht) z
  obtain ⟨Z₁, g₁, h₁, hZ₁⟩ := distinguished_cocone_triangle (r K)
  obtain ⟨Z₂, g₂, h₂, hZ₂⟩ := distinguished_cocone_triangle (r (J ⊗ K))
  have hGE₁ := hJ _ _ (hcone b K hK Z₁ g₁ h₁ hZ₁)
  have hGE₂ := hcone (b + a) (J ⊗ K) (hJ b K hK) Z₂ g₂ h₂ hZ₂
  obtain ⟨w₁, hw₁⟩ := htensor J _ hZ₁
  have hbij : ∀ (Tr : Triangle C), Tr ∈ distTriang C → ∀ m : ℤ, 0 < m → GE m Tr.obj₃ →
      Function.Bijective (fun x : 𝟙_ C ⟶ Tr.obj₁ ↦ x ≫ Tr.mor₁) := fun Tr hTr m hm hGE ↦
    Pretriangulated.bijective_comp_mor₁_of_distTriang hTr
      (fun z ↦ horth 0 m _ _ hm hLEunit hGE z)
      (fun z ↦ horth 0 (m + 1) _ _ (by lia) hLEunit (hGEshift _ _ hGE) z)
  have hb₁ := hbij _ hw₁ _ (by lia) hGE₁
  have hb₂ := hbij _ hZ₂ _ (by lia) hGE₂
  refine (Function.Bijective.of_comp_iff' hb₂ _).mp ?_
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp
    ((bijective_comp_tensorRightDiagonal (Q' := Q') J K).comp hb₁)
  simp only [Function.comp_apply, assoc, Triangle.mk_mor₁, r, adj',
    tensorRightDiagonal_comp_tensorRightMate]

end Approximation

end Adjunction

end CategoryTheory

end

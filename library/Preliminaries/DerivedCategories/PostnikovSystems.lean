/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/PostnikovSystems.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.Elementary
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Postnikov systems

Let `Xₙ ⟶ Xₙ₋₁ ⟶ ⋯ ⟶ X₀` be a complex in a pretriangulated category. A Postnikov system for it
consists of objects `Y₀, …, Yₙ`, an isomorphism `Y₀ ⟶ X₀` and distinguished triangles
`Yᵢ₊₁ ⟶ Xᵢ₊₁ ⟶ Yᵢ ⟶ Yᵢ₊₁⟦1⟧` such that the composites `Xᵢ₊₁ ⟶ Yᵢ ⟶ Xᵢ` are the morphisms of the
complex.

## Main definitions

* `CategoryTheory.Triangulated.PostnikovSystem`: a Postnikov system for a complex.

## Main results

* `CategoryTheory.Triangulated.nonempty_postnikovSystem_of_length_le_two`: a complex of length at
  most two has a Postnikov system.
* `CategoryTheory.Triangulated.nonempty_postnikovSystem_of_hom_shift_eq_zero`: a complex such that
  `Hom(Xᵢ⟦i - j - 2⟧, Xⱼ) = 0` for `i > j + 2` has a Postnikov system.
* `CategoryTheory.Triangulated.PostnikovSystem.hom_shift_obj_eq_zero_and_exists_hom`: if
  `Hom(Xᵢ⟦i - j - 1⟧, X'ⱼ) = 0` for `i > j + 1`, then a morphism of complexes extends to a morphism
  of Postnikov systems.
* `CategoryTheory.Triangulated.PostnikovSystem.exists_iso`: if `Hom(Xᵢ⟦i - j - 1⟧, Xⱼ) = 0` for
  `i > j + 1`, then Postnikov systems for isomorphic complexes are isomorphic.

## References

* [Stacks Project, Tag 0D7Z](https://stacks.math.columbia.edu/tag/0D7Z)
* [Stacks Project, Tag 0D81](https://stacks.math.columbia.edu/tag/0D81)
* [Stacks Project, Tag 0D82](https://stacks.math.columbia.edu/tag/0D82)
* [Stacks Project, Tag 0D83](https://stacks.math.columbia.edu/tag/0D83)
* [Stacks Project, Tag 0FXE](https://stacks.math.columbia.edu/tag/0FXE)
* [Dmitri Orlov, *Derived categories of coherent sheaves and equivalences between them*]
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe v u

namespace CategoryTheory.Triangulated

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-! ### The definition of a Postnikov system -/

/-- A Postnikov system for a complex `Xₙ ⟶ ⋯ ⟶ X₀` with the morphisms `d i : Xᵢ₊₁ ⟶ Xᵢ`: objects
`Y₀, …, Yₙ`, an isomorphism `Y₀ ⟶ X₀` and distinguished triangles `Yᵢ₊₁ ⟶ Xᵢ₊₁ ⟶ Yᵢ ⟶ Yᵢ₊₁⟦1⟧` such
that the composites `Xᵢ₊₁ ⟶ Yᵢ ⟶ Xᵢ` are the morphisms `d i`. -/
@[stacks 0D7Z "Postnikov systems"]
structure PostnikovSystem {n : ℕ} (X : Fin (n + 1) → D)
    (d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc) where
  /-- the objects `Yᵢ` of the Postnikov system -/
  obj : Fin (n + 1) → D
  /-- the morphisms `Yᵢ ⟶ Xᵢ` to the terms of the complex -/
  π : ∀ i, obj i ⟶ X i
  /-- the morphism `Y₀ ⟶ X₀` is an isomorphism -/
  isIso_π_zero : IsIso (π 0) := by infer_instance
  /-- the morphisms `Xᵢ₊₁ ⟶ Yᵢ` -/
  p : ∀ i : Fin n, X i.succ ⟶ obj i.castSucc
  /-- the connecting morphisms `Yᵢ ⟶ Yᵢ₊₁⟦1⟧` -/
  δ : ∀ i : Fin n, obj i.castSucc ⟶ (obj i.succ)⟦(1 : ℤ)⟧
  /-- the triangles `Yᵢ₊₁ ⟶ Xᵢ₊₁ ⟶ Yᵢ ⟶ Yᵢ₊₁⟦1⟧` are distinguished -/
  distinguished : ∀ i : Fin n, Triangle.mk (π i.succ) (p i) (δ i) ∈ distTriang D
  /-- the composition `Xᵢ₊₁ ⟶ Yᵢ ⟶ Xᵢ` is the morphism `Xᵢ₊₁ ⟶ Xᵢ` of the complex -/
  p_comp_π : ∀ i : Fin n, p i ≫ π i.castSucc = d i

attribute [instance] PostnikovSystem.isIso_π_zero

/-! ### Vanishing of `Hom`-groups out of, and into, a shifted object -/

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- If `Hom(A⟦a⟧, B) = 0` and `a = a'`, then `Hom(A⟦a'⟧, B) = 0`. -/
private lemma eq_zero_of_shift_eq {A B : D} {a a' : ℤ} (haa' : a = a')
    (h : ∀ v : A⟦a⟧ ⟶ B, v = 0) (u : A⟦a'⟧ ⟶ B) : u = 0 := by
  subst haa'; exact h u

omit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- If `Hom(A⟦a⟧, B) = 0` and `b + c = a`, then `Hom(A⟦b⟧⟦c⟧, B) = 0`. -/
private lemma eq_zero_of_shift_shift {A B : D} {a b c : ℤ} (habc : b + c = a)
    (h : ∀ v : A⟦a⟧ ⟶ B, v = 0) (u : (A⟦b⟧)⟦c⟧ ⟶ B) : u = 0 := by
  have e := (shiftFunctorAdd' D b c a habc).app A
  rw [← cancel_epi e.hom, h (e.hom ≫ u), comp_zero]

omit [HasZeroObject D] [Pretriangulated D] in
/-- If `Hom(A⟦1⟧, B) = 0` then `Hom(A, B⟦-1⟧) = 0`. -/
private lemma eq_zero_of_shift_hom_eq_zero {A B : D} (h : ∀ v : A⟦(1 : ℤ)⟧ ⟶ B, v = 0)
    (u : A ⟶ B⟦(-1 : ℤ)⟧) : u = 0 := by
  apply (shiftFunctor D (1 : ℤ)).map_injective
  rw [Functor.map_zero,
    ← cancel_mono ((shiftFunctorCompIsoId D (-1) (1 : ℤ) (by ring)).app B).hom, zero_comp,
    h (u⟦(1 : ℤ)⟧' ≫ ((shiftFunctorCompIsoId D (-1) (1 : ℤ) (by ring)).app B).hom)]

omit [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- The vanishing of `Hom(A, B)` is invariant under isomorphisms. -/
private lemma eq_zero_of_iso {A A' B B' : D} (eA : A ≅ A') (eB : B ≅ B')
    (h : ∀ u : A' ⟶ B', u = 0) (u : A ⟶ B) : u = 0 := by
  calc u = eA.hom ≫ (eA.inv ≫ u ≫ eB.hom) ≫ eB.inv := by simp
    _ = 0 := by rw [h (eA.inv ≫ u ≫ eB.hom)]; simp

/-! ### Exactness of `Hom(W, -)` along a distinguished triangle -/

/-- Let `A ⟶ B ⟶ C ⟶ A⟦1⟧` be a distinguished triangle with `Hom(W, A) = 0`. Then a morphism `W ⟶ B`
is determined by its composite with `B ⟶ C`. -/
private lemma hom_ext_obj₂ {T : Triangle D} (hT : T ∈ distTriang D) {W : D}
    (h : ∀ u : W ⟶ T.obj₁, u = 0) {a b : W ⟶ T.obj₂} (hab : a ≫ T.mor₂ = b ≫ T.mor₂) : a = b := by
  obtain ⟨c, hc⟩ := T.coyoneda_exact₂ hT (a - b) (by rw [Preadditive.sub_comp, hab, sub_self])
  rw [h c, zero_comp, sub_eq_zero] at hc
  exact hc

/-- Let `A ⟶ B ⟶ C ⟶ A⟦1⟧` be a distinguished triangle with `Hom(W⟦1⟧, C) = 0`. Then a morphism
`W ⟶ A` is determined by its composite with `A ⟶ B`. -/
private lemma hom_ext_obj₁ {T : Triangle D} (hT : T ∈ distTriang D) {W : D}
    (h : ∀ u : W⟦(1 : ℤ)⟧ ⟶ T.obj₃, u = 0) {a b : W ⟶ T.obj₁}
    (hab : a ≫ T.mor₁ = b ≫ T.mor₁) : a = b :=
  hom_ext_obj₂ (inv_rot_of_distTriang _ hT) (eq_zero_of_shift_hom_eq_zero h) hab

/-- Let `A ⟶ B ⟶ C ⟶ A⟦1⟧` be a distinguished triangle with `Hom(W, B) = 0` and `Hom(W⟦1⟧, C) = 0`.
Then `Hom(W, A) = 0`. -/
private lemma eq_zero_obj₁ {T : Triangle D} (hT : T ∈ distTriang D) {W : D}
    (h₂ : ∀ u : W ⟶ T.obj₂, u = 0) (h₃ : ∀ u : W⟦(1 : ℤ)⟧ ⟶ T.obj₃, u = 0) (u : W ⟶ T.obj₁) :
    u = 0 :=
  hom_ext_obj₁ hT h₃ (a := u) (b := 0) (by rw [h₂ (u ≫ T.mor₁), zero_comp])

/-! ### Existence for complexes of length at most two -/

/-- A complex of length zero has a Postnikov system. -/
private lemma nonempty_postnikovSystem_of_length_zero (X : Fin 1 → D)
    (d : ∀ i : Fin 0, X i.succ ⟶ X i.castSucc) : Nonempty (PostnikovSystem X d) :=
  ⟨{ obj := X
     π := fun _ ↦ 𝟙 _
     p := fun i ↦ i.elim0
     δ := fun i ↦ i.elim0
     distinguished := fun i ↦ i.elim0
     p_comp_π := fun i ↦ i.elim0 }⟩

/-- A complex of length one has a Postnikov system. -/
private lemma nonempty_postnikovSystem_of_length_one (X : Fin 2 → D)
    (d : ∀ i : Fin 1, X i.succ ⟶ X i.castSucc) : Nonempty (PostnikovSystem X d) := by
  obtain ⟨Y₁, a, e₀, hT⟩ := distinguished_cocone_triangle₁ (d 0)
  refine ⟨{ obj := ![X 0, Y₁]
            π := fun i ↦ match i with
              | ⟨0, _⟩ => 𝟙 _
              | ⟨1, _⟩ => a
            p := fun i ↦ match i with
              | ⟨0, _⟩ => d 0
            δ := fun i ↦ match i with
              | ⟨0, _⟩ => e₀
            isIso_π_zero := ?_
            distinguished := ?_
            p_comp_π := ?_ }⟩
  · exact inferInstanceAs (IsIso (𝟙 (X 0)))
  · intro i
    match i with
    | ⟨0, _⟩ => exact hT
  · intro i
    match i with
    | ⟨0, _⟩ => exact Category.comp_id _

/-- A complex of length two has a Postnikov system. -/
private lemma nonempty_postnikovSystem_of_length_two (X : Fin 3 → D)
    (d : ∀ i : Fin 2, X i.succ ⟶ X i.castSucc) (hd : d 1 ≫ d 0 = 0) :
    Nonempty (PostnikovSystem X d) := by
  obtain ⟨Y₁, a, e₀, hT₀⟩ := distinguished_cocone_triangle₁ (d 0)
  obtain ⟨q, hq⟩ : ∃ q : X 2 ⟶ Y₁, d 1 = q ≫ a :=
    (Triangle.mk a (d 0) e₀).coyoneda_exact₂ hT₀ (d 1) hd
  obtain ⟨Y₂, b, e₁, hT₁⟩ := distinguished_cocone_triangle₁ q
  refine ⟨{ obj := ![X 0, Y₁, Y₂]
            π := fun i ↦ match i with
              | ⟨0, _⟩ => 𝟙 _
              | ⟨1, _⟩ => a
              | ⟨2, _⟩ => b
            p := fun i ↦ match i with
              | ⟨0, _⟩ => d 0
              | ⟨1, _⟩ => q
            δ := fun i ↦ match i with
              | ⟨0, _⟩ => e₀
              | ⟨1, _⟩ => e₁
            isIso_π_zero := ?_
            distinguished := ?_
            p_comp_π := ?_ }⟩
  · exact inferInstanceAs (IsIso (𝟙 (X 0)))
  · intro i
    match i with
    | ⟨0, _⟩ => exact hT₀
    | ⟨1, _⟩ => exact hT₁
  · intro i
    match i with
    | ⟨0, _⟩ => exact Category.comp_id _
    | ⟨1, _⟩ => exact hq.symm

/-- A complex of length at most two in a pretriangulated category has a Postnikov system. -/
theorem nonempty_postnikovSystem_of_length_le_two {n : ℕ}
    (hn : n ≤ 2) (X : Fin (n + 1) → D) (d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc)
    (hd : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), d ⟨(i : ℕ) + 1, h⟩ ≫ d i = 0) :
    Nonempty (PostnikovSystem X d) := by
  interval_cases n
  · exact nonempty_postnikovSystem_of_length_zero X d
  · exact nonempty_postnikovSystem_of_length_one X d
  · exact nonempty_postnikovSystem_of_length_two X d (hd 0 (by norm_num))

/-! ### Vanishing along a Postnikov system -/

/-- Let the `Yⱼ` be the objects of a Postnikov system for `Xₙ ⟶ ⋯ ⟶ X₀`. If `Hom(W⟦c - k⟧, Xₖ) = 0`
for all `k ≤ j`, then `Hom(W⟦c - j⟧, Yⱼ) = 0`. -/
private lemma eq_zero_of_hom_shift_eq_zero {m : ℕ} {X : Fin (m + 1) → D}
    {d : ∀ i : Fin m, X i.succ ⟶ X i.castSucc} (S : PostnikovSystem X d) {W : D} (c : ℤ) :
    ∀ j : Fin (m + 1), (∀ k : Fin (m + 1), (k : ℕ) ≤ (j : ℕ) →
        ∀ u : W⟦c - ((k : ℕ) : ℤ)⟧ ⟶ X k, u = 0) →
      ∀ u : W⟦c - ((j : ℕ) : ℤ)⟧ ⟶ S.obj j, u = 0 := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro h u
    rw [← cancel_mono (S.π 0), h 0 le_rfl (u ≫ S.π 0), zero_comp]
  | succ j ih =>
    intro h u
    refine eq_zero_obj₁ (S.distinguished j) (h j.succ le_rfl) (fun v ↦ ?_) u
    refine eq_zero_of_shift_shift (by simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring)
      (ih (fun k hk ↦ h k (by simp only [Fin.val_castSucc, Fin.val_succ] at hk ⊢; lia))) v

/-- If `Hom(W⟦1⟧, Yᵢ₋₁) = 0`, then a morphism `W ⟶ Yᵢ` is zero if its composite with `Yᵢ ⟶ Xᵢ` is
zero. -/
private lemma eq_zero_of_comp_π_eq_zero {m : ℕ} {X : Fin (m + 1) → D}
    {d : ∀ i : Fin m, X i.succ ⟶ X i.castSucc} (S : PostnikovSystem X d) {W : D} :
    ∀ i : Fin (m + 1), (∀ k : Fin (m + 1), (k : ℕ) + 1 = (i : ℕ) →
        ∀ v : W⟦(1 : ℤ)⟧ ⟶ S.obj k, v = 0) →
      ∀ α : W ⟶ S.obj i, α ≫ S.π i = 0 → α = 0 := by
  intro i
  induction i using Fin.cases with
  | zero =>
    intro _ α hα
    rw [← cancel_mono (S.π 0), hα, zero_comp]
  | succ k =>
    intro hW α hα
    exact hom_ext_obj₁ (S.distinguished k) (hW k.castSucc (by simp)) (b := 0) (by simpa using hα)

/-! ### Extending a morphism of complexes -/

section Extend

variable {n : ℕ} {X X' : Fin (n + 1) → D} {d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc}
  {d' : ∀ i : Fin n, X' i.succ ⟶ X' i.castSucc}

/-- If `Hom(Xᵢ⟦i - j - 1⟧, X'ⱼ) = 0` for `i > j + 1`, then `Hom(Xᵢ⟦i - j - 1⟧, Y'ⱼ) = 0` for
`i > j + 1`, where the `Y'ⱼ` are the objects of a Postnikov system for `X'ₙ ⟶ ⋯ ⟶ X'₀`. -/
private lemma hom_shift_obj_eq_zero (S' : PostnikovSystem X' d')
    (h : ∀ i j : Fin (n + 1), (j : ℕ) + 1 < (i : ℕ) →
      ∀ u : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1⟧ ⟶ X' j, u = 0) (i j : Fin (n + 1))
    (hij : (j : ℕ) + 1 < (i : ℕ)) (u : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1⟧ ⟶ S'.obj j) :
    u = 0 := by
  refine eq_zero_of_shift_eq (a := ((i : ℕ) : ℤ) - 1 - ((j : ℕ) : ℤ)) (by ring)
    (eq_zero_of_hom_shift_eq_zero S' (((i : ℕ) : ℤ) - 1) j fun k hk v ↦ ?_) u
  exact eq_zero_of_shift_eq (by ring) (h i k (by lia)) v

/-- Let `g : Yⱼ ⟶ Y'ⱼ` be compatible with a morphism of complexes in the degree `j`, and let
`Hom(Xⱼ₊₁⟦1⟧, Y'ⱼ₋₁) = 0`. Then `g` commutes with the morphisms `Xⱼ₊₁ ⟶ Yⱼ` and `X'ⱼ₊₁ ⟶ Y'ⱼ`. -/
private lemma p_comp_eq_of_comp_π_eq (S : PostnikovSystem X d) (S' : PostnikovSystem X' d')
    {j : Fin n} {fc : X j.castSucc ⟶ X' j.castSucc} {fs : X j.succ ⟶ X' j.succ}
    (hf : d j ≫ fc = fs ≫ d' j) {g : S.obj j.castSucc ⟶ S'.obj j.castSucc}
    (hg : g ≫ S'.π j.castSucc = S.π j.castSucc ≫ fc)
    (hv : ∀ k : Fin (n + 1), (k : ℕ) + 1 = (j : ℕ) →
      ∀ v : (X j.succ)⟦(1 : ℤ)⟧ ⟶ S'.obj k, v = 0) :
    S.p j ≫ g = fs ≫ S'.p j := by
  rw [← sub_eq_zero]
  refine eq_zero_of_comp_π_eq_zero S' j.castSucc (by simpa using hv) _ ?_
  rw [Preadditive.sub_comp, Category.assoc, hg, ← Category.assoc, S.p_comp_π j, Category.assoc,
    S'.p_comp_π j, hf, sub_self]

/-- A morphism `Yⱼ ⟶ Y'ⱼ` that commutes with `Xⱼ₊₁ ⟶ Yⱼ` and `X'ⱼ₊₁ ⟶ Y'ⱼ` extends to a morphism of
the distinguished triangles in the degree `j`. -/
private lemma exists_hom_succ (S : PostnikovSystem X d) (S' : PostnikovSystem X' d') {j : Fin n}
    {fs : X j.succ ⟶ X' j.succ} {g : S.obj j.castSucc ⟶ S'.obj j.castSucc}
    (hsq : S.p j ≫ g = fs ≫ S'.p j) :
    ∃ a : S.obj j.succ ⟶ S'.obj j.succ, a ≫ S'.π j.succ = S.π j.succ ≫ fs ∧
      S.δ j ≫ a⟦(1 : ℤ)⟧' = g ≫ S'.δ j := by
  obtain ⟨a, ha₁, ha₃⟩ := complete_distinguished_triangle_morphism₁
    (Triangle.mk (S.π j.succ) (S.p j) (S.δ j)) (Triangle.mk (S'.π j.succ) (S'.p j) (S'.δ j))
    (S.distinguished j) (S'.distinguished j) fs g (by simpa using hsq)
  exact ⟨a, by simpa using ha₁.symm, by simpa using ha₃⟩

/-- The morphisms `g i : Yᵢ ⟶ Y'ᵢ` are compatible with a morphism of complexes and the structure of
the two Postnikov systems in the degrees `i ≤ m`. -/
private def IsHomLE (S : PostnikovSystem X d) (S' : PostnikovSystem X' d') (f : ∀ i, X i ⟶ X' i)
    (m : ℕ) (g : ∀ i, S.obj i ⟶ S'.obj i) : Prop :=
  (∀ i : Fin (n + 1), (i : ℕ) ≤ m → g i ≫ S'.π i = S.π i ≫ f i) ∧
    (∀ i : Fin n, (i : ℕ) < m → S.p i ≫ g i.castSucc = f i.succ ≫ S'.p i) ∧
    (∀ i : Fin n, (i : ℕ) < m → S.δ i ≫ (g i.succ)⟦(1 : ℤ)⟧' = g i.castSucc ≫ S'.δ i)

/-- Let the morphisms `g i` be compatible in the degrees `i ≤ j`, and let `a : Yⱼ₊₁ ⟶ Y'ⱼ₊₁` be
compatible with `g j`. Then the morphisms `g i` with `a` in degree `j + 1` are compatible in the
degrees `i ≤ j + 1`. -/
private lemma IsHomLE.update {S : PostnikovSystem X d} {S' : PostnikovSystem X' d'}
    {f : ∀ i, X i ⟶ X' i} {j : Fin n} {g : ∀ i, S.obj i ⟶ S'.obj i} (hg : IsHomLE S S' f j g)
    (hsq : S.p j ≫ g j.castSucc = f j.succ ≫ S'.p j) {a : S.obj j.succ ⟶ S'.obj j.succ}
    (ha₁ : a ≫ S'.π j.succ = S.π j.succ ≫ f j.succ)
    (ha₃ : S.δ j ≫ a⟦(1 : ℤ)⟧' = g j.castSucc ≫ S'.δ j) :
    IsHomLE S S' f (j + 1) (Function.update g j.succ a) := by
  have hupd : ∀ i : Fin (n + 1), (i : ℕ) ≤ (j : ℕ) → Function.update g j.succ a i = g i :=
    fun i hi ↦ Function.update_of_ne (Fin.ne_of_val_ne (by simp only [Fin.val_succ]; lia)) _ _
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases eq_or_lt_of_le hi with heq | hlt
    · obtain rfl : i = j.succ := Fin.val_inj.mp (by simpa using heq)
      rw [Function.update_self, ha₁]
    · rw [hupd i (Nat.lt_succ_iff.mp hlt)]
      exact hg.1 i (Nat.lt_succ_iff.mp hlt)
  · rw [hupd i.castSucc (Nat.lt_succ_iff.mp hi)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
    · obtain rfl : i = j := Fin.val_inj.mp heq
      exact hsq
    · exact hg.2.1 i hlt
  · rw [hupd i.castSucc (Nat.lt_succ_iff.mp hi)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
    · obtain rfl : i = j := Fin.val_inj.mp heq
      rw [Function.update_self, ha₃]
    · rw [hupd i.succ (by simp only [Fin.val_succ]; lia)]
      exact hg.2.2 i hlt

/-- A morphism of complexes extends to morphisms `Yᵢ ⟶ Y'ᵢ` that are compatible with the structure
of the two Postnikov systems in the degrees `i ≤ m`. -/
private lemma exists_isHomLE (S : PostnikovSystem X d) (S' : PostnikovSystem X' d')
    (f : ∀ i, X i ⟶ X' i) (hf : ∀ i : Fin n, d i ≫ f i.castSucc = f i.succ ≫ d' i)
    (hY : ∀ i k : Fin (n + 1), (k : ℕ) + 1 < (i : ℕ) →
      ∀ u : (X i)⟦((i : ℕ) : ℤ) - ((k : ℕ) : ℤ) - 1⟧ ⟶ S'.obj k, u = 0) (m : Fin (n + 1)) :
    ∃ g : ∀ i, S.obj i ⟶ S'.obj i, IsHomLE S S' f m g := by
  induction m using Fin.induction with
  | zero =>
    refine ⟨Fin.cases (S.π 0 ≫ f 0 ≫ inv (S'.π 0)) fun _ ↦ 0, fun i hi ↦ ?_,
      fun i hi ↦ absurd hi (by simp), fun i hi ↦ absurd hi (by simp)⟩
    obtain rfl : i = 0 := Fin.val_inj.mp (by simpa using hi)
    simp
  | succ j ih =>
    obtain ⟨g, hg⟩ := ih
    have hsq : S.p j ≫ g j.castSucc = f j.succ ≫ S'.p j :=
      p_comp_eq_of_comp_π_eq S S' (hf j) (hg.1 j.castSucc le_rfl) fun k hk v ↦
        eq_zero_of_shift_eq (by simp only [Fin.val_succ]; lia)
          (hY j.succ k (by simp only [Fin.val_succ]; lia)) v
    obtain ⟨a, ha₁, ha₃⟩ := exists_hom_succ S S' hsq
    exact ⟨_, hg.update hsq ha₁ ha₃⟩

end Extend

/-- Let `S'` be a Postnikov system for a complex `X'ₙ ⟶ ⋯ ⟶ X'₀`, with the objects `Y'ⱼ`, and let
`Hom(Xᵢ⟦i - j - 1⟧, X'ⱼ) = 0` for `i > j + 1`. Then `Hom(Xᵢ⟦i - j - 1⟧, Y'ⱼ) = 0` for `i > j + 1`,
and for every Postnikov system `S` for `Xₙ ⟶ ⋯ ⟶ X₀`, every morphism of complexes extends to a
morphism of Postnikov systems `S ⟶ S'`. -/
@[stacks 0D82]
theorem PostnikovSystem.hom_shift_obj_eq_zero_and_exists_hom {n : ℕ}
    (X : Fin (n + 1) → D) (d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc)
    {X' : Fin (n + 1) → D} {d' : ∀ i : Fin n, X' i.succ ⟶ X' i.castSucc}
    (S' : PostnikovSystem X' d')
    (h : ∀ i j : Fin (n + 1), (j : ℕ) + 1 < (i : ℕ) →
      ∀ f : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1⟧ ⟶ X' j, f = 0) :
    (∀ i j : Fin (n + 1), (j : ℕ) + 1 < (i : ℕ) →
        ∀ f : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1⟧ ⟶ S'.obj j, f = 0) ∧
      ∀ (S : PostnikovSystem X d) (f : ∀ i, X i ⟶ X' i),
        (∀ i : Fin n, d i ≫ f i.castSucc = f i.succ ≫ d' i) →
        ∃ g : ∀ i, S.obj i ⟶ S'.obj i,
          (∀ i, g i ≫ S'.π i = S.π i ≫ f i) ∧
          (∀ i : Fin n, S.p i ≫ g i.castSucc = f i.succ ≫ S'.p i) ∧
          (∀ i : Fin n, S.δ i ≫ (g i.succ)⟦(1 : ℤ)⟧' = g i.castSucc ≫ S'.δ i) := by
  refine ⟨hom_shift_obj_eq_zero S' h, fun S f hf ↦ ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := exists_isHomLE S S' f hf (hom_shift_obj_eq_zero S' h) (Fin.last n)
  exact ⟨g, fun i ↦ h1 i (by simpa using Nat.lt_succ_iff.mp i.isLt), fun i ↦ h2 i (by simp),
    fun i ↦ h3 i (by simp)⟩

/-! ### The lift `Xₙ ⟶ Yₙ₋₁` -/

/-- Let `S` be a Postnikov system for a complex `Xₘ₊₂ ⟶ ⋯ ⟶ X₀`, and let `u : W ⟶ Xₘ₊₂` be a
morphism whose composite with `Xₘ₊₂ ⟶ Xₘ₊₁` is zero. If `Hom(W⟦1⟧, Yₘ) = 0`, then `u` factors
through `Yₘ₊₂ ⟶ Xₘ₊₂`. -/
private lemma exists_lift_π {m : ℕ} {X : Fin (m + 3) → D}
    {d : ∀ i : Fin (m + 2), X i.succ ⟶ X i.castSucc} (S : PostnikovSystem X d) {W : D}
    (u : W ⟶ X (Fin.last (m + 2))) (hu : u ≫ d (Fin.last (m + 1)) = 0)
    (hW : ∀ v : W⟦(1 : ℤ)⟧ ⟶ S.obj ((Fin.last m).castSucc.castSucc), v = 0) :
    ∃ q : W ⟶ S.obj (Fin.last (m + 2)), q ≫ S.π (Fin.last (m + 2)) = u := by
  have hp : u ≫ S.p (Fin.last (m + 1)) = 0 := by
    refine hom_ext_obj₁ (S.distinguished ((Fin.last m).castSucc)) hW (b := 0) ?_
    have hpπ : S.p (Fin.last (m + 1)) ≫ S.π ((Fin.last m).castSucc.succ) =
      d (Fin.last (m + 1)) := S.p_comp_π (Fin.last (m + 1))
    simp only [Triangle.mk_mor₁, Category.assoc, hpπ, hu, zero_comp]
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ _ (S.distinguished (Fin.last (m + 1))) u hp
  exact ⟨q, hq.symm⟩

/-! ### Extending a Postnikov system by one triangle -/

omit [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- Objects `Y₀, …, Yₘ` and an object `Z` form a family with one more object, and so do the
morphisms of a Postnikov system. -/
private lemma exists_snoc {m : ℕ} {X : Fin (m + 2) → D} (Y : Fin (m + 1) → D) (Z : D)
    (π : ∀ i, Y i ⟶ X i.castSucc) (a : Z ⟶ X (Fin.last (m + 1)))
    (p : ∀ i : Fin m, X i.succ.castSucc ⟶ Y i.castSucc)
    (q : X (Fin.last (m + 1)) ⟶ Y (Fin.last m))
    (δ : ∀ i : Fin m, Y i.castSucc ⟶ (Y i.succ)⟦(1 : ℤ)⟧) (c : Y (Fin.last m) ⟶ Z⟦(1 : ℤ)⟧) :
    ∃ (Y' : Fin (m + 2) → D) (e : ∀ j : Fin (m + 1), Y' j.castSucc = Y j)
      (e' : Y' (Fin.last (m + 1)) = Z) (π' : ∀ i, Y' i ⟶ X i)
      (p' : ∀ i : Fin (m + 1), X i.succ ⟶ Y' i.castSucc)
      (δ' : ∀ i : Fin (m + 1), Y' i.castSucc ⟶ (Y' i.succ)⟦(1 : ℤ)⟧),
      (∀ j : Fin (m + 1), π' j.castSucc = eqToHom (e j) ≫ π j) ∧
      π' (Fin.last (m + 1)) = eqToHom e' ≫ a ∧
      (∀ j : Fin m, p' j.castSucc = p j ≫ eqToHom (e j.castSucc).symm) ∧
      p' (Fin.last m) = q ≫ eqToHom (e (Fin.last m)).symm ∧
      (∀ j : Fin m, δ' j.castSucc =
        eqToHom (e j.castSucc) ≫ δ j ≫ (eqToHom (e j.succ).symm)⟦(1 : ℤ)⟧') ∧
      δ' (Fin.last m) = eqToHom (e (Fin.last m)) ≫ c ≫ (eqToHom e'.symm)⟦(1 : ℤ)⟧' :=
  have e (j : Fin (m + 1)) : (Fin.snoc Y Z : Fin (m + 2) → D) j.castSucc = Y j := by simp
  have e' : (Fin.snoc Y Z : Fin (m + 2) → D) (Fin.last (m + 1)) = Z := by simp
  ⟨Fin.snoc Y Z, e, e', Fin.lastCases (eqToHom e' ≫ a) (fun j ↦ eqToHom (e j) ≫ π j),
    Fin.lastCases (q ≫ eqToHom (e (Fin.last m)).symm) (fun j ↦ p j ≫ eqToHom (e j.castSucc).symm),
    Fin.lastCases (eqToHom (e (Fin.last m)) ≫ c ≫ (eqToHom e'.symm)⟦(1 : ℤ)⟧')
      (fun j ↦ eqToHom (e j.castSucc) ≫ δ j ≫ (eqToHom (e j.succ).symm)⟦(1 : ℤ)⟧'),
    fun j ↦ Fin.lastCases_castSucc j, Fin.lastCases_last, fun j ↦ Fin.lastCases_castSucc j,
    Fin.lastCases_last, fun j ↦ Fin.lastCases_castSucc j, Fin.lastCases_last⟩

/-- Let `S` be a Postnikov system for the complex `Xₘ ⟶ ⋯ ⟶ X₀`. If `Xₘ₊₁ ⟶ Xₘ` factors through
`Yₘ ⟶ Xₘ`, then the complex `Xₘ₊₁ ⟶ ⋯ ⟶ X₀` has a Postnikov system. -/
private lemma nonempty_postnikovSystem_snoc {m : ℕ} {X : Fin (m + 2) → D}
    {d : ∀ i : Fin (m + 1), X i.succ ⟶ X i.castSucc}
    (S : PostnikovSystem (fun i : Fin (m + 1) ↦ X i.castSucc) (fun i : Fin m ↦ d i.castSucc))
    (q : X (Fin.last (m + 1)) ⟶ S.obj (Fin.last m))
    (hq : q ≫ S.π (Fin.last m) = d (Fin.last m)) : Nonempty (PostnikovSystem X d) := by
  obtain ⟨Z, a, c, hT⟩ := distinguished_cocone_triangle₁ q
  obtain ⟨Y, e, e', π, p, δ, hπ, hπ', hp, hp', hδ, hδ'⟩ := exists_snoc S.obj Z S.π a S.p q S.δ c
  refine ⟨{ obj := Y, π := π, p := p, δ := δ, isIso_π_zero := ?_, distinguished := ?_,
            p_comp_π := ?_ }⟩
  · rw [show π 0 = eqToHom (e 0) ≫ S.π 0 from hπ 0]
    exact IsIso.comp_isIso' (eqToIso (e 0)).isIso_hom S.isIso_π_zero
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [show π (Fin.last m).succ = eqToHom e' ≫ a from hπ', hp', hδ']
      exact isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (eqToIso e') (Iso.refl _)
        (eqToIso (e (Fin.last m))) (by simp) (by simp) (by simp))
    | cast j =>
      rw [show π j.castSucc.succ = eqToHom (e j.succ) ≫ S.π j.succ from hπ j.succ, hp j, hδ j]
      exact isomorphic_distinguished _ (S.distinguished j) _
        (Triangle.isoMk _ _ (eqToIso (e j.succ)) (Iso.refl _) (eqToIso (e j.castSucc))
          (by simp) (by simp) (by simp))
  · intro i
    induction i using Fin.lastCases with
    | last => simp [hp', hπ, hq]
    | cast j => simpa [hp, hπ] using S.p_comp_π j

/-! ### Existence under a vanishing hypothesis -/

/-- A complex `Xₙ ⟶ ⋯ ⟶ X₀` in a pretriangulated category such that `Hom(Xᵢ⟦i - j - 2⟧, Xⱼ) = 0` for
`i > j + 2` has a Postnikov system. -/
@[stacks 0D83]
theorem nonempty_postnikovSystem_of_hom_shift_eq_zero {n : ℕ} (X : Fin (n + 1) → D)
    (d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc)
    (hd : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), d ⟨(i : ℕ) + 1, h⟩ ≫ d i = 0)
    (h : ∀ i j : Fin (n + 1), (j : ℕ) + 2 < (i : ℕ) →
      ∀ u : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 2⟧ ⟶ X j, u = 0) :
    Nonempty (PostnikovSystem X d) := by
  induction n with
  | zero => exact nonempty_postnikovSystem_of_length_le_two (by lia) X d hd
  | succ m ih =>
    rcases le_or_gt (m + 1) 2 with hm | hm
    · exact nonempty_postnikovSystem_of_length_le_two hm X d hd
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by lia⟩
    obtain ⟨S⟩ := ih (fun i ↦ X i.castSucc) (fun i ↦ d i.castSucc)
      (fun i hi ↦ hd i.castSucc (by simp only [Fin.val_castSucc]; lia))
      (fun i j hij ↦ by simpa using h i.castSucc j.castSucc (by simpa using hij))
    obtain ⟨q, hq⟩ := exists_lift_π S (d (Fin.last (k + 2)))
      (hd (Fin.last (k + 1)).castSucc (by simp only [Fin.val_castSucc, Fin.val_last]; lia))
      (eq_zero_of_shift_eq (by simp) (eq_zero_of_hom_shift_eq_zero S ((k : ℤ) + 1) _
        (fun j hj ↦ eq_zero_of_shift_eq
          (by simp only [Fin.val_last, Fin.val_castSucc]; push_cast; ring)
          (h (Fin.last (k + 3)) j.castSucc (by
            simp only [Fin.val_castSucc, Fin.val_last] at hj ⊢; lia)))))
    exact nonempty_postnikovSystem_snoc S q hq

/-! ### Uniqueness up to isomorphism -/

/-- A morphism of Postnikov systems over an isomorphism of complexes is an isomorphism. -/
private lemma isIso_of_hom_postnikovSystem {n : ℕ} {X X' : Fin (n + 1) → D}
    {d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc} {d' : ∀ i : Fin n, X' i.succ ⟶ X' i.castSucc}
    {S : PostnikovSystem X d} {S' : PostnikovSystem X' d'} {f : ∀ i, X i ⟶ X' i}
    (hf : ∀ i, IsIso (f i)) {g : ∀ i, S.obj i ⟶ S'.obj i}
    (hgπ : ∀ i, g i ≫ S'.π i = S.π i ≫ f i)
    (hgp : ∀ i : Fin n, S.p i ≫ g i.castSucc = f i.succ ≫ S'.p i)
    (hgδ : ∀ i : Fin n, S.δ i ≫ (g i.succ)⟦(1 : ℤ)⟧' = g i.castSucc ≫ S'.δ i) (i : Fin (n + 1)) :
    IsIso (g i) := by
  induction i using Fin.induction with
  | zero =>
    have := hf 0
    rw [show g 0 = (S.π 0 ≫ f 0) ≫ inv (S'.π 0) by rw [← hgπ 0]; simp]
    infer_instance
  | succ j ih =>
    exact isIso₁_of_isIso₂₃ (T := Triangle.mk (S.π j.succ) (S.p j) (S.δ j))
      (T' := Triangle.mk (S'.π j.succ) (S'.p j) (S'.δ j))
      { hom₁ := g j.succ
        hom₂ := f j.succ
        hom₃ := g j.castSucc
        comm₁ := (hgπ j.succ).symm
        comm₂ := hgp j
        comm₃ := hgδ j } (S.distinguished j) (S'.distinguished j) (hf j.succ) ih

/-- Let `Xₙ ⟶ ⋯ ⟶ X₀` be a complex in a pretriangulated category with `Hom(Xᵢ⟦i - j - 1⟧, Xⱼ) = 0`
for `i > j + 1`. Then an isomorphism to a complex `X'ₙ ⟶ ⋯ ⟶ X'₀` extends to an isomorphism of any
two Postnikov systems for the complexes. In particular, any two Postnikov systems for `Xₙ ⟶ ⋯ ⟶ X₀`
are isomorphic. -/
@[stacks 0D83]
theorem PostnikovSystem.exists_iso {n : ℕ} {X X' : Fin (n + 1) → D}
    {d : ∀ i : Fin n, X i.succ ⟶ X i.castSucc} {d' : ∀ i : Fin n, X' i.succ ⟶ X' i.castSucc}
    (h : ∀ i j : Fin (n + 1), (j : ℕ) + 1 < (i : ℕ) →
      ∀ u : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1⟧ ⟶ X j, u = 0)
    (S : PostnikovSystem X d) (S' : PostnikovSystem X' d') (f : ∀ i, X i ≅ X' i)
    (hf : ∀ i : Fin n, d i ≫ (f i.castSucc).hom = (f i.succ).hom ≫ d' i) :
    ∃ g : ∀ i, S.obj i ≅ S'.obj i,
      (∀ i, (g i).hom ≫ S'.π i = S.π i ≫ (f i).hom) ∧
      (∀ i : Fin n, S.p i ≫ (g i.castSucc).hom = (f i.succ).hom ≫ S'.p i) ∧
      (∀ i : Fin n, S.δ i ≫ ((g i.succ).hom)⟦(1 : ℤ)⟧' =
        (g i.castSucc).hom ≫ S'.δ i) := by
  have h' : ∀ i j : Fin (n + 1), (j : ℕ) + 1 < (i : ℕ) →
      ∀ u : (X i)⟦((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - 1⟧ ⟶ X' j, u = 0 := fun i j hij u ↦
    eq_zero_of_iso (Iso.refl _) (f j).symm (h i j hij) u
  obtain ⟨g, hgπ, hgp, hgδ⟩ :=
    (PostnikovSystem.hom_shift_obj_eq_zero_and_exists_hom X d S' h').2 S (fun i ↦ (f i).hom) hf
  have := isIso_of_hom_postnikovSystem (fun i ↦ inferInstance) hgπ hgp hgδ
  exact ⟨fun i ↦ asIso (g i), hgπ, hgp, hgδ⟩

end CategoryTheory.Triangulated

end

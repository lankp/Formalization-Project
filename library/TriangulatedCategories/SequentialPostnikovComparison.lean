/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.SequentialPostnikovComparison

/-!
# Uniqueness of the first stages of a sequential Postnikov system

Let `P` and `Q` be sequential Postnikov systems, with objects `Yₙ` and `Y'ₙ`, of two complexes
`⋯ ⟶ X₁ ⟶ X₀` and `⋯ ⟶ X'₁ ⟶ X'₀` in a triangulated category. If the two complexes are isomorphic in
the degrees `0, …, m` and `Hom(Xᵢ[t], X'ⱼ) = 0` for `t > 0` and `i, j ≤ m`, then `Yₘ[m]` and
`Y'ₘ[m]` are isomorphic, compatibly with the maps from `X₀` and `X'₀`. AxiomMath's
`CategoryTheory.Triangulated.SequentialPostnikovSystem.exists_iso` asks for these conditions in all
degrees.

## Main definitions

* `CategoryTheory.Triangulated.SequentialPostnikovSystem.fromZero`: the map `X₀ ⟶ Yₙ[n]`.

## Main results

* `CategoryTheory.Triangulated.SequentialPostnikovSystem.exists_iso_fromZero`: the comparison.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.hom_ext_fromZero`: morphisms from `Yₘ[m]`
  are determined by their restriction to `X₀`.
* `CategoryTheory.Triangulated.SequentialPostnikovSystem.exists_iso_map_fromZero`: the comparison of
  the images of two systems under triangulated functors.

## References

* [Bal09, Lemma 4.4 and Corollary 4.5]
* [Stacks Project, Tag 0D83](https://stacks.math.columbia.edu/tag/0D83)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.SequentialPostnikovSystem

section Comparison

variable {D : Type*} [Category D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]
  {X X' : ℕ → D} {d : ∀ n, X (n + 1) ⟶ X n} {d' : ∀ n, X' (n + 1) ⟶ X' n}

/-- The map `X₀ ⟶ Yₙ[n]` of a sequential Postnikov system: the composition of `X₀ ≅ Y₀` with the
transition maps `Yᵢ[i] ⟶ Yᵢ₊₁[i + 1]` for `i < n`. -/
noncomputable def fromZero (P : SequentialPostnikovSystem X d) :
    ∀ n : ℕ, X 0 ⟶ (P.obj n)⟦(n : ℤ)⟧
  | 0 => inv (P.π 0) ≫ (shiftFunctorZero D ℤ).inv.app (P.obj 0)
  | n + 1 => P.fromZero n ≫ P.sequenceStep n

variable (P : SequentialPostnikovSystem X d) (P' : SequentialPostnikovSystem X' d')

/-- The map `X₀ ⟶ Yₙ₊₁[n + 1]` is the map `X₀ ⟶ Yₙ[n]` followed by the transition map. -/
theorem fromZero_succ (n : ℕ) : P.fromZero (n + 1) = P.fromZero n ≫ P.sequenceStep n :=
  rfl

/-- Morphisms `Yₙ ⟶ Y'ₙ` and `Yₙ₊₁ ⟶ Y'ₙ₊₁` compatible with the connecting morphisms are compatible
with the transition maps `Yₙ[n] ⟶ Yₙ₊₁[n + 1]`. -/
theorem sequenceStep_comp_map {n : ℕ} (a : P.obj n ⟶ P'.obj n) (b : P.obj (n + 1) ⟶ P'.obj (n + 1))
    (h : P.δ n ≫ b⟦(1 : ℤ)⟧' = a ≫ P'.δ n) :
    P.sequenceStep n ≫ b⟦((n + 1 : ℕ) : ℤ)⟧' = a⟦(n : ℤ)⟧' ≫ P'.sequenceStep n := by
  have hb := (shiftFunctorAdd' D 1 (n : ℤ) ((n + 1 : ℕ) : ℤ) (by lia)).inv.naturality b
  dsimp only [sequenceStep, Functor.comp_map, Iso.app_inv] at hb ⊢
  rw [Category.assoc, ← hb, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]

/-- A morphism `Y₀ ⟶ Y'₀` over `X₀ ⟶ X'₀` is compatible with the maps `X₀ ⟶ Y₀[0]` and
`X'₀ ⟶ Y'₀[0]`. -/
theorem fromZero_zero_comp_map (a : P.obj 0 ⟶ P'.obj 0) (b : X 0 ⟶ X' 0)
    (h : a ≫ P'.π 0 = P.π 0 ≫ b) :
    P.fromZero 0 ≫ a⟦((0 : ℕ) : ℤ)⟧' = b ≫ P'.fromZero 0 := by
  have hz : (shiftFunctorZero D ℤ).inv.app (P.obj 0) ≫ a⟦((0 : ℕ) : ℤ)⟧' =
      a ≫ (shiftFunctorZero D ℤ).inv.app (P'.obj 0) :=
    ((shiftFunctorZero D ℤ).inv.naturality a).symm
  have ha : inv (P.π 0) ≫ a = b ≫ inv (P'.π 0) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, h]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hz).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ha).trans (Category.assoc _ _ _))))

/-- **Uniqueness of the first stages of a Postnikov system.** Isomorphisms `eₙ : Xₙ ≅ X'ₙ` for
`n ≤ m`, compatible with the differentials, extend to an isomorphism `Yₘ[m] ≅ Y'ₘ[m]` compatible
with the maps from `X₀ ≅ X'₀`, as soon as `Hom(Xᵢ[t], X'ⱼ) = 0` for `t > 0` and `i, j ≤ m`. -/
theorem exists_iso_fromZero (m : ℕ) (e : ∀ n, n ≤ m → (X n ≅ X' n))
    (he : ∀ n (hn : n + 1 ≤ m),
      d n ≫ (e n (Nat.le_of_succ_le hn)).hom = (e (n + 1) hn).hom ≫ d' n)
    (h : ∀ i j : ℕ, i ≤ m → j ≤ m → ∀ t : ℤ, 0 < t → ∀ f : (X i)⟦t⟧ ⟶ X' j, f = 0) :
    ∃ γ : (P.obj m)⟦(m : ℤ)⟧ ≅ (P'.obj m)⟦(m : ℤ)⟧,
      P.fromZero m ≫ γ.hom = (e 0 m.zero_le).hom ≫ P'.fromZero m := by
  have h' (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (t : ℤ) (ht : 0 < t) (f : (X i)⟦t⟧ ⟶ X j) : f = 0 :=
    (cancel_mono (e j hj).hom).1 ((h i j hi hj t ht _).trans zero_comp.symm)
  obtain ⟨g, hg, hδ⟩ : ∃ g : ∀ n, n ≤ m → (P.obj n ≅ P'.obj n),
      (g 0 m.zero_le).hom ≫ P'.π 0 = P.π 0 ≫ (e 0 m.zero_le).hom ∧
      ∀ n (hn : n + 1 ≤ m), P.δ n ≫ (g (n + 1) hn).hom⟦(1 : ℤ)⟧' =
        (g n (Nat.le_of_succ_le hn)).hom ≫ P'.δ n := by
    obtain ⟨γ, hπ, -, hδ⟩ := PostnikovSystem.exists_iso
      (fun i j _ f ↦ h' i.1 j.1 (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) _ (by lia) f)
      (P.truncate m) (P'.truncate m) (fun i ↦ e i.1 (Nat.le_of_lt_succ i.2)) (fun i ↦ he i.1 i.2)
    exact ⟨fun n hn ↦ γ ⟨n, Nat.lt_succ_of_le hn⟩, hπ 0, fun n hn ↦ hδ ⟨n, hn⟩⟩
  suffices key : ∀ n (hn : n ≤ m), P.fromZero n ≫ (g n hn).hom⟦(n : ℤ)⟧' =
      (e 0 m.zero_le).hom ≫ P'.fromZero n from
    ⟨(shiftFunctor D (m : ℤ)).mapIso (g m le_rfl), key m le_rfl⟩
  intro n
  induction n with
  | zero => exact fun _ ↦ P.fromZero_zero_comp_map P' _ _ hg
  | succ n ih =>
    intro hn
    rw [fromZero_succ, fromZero_succ, Category.assoc, P.sequenceStep_comp_map P' _ _ (hδ n hn),
      ← Category.assoc, ih, Category.assoc]

/-- If `Hom(Xₘ₊₁[m + 1], Z) = 0`, a morphism `Yₘ₊₁[m + 1] ⟶ Z` which vanishes on `Yₘ[m]` is zero. -/
theorem eq_zero_of_sequenceStep_comp (P : SequentialPostnikovSystem X d) {Z : D} {m : ℕ}
    (h : ∀ f : (X (m + 1))⟦((m + 1 : ℕ) : ℤ)⟧ ⟶ Z, f = 0)
    {f : (P.obj (m + 1))⟦((m + 1 : ℕ) : ℤ)⟧ ⟶ Z} (hf : P.sequenceStep m ≫ f = 0) : f = 0 := by
  let a := shiftFunctorAdd' D 1 (m : ℤ) ((m + 1 : ℕ) : ℤ) (by lia)
  let e : (Z⟦(-m : ℤ)⟧)⟦(m : ℤ)⟧ ≅ Z := (shiftFunctorCompIsoId D (-m : ℤ) m (by lia)).app Z
  obtain ⟨φ, hφ⟩ := (shiftFunctor D (m : ℤ)).map_surjective (a.inv.app (P.obj (m + 1)) ≫ f ≫ e.inv)
  have hδ : P.δ m ≫ φ = 0 := by
    refine (shiftFunctor D (m : ℤ)).map_injective ?_
    rw [Functor.map_comp, hφ, Functor.map_zero, ← Category.assoc, ← Category.assoc]
    exact (congrArg (· ≫ e.inv) hf).trans zero_comp
  obtain ⟨g, hg⟩ : ∃ g : (X (m + 1))⟦(1 : ℤ)⟧ ⟶ Z⟦(-m : ℤ)⟧, φ = (-(P.π (m + 1))⟦(1 : ℤ)⟧') ≫ g :=
    Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (P.distinguished m)) φ hδ
  have hg₀ : g = 0 := by
    refine (shiftFunctor D (m : ℤ)).map_injective ?_
    refine (cancel_epi (a.hom.app (X (m + 1)))).1 ((cancel_mono e.hom).1 ?_)
    exact (h _).trans (by simp)
  rw [hg, hg₀, comp_zero, Functor.map_zero] at hφ
  rw [← cancel_epi (a.inv.app (P.obj (m + 1))), ← cancel_mono e.inv, comp_zero, zero_comp,
    Category.assoc]
  exact hφ.symm

/-- **Morphisms from the stages of a Postnikov system are determined by their restriction to `X₀`.**
If `Hom(Xₙ[n], Z) = 0` for `1 ≤ n ≤ m`, two morphisms `Yₘ[m] ⟶ Z` which agree after composition with
`X₀ ⟶ Yₘ[m]` are equal. -/
theorem hom_ext_fromZero (P : SequentialPostnikovSystem X d) (Z : D) (m : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ f : (X n)⟦(n : ℤ)⟧ ⟶ Z, f = 0)
    {f g : (P.obj m)⟦(m : ℤ)⟧ ⟶ Z} (hfg : P.fromZero m ≫ f = P.fromZero m ≫ g) : f = g := by
  induction m with
  | zero =>
    have : IsIso (P.fromZero 0) := by unfold fromZero; infer_instance
    exact (cancel_epi (P.fromZero 0)).1 hfg
  | succ m ih =>
    have h₁ : P.sequenceStep m ≫ f = P.sequenceStep m ≫ g :=
      ih (fun n hn hnm ↦ h n hn (Nat.le_succ_of_le hnm)) (by
        rw [← Category.assoc, ← Category.assoc]
        exact hfg)
    refine sub_eq_zero.1 (P.eq_zero_of_sequenceStep_comp (h (m + 1) (by lia) le_rfl) ?_)
    rw [Preadditive.comp_sub, h₁, sub_self]

end Comparison

section Map

variable {C₁ C₂ D : Type*} [Category C₁] [HasZeroObject C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  [∀ t : ℤ, (shiftFunctor C₁ t).Additive] [Pretriangulated C₁]
  [Category C₂] [HasZeroObject C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  [∀ t : ℤ, (shiftFunctor C₂ t).Additive] [Pretriangulated C₂]
  [Category D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]

/-- The image under a triangulated functor `Φ` of the map `X₀ ⟶ Yₙ[n]` of a system is the
corresponding map of the image system. -/
theorem map_fromZero {X : ℕ → C₁} {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d)
    (Φ : C₁ ⥤ D) [Φ.CommShift ℤ] [Φ.IsTriangulated] (n : ℕ) :
    Φ.map (P.fromZero n) ≫ (Φ.commShiftIso (n : ℤ)).hom.app (P.obj n) = (P.map Φ).fromZero n := by
  induction n with
  | zero =>
    have h : Φ.map ((shiftFunctorZero C₁ ℤ).inv.app (P.obj 0)) ≫
        (Φ.commShiftIso (0 : ℤ)).hom.app (P.obj 0) =
          (shiftFunctorZero D ℤ).inv.app (Φ.obj (P.obj 0)) := by
      simp [Functor.commShiftIso_zero]
    have h' : Φ.map (inv (P.π 0)) = inv (Φ.map (P.π 0)) := Φ.map_inv _
    exact (congrArg (· ≫ _) (Φ.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h).trans (congrArg (· ≫ _) h')))
  | succ n ih =>
    have h : Φ.map (P.sequenceStep n) ≫
        (Φ.commShiftIso ((n + 1 : ℕ) : ℤ)).hom.app (P.obj (n + 1)) =
          (Φ.commShiftIso (n : ℤ)).hom.app (P.obj n) ≫ (P.map Φ).sequenceStep n := by
      have := (P.sequenceMapIso Φ).hom.naturality (homOfLE n.le_succ)
      rw [Functor.comp_map, sequence_map_succ, sequence_map_succ] at this
      exact this
    rw [fromZero_succ, fromZero_succ, Φ.map_comp, Category.assoc, h, ← ih]
    exact (Category.assoc _ _ _).symm

/-- If `Hom(Φ(Xₙ)[n], Z) = 0` for `1 ≤ n ≤ m`, morphisms `Φ(Yₘ[m]) ⟶ Z` are determined by their
restriction to `Φ(X₀)`. -/
theorem hom_ext_map_fromZero {X : ℕ → C₁} {d : ∀ n, X (n + 1) ⟶ X n}
    (P : SequentialPostnikovSystem X d) (Φ : C₁ ⥤ D) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] (Z : D) (m : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ f : (Φ.obj (X n))⟦(n : ℤ)⟧ ⟶ Z, f = 0)
    {f g : Φ.obj ((P.obj m)⟦(m : ℤ)⟧) ⟶ Z}
    (hfg : Φ.map (P.fromZero m) ≫ f = Φ.map (P.fromZero m) ≫ g) : f = g := by
  let e := (Φ.commShiftIso (m : ℤ)).app (P.obj m)
  refine (cancel_epi e.inv).1 ((P.map Φ).hom_ext_fromZero Z m h ?_)
  rw [← map_fromZero]
  have he (x : Φ.obj ((P.obj m)⟦(m : ℤ)⟧) ⟶ Z) :
      (Φ.map (P.fromZero m) ≫ e.hom) ≫ e.inv ≫ x = Φ.map (P.fromZero m) ≫ x := by simp
  exact (he f).trans (hfg.trans (he g).symm)

private theorem comp_iso_trans_eq {C : Type*} [Category C] {A B B' A' E E' : C} (p : A ⟶ B)
    (a : B ≅ B') (γ : B' ≅ E') (b : E ≅ E') (e : A ⟶ A') (q : A' ⟶ E)
    (h : (p ≫ a.hom) ≫ γ.hom = e ≫ q ≫ b.hom) : p ≫ (a ≪≫ γ ≪≫ b.symm).hom = e ≫ q := by
  rw [← cancel_mono b.hom]
  simpa using h

/-- **Comparison of the images of two Postnikov systems.** Let `Φ` and `Ψ` be triangulated functors
to the same category. Isomorphisms `eₙ : Φ(Xₙ) ≅ Ψ(X'ₙ)` for `n ≤ m`, compatible with the
differentials, extend to an isomorphism `Φ(Yₘ[m]) ≅ Ψ(Y'ₘ[m])` compatible with the maps from
`Φ(X₀) ≅ Ψ(X'₀)`, as soon as `Hom(Φ(Xᵢ)[t], Ψ(X'ⱼ)) = 0` for `t > 0` and `i, j ≤ m`. -/
theorem exists_iso_map_fromZero {X : ℕ → C₁} {d : ∀ n, X (n + 1) ⟶ X n} {X' : ℕ → C₂}
    {d' : ∀ n, X' (n + 1) ⟶ X' n} (P : SequentialPostnikovSystem X d)
    (Q : SequentialPostnikovSystem X' d') (Φ : C₁ ⥤ D) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] (Ψ : C₂ ⥤ D) [Ψ.CommShift ℤ] [Ψ.IsTriangulated] (m : ℕ)
    (e : ∀ n, n ≤ m → (Φ.obj (X n) ≅ Ψ.obj (X' n)))
    (he : ∀ n (hn : n + 1 ≤ m),
      Φ.map (d n) ≫ (e n (Nat.le_of_succ_le hn)).hom = (e (n + 1) hn).hom ≫ Ψ.map (d' n))
    (h : ∀ i j : ℕ, i ≤ m → j ≤ m → ∀ t : ℤ, 0 < t →
      ∀ f : (Φ.obj (X i))⟦t⟧ ⟶ Ψ.obj (X' j), f = 0) :
    ∃ γ : Φ.obj ((P.obj m)⟦(m : ℤ)⟧) ≅ Ψ.obj ((Q.obj m)⟦(m : ℤ)⟧),
      Φ.map (P.fromZero m) ≫ γ.hom = (e 0 m.zero_le).hom ≫ Ψ.map (Q.fromZero m) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : (Φ.obj (P.obj m))⟦(m : ℤ)⟧ ≅ (Ψ.obj (Q.obj m))⟦(m : ℤ)⟧,
      (P.map Φ).fromZero m ≫ γ.hom = (e 0 m.zero_le).hom ≫ (Q.map Ψ).fromZero m :=
    (P.map Φ).exists_iso_fromZero (Q.map Ψ) m e he h
  rw [← map_fromZero, ← map_fromZero] at hγ
  exact ⟨(Φ.commShiftIso (m : ℤ)).app (P.obj m) ≪≫ γ ≪≫
    ((Ψ.commShiftIso (m : ℤ)).app (Q.obj m)).symm, comp_iso_trans_eq _ _ _
      ((Ψ.commShiftIso (m : ℤ)).app (Q.obj m)) _ _ hγ⟩

end Map

end CategoryTheory.Triangulated.SequentialPostnikovSystem

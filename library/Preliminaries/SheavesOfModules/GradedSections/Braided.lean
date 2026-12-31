/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSections/Braided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.GradedSections.Monoidal
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Commutativity of the graded ring of sections

## Main definitions

* `DCAG.GradedSections.powCongr`: Transport of a tensor power along an equality of exponents.
* `DCAG.GradedSections.powAdd`: the addition morphism on tensor powers, `L ^⊗ n ⊗ L ^⊗ m ⟶ L ^⊗ (n +
  m)`, by recursion on `m`.
* `DCAG.GradedSections.powSwap`: the structural crossing morphism `L ⊗ L ^⊗ m ⟶ L ^⊗ m ⊗ L`, by
  recursion on `m` from associators and unitors only.
* `DCAG.GradedSections.HasTrivialSelfBraiding`: an object whose self-braiding is trivial.

## Main results

* `DCAG.GradedSections.coherence_rightUnitor`: the right unitor of the monoidal unit is its left
  unitor.
* `DCAG.GradedSections.coherence_leftUnitor`: the left unitor of a tensor product, read as a
  coherence identity.
* `DCAG.GradedSections.coherence_rightUnitor_swap`: the base case of `powAdd_succ_left`, in free
  objects.
* `DCAG.GradedSections.coherence_powSwap_step`: the inductive step of `powAdd_succ_left`, in free
  objects and arbitrary morphisms.
* `DCAG.GradedSections.coherence_leftUnitor_mulMap`: the base case of `mulMap_eq`, in free objects
  and an arbitrary morphism.
* `DCAG.GradedSections.coherence_mulMap_step`: the inductive step of `mulMap_eq`, in free objects
  and arbitrary morphisms.
* `DCAG.GradedSections.braiding_tensorUnit_self`: the braiding of the monoidal unit with itself is
  the identity.
* `DCAG.GradedSections.powCongr_rfl`: Transport along `n = n` is the identity.
* `DCAG.GradedSections.powCongr_whiskerRight`: Whiskering the transport along `n = m` on the right
  by `L` is the transport along `n + 1 = m + 1`.
* `DCAG.GradedSections.powCongr_trans`: Transports along `n = m` and `m = k` compose to the
  transport along `n = k`.
* `DCAG.GradedSections.powAdd_zero`: in degree `m = 0`, the addition morphism is the right unitor.
* `DCAG.GradedSections.powAdd_succ`: the addition morphism in degree `m + 1` is the inverse
  associator followed by the addition morphism in degree `m` whiskered on the right by `L`.
* `DCAG.GradedSections.powSwap_zero`: in degree `0`, the structural crossing morphism is `(ρ_ L).hom
  ≫ (λ_ L).inv`.
* `DCAG.GradedSections.powSwap_succ`: the structural crossing morphism in degree `m + 1` is the
  inverse associator followed by the structural crossing morphism in degree `m` whiskered on the
  right by `L`.
* `DCAG.GradedSections.powAdd_zero_left`: Adding on the left in degree `0` is the left unitor.
* `DCAG.GradedSections.powAdd_succ_left`: the left-successor formula for the addition morphism.
* `DCAG.GradedSections.braiding_eq_powSwap`: Under a trivial self-braiding, the braiding of `L` past
  a power of `L` is structural.
* `DCAG.GradedSections.braiding_comp_powAdd`: Braiding two powers and then adding is adding and then
  reindexing.
* `DCAG.GradedSections.mulMap_eq`: the bridge to `powAdd`.
* `DCAG.GradedSections.mul_eq`: the product of two sections, written through `powAdd`.
* `DCAG.GradedSections.mul_comm'`: the product of sections is commutative, up to the transport that
  the grading forces.
* `DCAG.GradedSections.instGCommRing`: the section ring of `L` is commutative.
* `DCAG.GradedSections.instCommRing`: `Γ_*(X, L)` is a commutative ring.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory DCAG.TensorPowers
open CategoryTheory.MonoidalCategory (tensorPow)

open scoped DirectSum

namespace DCAG.GradedSections

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Coherence

/-- The right unitor of the monoidal unit is its left unitor. -/
theorem coherence_rightUnitor : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by monoidal

/-- The left unitor of a tensor product, read as a coherence identity. -/
theorem coherence_leftUnitor (Y Z : C) :
    (α_ (𝟙_ C) Y Z).inv ≫ ((λ_ Y).hom ▷ Z) = (λ_ (Y ⊗ Z)).hom := by monoidal

/-- The base case of `powAdd_succ_left`, in free objects. -/
theorem coherence_rightUnitor_swap (X Y : C) :
    (ρ_ (X ⊗ Y)).hom = (α_ X Y (𝟙_ C)).hom ≫ (X ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv)) ≫
      (α_ X (𝟙_ C) Y).inv ≫ ((ρ_ X).hom ▷ Y) ≫ 𝟙 (X ⊗ Y) := by monoidal

/-- The inductive step of `powAdd_succ_left`, in free objects and arbitrary morphisms. -/
theorem coherence_powSwap_step {A L W V U : C} (w : L ⊗ W ⟶ W ⊗ L) (p : A ⊗ W ⟶ V)
    (q : V ⊗ L ⟶ U) :
    (α_ (A ⊗ L) W L).inv ≫ ((α_ A L W).hom ≫ (A ◁ w) ≫ (α_ A W L).inv ≫ (p ▷ L) ≫ q) ▷ L =
      (α_ A L (W ⊗ L)).hom ≫ (A ◁ ((α_ L W L).inv ≫ (w ▷ L))) ≫ (α_ A (W ⊗ L) L).inv ≫
        (((α_ A W L).inv ≫ (p ▷ L)) ▷ L) ≫ (q ▷ L) := by monoidal

/-- The base case of `mulMap_eq`, in free objects and an arbitrary morphism. -/
theorem coherence_leftUnitor_mulMap {X : C} (s : 𝟙_ C ⟶ X) :
    (λ_ (𝟙_ C)).inv ≫ (s ▷ 𝟙_ C) ≫ (ρ_ X).hom = s := by monoidal

/-- The inductive step of `mulMap_eq`, in free objects and arbitrary morphisms. -/
theorem coherence_mulMap_step {X Y Z W : C} (s : 𝟙_ C ⟶ X) (q : (X ⊗ Y) ⊗ Z ⟶ W) :
    ((λ_ Y).inv ▷ Z) ≫ ((s ▷ Y) ▷ Z) ≫ q =
      (λ_ (Y ⊗ Z)).inv ≫ (s ▷ (Y ⊗ Z)) ≫ (α_ X Y Z).inv ≫ q := by monoidal

/-- The braiding of the monoidal unit with itself is the identity. -/
theorem braiding_tensorUnit_self [BraidedCategory C] :
    (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  rw [braiding_tensorUnit_left, ← coherence_rightUnitor, Iso.hom_inv_id]

end Coherence

section Add

attribute [local implicit_reducible] tensorPow

/-- Transport of a tensor power along an equality of exponents. -/
abbrev powCongr (L : C) {n m : ℕ} (h : n = m) : tensorPow L n ⟶ tensorPow L m :=
  eqToHom (congrArg (tensorPow L) h)

/-- Transport along `n = n` is the identity. -/
@[simp]
theorem powCongr_rfl (L : C) {n : ℕ} (h : n = n) : powCongr L h = 𝟙 _ := rfl

/-- Whiskering the transport along `n = m` on the right by `L` is the transport along `n + 1 = m +
1`. -/
theorem powCongr_whiskerRight (L : C) {n m : ℕ} (h : n = m) (h' : n + 1 = m + 1) :
    powCongr L h ▷ L = powCongr L h' := eqToHom_whiskerRight _ L

/-- Transports along `n = m` and `m = k` compose to the transport along `n = k`. -/
theorem powCongr_trans (L : C) {n m k : ℕ} (h : n = m) (h' : m = k) (h'' : n = k) :
    powCongr L h ≫ powCongr L h' = powCongr L h'' := eqToHom_trans _ _

/-- The addition morphism on tensor powers, `L ^⊗ n ⊗ L ^⊗ m ⟶ L ^⊗ (n + m)`, by recursion on `m`.
-/
def powAdd (L : C) : (n m : ℕ) → (tensorPow L n ⊗ tensorPow L m ⟶ tensorPow L (n + m))
  | _, 0 => (ρ_ _).hom
  | n, m + 1 => (α_ _ _ _).inv ≫ (powAdd L n m ▷ L)

/-- In degree `m = 0`, the addition morphism is the right unitor. -/
theorem powAdd_zero (L : C) (n : ℕ) : powAdd L n 0 = (ρ_ (tensorPow L n)).hom := rfl

/-- The addition morphism in degree `m + 1` is the inverse associator followed by the addition
morphism in degree `m` whiskered on the right by `L`. -/
theorem powAdd_succ (L : C) (n m : ℕ) :
    powAdd L n (m + 1) =
      (α_ (tensorPow L n) (tensorPow L m) L).inv ≫ (powAdd L n m ▷ L) := rfl

/-- The structural crossing morphism `L ⊗ L ^⊗ m ⟶ L ^⊗ m ⊗ L`, by recursion on `m` from associators
and unitors only. -/
def powSwap (L : C) : (m : ℕ) → (L ⊗ tensorPow L m ⟶ tensorPow L m ⊗ L)
  | 0 => (ρ_ L).hom ≫ (λ_ L).inv
  | m + 1 => (α_ _ _ _).inv ≫ (powSwap L m ▷ L)

/-- In degree `0`, the structural crossing morphism is `(ρ_ L).hom ≫ (λ_ L).inv`. -/
theorem powSwap_zero (L : C) : powSwap L 0 = (ρ_ L).hom ≫ (λ_ L).inv := rfl

/-- The structural crossing morphism in degree `m + 1` is the inverse associator followed by the
structural crossing morphism in degree `m` whiskered on the right by `L`. -/
theorem powSwap_succ (L : C) (m : ℕ) :
    powSwap L (m + 1) = (α_ L (tensorPow L m) L).inv ≫ (powSwap L m ▷ L) := rfl

/-- Adding on the left in degree `0` is the left unitor. -/
theorem powAdd_zero_left (L : C) (m : ℕ) :
    powAdd L 0 m ≫ powCongr L (Nat.zero_add m) = (λ_ (tensorPow L m)).hom := by
  induction m with
  | zero =>
    rw [powAdd_zero, powCongr_rfl, Category.comp_id]
    exact coherence_rightUnitor
  | succ m ih =>
    rw [powAdd_succ, ← powCongr_whiskerRight L (Nat.zero_add m), Category.assoc,
      ← comp_whiskerRight, ih]
    exact coherence_leftUnitor _ _

/-- The left-successor formula for the addition morphism. -/
theorem powAdd_succ_left (L : C) (n : ℕ) : ∀ m : ℕ,
    powAdd L (n + 1) m =
      (α_ (tensorPow L n) L (tensorPow L m)).hom ≫ (tensorPow L n ◁ powSwap L m) ≫
        (α_ (tensorPow L n) (tensorPow L m) L).inv ≫ (powAdd L n m ▷ L) ≫
          powCongr L (Nat.succ_add n m).symm
  | 0 => by
      rw [powAdd_zero, powAdd_zero, powSwap_zero, powCongr_rfl]
      exact coherence_rightUnitor_swap _ _
  | m + 1 => by
      rw [powAdd_succ L (n + 1) m, powAdd_succ_left L n m, powSwap_succ, powAdd_succ L n m,
        ← powCongr_whiskerRight L (Nat.succ_add n m).symm]
      exact coherence_powSwap_step (powSwap L m) (powAdd L n m)
        (powCongr L (Nat.succ_add n m).symm)

end Add

section Braided

variable [BraidedCategory C]

/-- An object whose self-braiding is trivial. -/
class HasTrivialSelfBraiding (L : C) : Prop where
  /-- The self-braiding is the identity. -/
  braiding_self : (β_ L L).hom = 𝟙 (L ⊗ L)

section

attribute [local implicit_reducible] tensorPow

variable (L : C)

/-- Under a trivial self-braiding, the braiding of `L` past a power of `L` is structural. -/
theorem braiding_eq_powSwap [HasTrivialSelfBraiding L] : ∀ m : ℕ,
    (β_ L (tensorPow L m)).hom = powSwap L m
  | 0 => by
      rw [powSwap_zero, Iso.eq_comp_inv]
      exact braiding_leftUnitor L
  | m + 1 => by
      have h := hexagon_forward L (tensorPow L m) L
      rw [HasTrivialSelfBraiding.braiding_self, whiskerLeft_id, Category.comp_id,
        ← Category.assoc] at h
      have h' : (α_ L (tensorPow L m) L).hom ≫ (β_ L (tensorPow L (m + 1))).hom =
          (β_ L (tensorPow L m)).hom ▷ L := (cancel_mono _).mp h
      rw [powSwap_succ, ← braiding_eq_powSwap m, ← h', Iso.inv_hom_id_assoc]

/-- Braiding two powers and then adding is adding and then reindexing. -/
theorem braiding_comp_powAdd [HasTrivialSelfBraiding L] : ∀ (n m : ℕ),
    (β_ (tensorPow L n) (tensorPow L m)).hom ≫ powAdd L m n =
      powAdd L n m ≫ powCongr L (Nat.add_comm n m)
  | 0, m => by
      rw [powAdd_zero]
      exact (braiding_rightUnitor (tensorPow L m)).trans (powAdd_zero_left L m).symm
  | n + 1, m => by
      have hex : (β_ (tensorPow L (n + 1)) (tensorPow L m)).hom ≫
            (α_ (tensorPow L m) (tensorPow L n) L).inv =
          (α_ (tensorPow L n) L (tensorPow L m)).hom ≫
            ((tensorPow L n ◁ (β_ L (tensorPow L m)).hom) ≫
              (α_ (tensorPow L n) (tensorPow L m) L).inv ≫
                ((β_ (tensorPow L n) (tensorPow L m)).hom ▷ L)) :=
        (Iso.inv_comp_eq _).mp (hexagon_reverse (tensorPow L n) L (tensorPow L m))
      have key : ((β_ (tensorPow L n) (tensorPow L m)).hom ▷ L) ≫ (powAdd L m n ▷ L) =
          (powAdd L n m ▷ L) ≫ powCongr L (Nat.succ_add n m).symm ≫
            powCongr L (Nat.add_comm (n + 1) m) := by
        rw [← comp_whiskerRight, braiding_comp_powAdd n m, comp_whiskerRight,
          powCongr_whiskerRight L (Nat.add_comm n m) (congrArg (· + 1) (Nat.add_comm n m)),
          powCongr_trans]
      rw [powAdd_succ L m n, ← Category.assoc, hex, powAdd_succ_left L n m,
        braiding_eq_powSwap L m]
      simp only [Category.assoc]
      rw [key]

end

end Braided

section CommRing

attribute [local implicit_reducible] tensorPow

variable {L : C}

/-- The bridge to `powAdd`. -/
theorem mulMap_eq {n : ℕ} (s : powSections L n) : ∀ m : ℕ,
    mulMap s m = (λ_ (tensorPow L m)).inv ≫ (s ▷ tensorPow L m) ≫ powAdd L n m
  | 0 => by
      rw [mulMap_zero, powAdd_zero]
      exact (coherence_leftUnitor_mulMap s).symm
  | m + 1 => by
      rw [mulMap_succ, mulMap_eq s m, powAdd_succ, comp_whiskerRight, comp_whiskerRight]
      exact coherence_mulMap_step s (powAdd L n m ▷ L)

/-- The product of two sections, written through `powAdd`. -/
theorem mul_eq {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    mul s t = (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t) ≫ powAdd L n m := by
  rw [mul_def, mulMap_eq s m, ← Category.assoc, leftUnitor_inv_naturality t, tensorHom_def' s t]
  simp only [Category.assoc]

variable [BraidedCategory C] [HasTrivialSelfBraiding L]

/-- The product of sections is commutative, up to the transport that the grading forces. -/
theorem mul_comm' {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    mul s t ≫ powCongr L (Nat.add_comm n m) = mul t s := by
  have hts : (t ⊗ₘ s) = (s ⊗ₘ t) ≫ (β_ (tensorPow L n) (tensorPow L m)).hom := by
    rw [braiding_naturality s t, braiding_tensorUnit_self, Category.id_comp]
  rw [mul_eq s t, mul_eq t s, hts]
  simp only [Category.assoc]
  rw [braiding_comp_powAdd L n m]

variable [Preadditive C] [(tensorRight L).Additive]

/-- The section ring of `L` is commutative. -/
noncomputable instance instGCommRing : DirectSum.GCommRing (powSections L) where
  mul_comm a b := by
    obtain ⟨n, s⟩ := a; obtain ⟨m, t⟩ := b
    change (⟨n + m, mul s t⟩ : GradedMonoid (powSections L)) = ⟨m + n, mul t s⟩
    refine (mk_eq (Nat.add_comm n m) _).trans ?_
    congr 1
    exact mul_comm' s t

/-- `Γ_*(X, L)` is a commutative ring. -/
noncomputable instance instCommRing : CommRing (sectionRing L) := inferInstance

end CommRing

end DCAG.GradedSections

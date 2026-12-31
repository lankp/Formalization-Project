/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCommutativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import Preliminaries.Tags.StacksAttribute

/-!
# Commutativity of the canonical multiplication on the integer tensor powers

## Main definitions

* `DCAG.MonoidalCategory.mulSwap`: the canonical swap of two tensor powers: the composite `L^{⊗ n} ⊗
  L^{⊗ m} ≅ L^{⊗ p} ≅ L^{⊗ m} ⊗ L^{⊗ n}` of the canonical multiplication in one order with the
  inverse of the canonical multiplication in the other.
* `DCAG.MonoidalCategory.powReindex`: Reindexing a tensor power along an equality of exponents.
* `DCAG.MonoidalCategory.powOf`: the `n`th tensor power computed from a right-tensor functor
  presented abstractly.
* `DCAG.MonoidalCategory.powReindexOf`: Reindexing abstract tensor powers along an equality of
  exponents.
* `DCAG.MonoidalCategory.powSuccIsoOf`: the successor comparison for abstract tensor powers: the
  comparison of `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower`, whose source
  is written using `F` rather than the tensor product.
* `DCAG.MonoidalCategory.PowCoherence`: the coherence of the multiplication of tensor powers
  computed from a functor `F` that tensors on the right.
* `DCAG.SheafOfModules.TensorPower.TensorPowerCoherence`: the canonical coherent structure carried
  by the integer tensor powers of an invertible sheaf of modules.

## Main results

* `DCAG.MonoidalCategory.mulSwap_symm`: the canonical swaps in the two orders are mutually inverse.
* `DCAG.MonoidalCategory.mulSwap_hom_comp`: Composing the forward map of `mulSwap L n m p h` with
  `(mul L m n p h').hom` gives `(mul L n m p h).hom`.
* `DCAG.MonoidalCategory.mulSwap_self`: in equal degrees the canonical swap is the identity, because
  it is the composite of one and the same multiplication isomorphism with its own inverse.
* `DCAG.MonoidalCategory.mul_reindex`: Reindexing the target of the canonical multiplication is
  absorbed by the exponent target.
* `DCAG.MonoidalCategory.isEquivalence_tensorRight_pow`: tensoring on the right by a tensor power is
  an autoequivalence: it is isomorphic, by `powFunctorIso`, to the corresponding power of the
  autoequivalence `- ⊗ L`.
* `DCAG.MonoidalCategory.mulSwap_hexagon`: the canonical swap satisfies the forward hexagon
  identity.
* `DCAG.MonoidalCategory.whiskerLeft_pow_injective`: Left whiskering by a tensor power is injective
  on morphisms: tensoring by a tensor power is an autoequivalence, hence faithful, and the braiding
  turns left whiskering into right whiskering.
* `DCAG.MonoidalCategory.braiding_hexagon`: the forward hexagon identity for the symmetry
  constraint, conjugated by the canonical multiplication so that it has exactly the shape of
  `mulSwap_hexagon`.
* `DCAG.MonoidalCategory.braiding_eq_mulSwap_add`: the commutativity normalisation is additive in
  its second exponent.
* `DCAG.MonoidalCategory.braiding_eq_mulSwap_cancel`: the cancellation form of
  `braiding_eq_mulSwap_add`, which carries the induction into the negative exponents: the
  normalisation in the degrees `(n, m)` and `(n, m + k)` gives it in the degree `(n, k)`.
* `DCAG.MonoidalCategory.braiding_eq_mulSwap_zero`: the commutativity of the multiplication in the
  degrees `(n, 0)`.
* `DCAG.MonoidalCategory.braiding_eq_mulSwap_of_one`: the row induction.
* `DCAG.MonoidalCategory.braiding_eq_mulSwap_symm`: the commutativity normalisation is symmetric in
  its two exponents: the symmetry constraint and the canonical swap are both reversed by exchanging
  them.
* `DCAG.MonoidalCategory.braiding_eq_mulSwap`: the commutativity of the multiplication of tensor
  powers in every pair of degrees.
* `DCAG.MonoidalCategory.mul_comm`: Commutativity of the canonical multiplication on the integer
  tensor powers, against the symmetry constraint of the monoidal category.
* `DCAG.MonoidalCategory.nonempty_powCoherence`: the coherence holds for a functor equal to right
  tensoring by `L` with `τ` the first-power identification.
* `DCAG.SheafOfModules.TensorPower.braiding_symmetry`: the symmetry constraint of the tensor product
  sheaf is a symmetry: this is `DCAG.SheafOfModules.tensorSheafBraiding_trans_self`, read through
  `DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding`.
* `DCAG.SheafOfModules.TensorPower.braiding_pow_one_self_eq_id`: the symmetry constraint on `L^{⊗ 1}
  ⊗ L^{⊗ 1}` is the identity.
* `DCAG.SheafOfModules.TensorPower.tensorSheafMapIso_refl_right`: the tensor product sheaf of an
  isomorphism with an identity is right whiskering.
* `DCAG.SheafOfModules.TensorPower.tensorSheafMapIso_refl_left`: the tensor product sheaf of an
  identity with an isomorphism is left whiskering.
* `DCAG.SheafOfModules.TensorPower.tensorPowerOneIso_eq_powOneIso`: the identification of the first
  tensor power with `L` is the left unit constraint of the tensor product sheaf, hence the left
  unitor of the monoidal structure.
* `DCAG.SheafOfModules.TensorPower.powReindexOf_eq_tensorPowerReindex`: the abstract reindexing of
  `DCAG.MonoidalCategory.powReindexOf` is the reindexing of tensor powers.
* `DCAG.SheafOfModules.TensorPower.tensorPowerCoherence_exists`: the integer tensor powers of an
  invertible sheaf of modules have a multiplication that is unital, associative and commutative, is
  natural in the exponents, and in the degrees `(n, 1)` is the successor isomorphism.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

section Swap

variable (L : D) [(CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence]

/-- The canonical swap of two tensor powers: the composite `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ p} ≅ L^{⊗ m} ⊗
L^{⊗ n}` of the canonical multiplication in one order with the inverse of the canonical
multiplication in the other. -/
noncomputable def mulSwap (n m p : ℤ) (h : n + m = p) :
    pow L n ⊗ pow L m ≅ pow L m ⊗ pow L n :=
  mul L n m p h ≪≫ (mul L m n p (by lia)).symm

/-- The forward map of `mulSwap L n m p h` is the multiplication `(mul L n m p h).hom` followed by
the inverse of `mul L m n p h'`, for any proof `h'` of `m + n = p`. -/
theorem mulSwap_hom (n m p : ℤ) (h : n + m = p) (h' : m + n = p) :
    (mulSwap L n m p h).hom = (mul L n m p h).hom ≫ (mul L m n p h').inv := rfl

/-- The canonical swaps in the two orders are mutually inverse. -/
theorem mulSwap_symm (n m p : ℤ) (h : n + m = p) (h' : m + n = p) :
    (mulSwap L m n p h').hom = (mulSwap L n m p h).inv := rfl

/-- Composing the forward map of `mulSwap L n m p h` with `(mul L m n p h').hom` gives `(mul L n m p
h).hom`. -/
theorem mulSwap_hom_comp (n m p : ℤ) (h : n + m = p) (h' : m + n = p) :
    (mulSwap L n m p h).hom ≫ (mul L m n p h').hom = (mul L n m p h).hom := by
  rw [mulSwap_hom L n m p h h', Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In equal degrees the canonical swap is the identity, because it is the composite of one and the
same multiplication isomorphism with its own inverse. -/
theorem mulSwap_self (n p : ℤ) (h : n + n = p) : (mulSwap L n n p h).hom = 𝟙 _ :=
  (mul L n n p h).hom_inv_id

/-- Reindexing a tensor power along an equality of exponents. -/
noncomputable def powReindex {n m : ℤ} (h : n = m) : pow L n ≅ pow L m :=
  eqToIso (congrArg (pow L) h)

/-- Reindexing the target of the canonical multiplication is absorbed by the exponent target. -/
theorem mul_reindex (n m p p' : ℤ) (h : n + m = p) (h' : p = p') (h'' : n + m = p') :
    mul L n m p h ≪≫ powReindex L h' = mul L n m p' h'' := by
  subst h'
  exact Iso.trans_refl _

/-- Tensoring on the right by a tensor power is an autoequivalence: it is isomorphic, by
`powFunctorIso`, to the corresponding power of the autoequivalence `- ⊗ L`. -/
theorem isEquivalence_tensorRight_pow (m : ℤ) :
    (CategoryTheory.MonoidalCategory.tensorRight (pow L m)).IsEquivalence :=
  Functor.isEquivalence_of_iso (powFunctorIso L m)

/-- The canonical swap satisfies the forward hexagon identity. -/
theorem mulSwap_hexagon (n m k p q t s : ℤ)
    (h₁ : n + m = p) (hq : n + k = q) (h₂ : m + k = t) (hs : n + t = s) :
    (pow L n ◁ (mul L m k t h₂).hom) ≫ (mulSwap L n t s hs).hom =
      (α_ (pow L n) (pow L m) (pow L k)).inv ≫ ((mulSwap L n m p h₁).hom ▷ pow L k) ≫
        (α_ (pow L m) (pow L n) (pow L k)).hom ≫
          (pow L m ◁ (mulSwap L n k q hq).hom) ≫
            (α_ (pow L m) (pow L k) (pow L n)).inv ≫ ((mul L m k t h₂).hom ▷ pow L n) := by
  have hpk : p + k = s := by lia
  have htn : t + n = s := by lia
  have hmn : m + n = p := by lia
  have hkn : k + n = q := by lia
  have A2 : ((mul L m n p hmn).hom ▷ pow L k) ≫ (mul L p k s hpk).hom =
      (α_ (pow L m) (pow L n) (pow L k)).hom ≫ (pow L m ◁ (mul L n k q hq).hom) ≫
        (mul L m q s (by lia)).hom := mul_assoc L m n k p q s hmn hq hpk
  rw [← cancel_mono (mul L t n s htn).hom]
  simp only [Category.assoc]
  rw [mulSwap_hom_comp L n t s hs htn, mul_assoc L m k n t q s h₂ hkn htn, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, mulSwap_hom_comp L n k q hq hkn, ← A2, ← comp_whiskerRight_assoc,
    mulSwap_hom_comp L n m p h₁ hmn, mul_assoc L n m k p t s h₁ h₂ hpk, Iso.inv_hom_id_assoc]

end Swap

section Braided

variable [BraidedCategory D] (L : D)
  [(CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence]

/-- Left whiskering by a tensor power is injective on morphisms: tensoring by a tensor power is an
autoequivalence, hence faithful, and the braiding turns left whiskering into right whiskering. -/
theorem whiskerLeft_pow_injective (m : ℤ) {X Y : D} {f g : X ⟶ Y}
    (h : pow L m ◁ f = pow L m ◁ g) : f = g := by
  have := isEquivalence_tensorRight_pow L m
  have h2 : f ▷ pow L m = g ▷ pow L m := by
    rw [← cancel_epi (β_ (pow L m) X).hom,
      ← BraidedCategory.braiding_naturality_right (pow L m) f,
      ← BraidedCategory.braiding_naturality_right (pow L m) g, h]
  exact (CategoryTheory.MonoidalCategory.tensorRight (pow L m)).map_injective h2

/-- The forward hexagon identity for the symmetry constraint, conjugated by the canonical
multiplication so that it has exactly the shape of `mulSwap_hexagon`. -/
theorem braiding_hexagon (n m k t : ℤ) (h₂ : m + k = t) :
    (pow L n ◁ (mul L m k t h₂).hom) ≫ (β_ (pow L n) (pow L t)).hom =
      (α_ (pow L n) (pow L m) (pow L k)).inv ≫ ((β_ (pow L n) (pow L m)).hom ▷ pow L k) ≫
        (α_ (pow L m) (pow L n) (pow L k)).hom ≫
          (pow L m ◁ (β_ (pow L n) (pow L k)).hom) ≫
            (α_ (pow L m) (pow L k) (pow L n)).inv ≫ ((mul L m k t h₂).hom ▷ pow L n) := by
  rw [BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_tensor_right_hom (pow L n) (pow L m) (pow L k)]
  simp only [Category.assoc]

/-- The commutativity normalisation is additive in its second exponent. -/
theorem braiding_eq_mulSwap_add (n m k p q t s : ℤ)
    (h₁ : n + m = p) (hq : n + k = q) (h₂ : m + k = t) (hs : n + t = s)
    (hm : (β_ (pow L n) (pow L m)).hom = (mulSwap L n m p h₁).hom)
    (hk : (β_ (pow L n) (pow L k)).hom = (mulSwap L n k q hq).hom) :
    (β_ (pow L n) (pow L t)).hom = (mulSwap L n t s hs).hom := by
  have e1 := braiding_hexagon L n m k t h₂
  rw [hm, hk, ← mulSwap_hexagon L n m k p q t s h₁ hq h₂ hs] at e1
  exact (cancel_epi (pow L n ◁ (mul L m k t h₂).hom)).mp e1

/-- The cancellation form of `braiding_eq_mulSwap_add`, which carries the induction into the
negative exponents: the normalisation in the degrees `(n, m)` and `(n, m + k)` gives it in the
degree `(n, k)`. -/
theorem braiding_eq_mulSwap_cancel (n m k p q t s : ℤ)
    (h₁ : n + m = p) (hq : n + k = q) (h₂ : m + k = t) (hs : n + t = s)
    (hm : (β_ (pow L n) (pow L m)).hom = (mulSwap L n m p h₁).hom)
    (ht : (β_ (pow L n) (pow L t)).hom = (mulSwap L n t s hs).hom) :
    (β_ (pow L n) (pow L k)).hom = (mulSwap L n k q hq).hom := by
  have e1 := braiding_hexagon L n m k t h₂
  rw [hm, ht, mulSwap_hexagon L n m k p q t s h₁ hq h₂ hs, Iso.cancel_iso_inv_left,
    cancel_epi, Iso.cancel_iso_hom_left, cancel_mono] at e1
  exact (whiskerLeft_pow_injective L m e1).symm

/-- The commutativity of the multiplication in the degrees `(n, 0)`. -/
theorem braiding_eq_mulSwap_zero (n p : ℤ) (h : n + 0 = p) :
    (β_ (pow L n) (pow L 0)).hom = (mulSwap L n 0 p h).hom := by
  have hp : n = p := by lia
  subst hp
  rw [mulSwap_hom L n 0 n h (by lia), mul_zero_right L n h, mul_zero_left L n (by lia)]
  exact braiding_tensorUnit_right (pow L n)

/-- The row induction. -/
theorem braiding_eq_mulSwap_of_one (n : ℤ)
    (h1 : (β_ (pow L n) (pow L 1)).hom = (mulSwap L n 1 (n + 1) rfl).hom) :
    ∀ (m p : ℤ) (h : n + m = p), (β_ (pow L n) (pow L m)).hom = (mulSwap L n m p h).hom := by
  intro m
  induction m using Int.induction_on with
  | zero => exact braiding_eq_mulSwap_zero L n
  | succ i ih =>
    exact fun p h ↦ braiding_eq_mulSwap_add L n (i : ℤ) 1 (n + (i : ℤ)) (n + 1) ((i : ℤ) + 1) p
      rfl rfl rfl h (ih (n + (i : ℤ)) rfl) h1
  | pred i ih =>
    exact fun p h ↦ braiding_eq_mulSwap_cancel L n 1 (-(i : ℤ) - 1) (n + 1) p (-(i : ℤ))
      (n + -(i : ℤ)) rfl h (by lia) rfl h1 (ih (n + -(i : ℤ)) rfl)

/-- The commutativity normalisation is symmetric in its two exponents: the symmetry constraint and
the canonical swap are both reversed by exchanging them. -/
theorem braiding_eq_mulSwap_symm (hsym : ∀ X Y : D, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (n m p : ℤ) (h : n + m = p) (h' : m + n = p)
    (hnm : (β_ (pow L n) (pow L m)).hom = (mulSwap L n m p h).hom) :
    (β_ (pow L m) (pow L n)).hom = (mulSwap L m n p h').hom := by
  rw [Iso.inv_ext' (hsym (pow L n) (pow L m)), mulSwap_symm L n m p h h', Iso.ext hnm]

/-- The commutativity of the multiplication of tensor powers in every pair of degrees. -/
theorem braiding_eq_mulSwap (hsym : ∀ X Y : D, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (hβ : (β_ (pow L 1) (pow L 1)).hom = 𝟙 (pow L 1 ⊗ pow L 1))
    (n m p : ℤ) (h : n + m = p) :
    (β_ (pow L n) (pow L m)).hom = (mulSwap L n m p h).hom :=
  braiding_eq_mulSwap_of_one L n
    (braiding_eq_mulSwap_symm L hsym 1 n (n + 1) (by lia) rfl
      (braiding_eq_mulSwap_of_one L 1 (hβ.trans (mulSwap_self L 1 (1 + 1) rfl).symm)
        n (n + 1) (by lia))) m p h

/-- Commutativity of the canonical multiplication on the integer tensor powers, against the symmetry
constraint of the monoidal category. -/
theorem mul_comm (hsym : ∀ X Y : D, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (hβ : (β_ (pow L 1) (pow L 1)).hom = 𝟙 (pow L 1 ⊗ pow L 1))
    (n m p : ℤ) (h : n + m = p) (h' : m + n = p) :
    mul L n m p h = β_ (pow L n) (pow L m) ≪≫ mul L m n p h' := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, braiding_eq_mulSwap L hsym hβ n m p h]
  exact (mulSwap_hom_comp L n m p h h').symm

/-! ### The coherence for a right-tensor functor

`F` is a functor with `F = tensorRight L`.  For a negative exponent `F ^ n` applies the
quasi-inverse chosen for `F`, so `powOf F n` and `pow L n` are equal but not by unfolding. -/

/-- The `n`th tensor power computed from a right-tensor functor presented abstractly. -/
noncomputable def powOf (F : D ⥤ D) [F.IsEquivalence] (n : ℤ) : D :=
  (F.asEquivalence ^ n).functor.obj (𝟙_ D)

/-- Reindexing abstract tensor powers along an equality of exponents. -/
noncomputable def powReindexOf (F : D ⥤ D) [F.IsEquivalence] {n m : ℤ} (h : n = m) :
    powOf F n ≅ powOf F m :=
  eqToIso (congrArg (powOf F) h)

/-- The successor comparison for abstract tensor powers: the comparison of
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower`, whose source is written using
`F` rather than the tensor product. -/
noncomputable def powSuccIsoOf (F : D ⥤ D) [F.IsEquivalence] (n : ℤ) :
    F.obj (powOf F n) ≅ powOf F (n + 1) :=
  DCAG.Equivalence.powSuccIso F.asEquivalence n (𝟙_ D)

/-- The coherence of the multiplication of tensor powers computed from a functor `F` that tensors on
the right. -/
structure PowCoherence (F : D ⥤ D) [F.IsEquivalence] (τ : ∀ X : D, X ⊗ powOf F 1 ≅ F.obj X) where
  /-- Multiplication of tensor powers adds their exponents. -/
  mulIso (n m : ℤ) : powOf F n ⊗ powOf F m ≅ powOf F (n + m)
  /-- Left multiplication by the zeroth power is the left unit constraint. -/
  mul_zero_left (n : ℤ) :
    mulIso 0 n ≪≫ powReindexOf F (Int.zero_add n) = λ_ (powOf F n)
  /-- Right multiplication by the zeroth power is the right unit constraint. -/
  mul_zero_right (n : ℤ) :
    mulIso n 0 ≪≫ powReindexOf F (Int.add_zero n) = ρ_ (powOf F n)
  /-- Multiplication by the first power is one more iteration of `F`. -/
  mul_one_right (n : ℤ) : mulIso n 1 = τ (powOf F n) ≪≫ powSuccIsoOf F n
  /-- Multiplication respects the associativity constraint. -/
  mul_assoc (n m k : ℤ) :
    whiskerRightIso (mulIso n m) (powOf F k) ≪≫ mulIso (n + m) k =
      α_ (powOf F n) (powOf F m) (powOf F k) ≪≫
        whiskerLeftIso (powOf F n) (mulIso m k) ≪≫ mulIso n (m + k) ≪≫
          powReindexOf F (Int.add_assoc n m k).symm
  /-- Multiplication respects the symmetry constraint. -/
  mul_comm (n m : ℤ) :
    mulIso n m =
      β_ (powOf F n) (powOf F m) ≪≫ mulIso m n ≪≫ powReindexOf F (Int.add_comm m n)

/-- The coherence holds for a functor equal to right tensoring by `L` with `τ` the first-power
identification. -/
theorem nonempty_powCoherence (F : D ⥤ D) [F.IsEquivalence]
    (τ : ∀ X : D, X ⊗ powOf F 1 ≅ F.obj X)
    (hF : F = CategoryTheory.MonoidalCategory.tensorRight L)
    (hτ : HEq τ fun X : D ↦ whiskerLeftIso X (powOneIso L))
    (hsym : ∀ X Y : D, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (hβ : (β_ (pow L 1) (pow L 1)).hom = 𝟙 (pow L 1 ⊗ pow L 1)) :
    Nonempty (PowCoherence F τ) := by
  subst hF
  obtain rfl := eq_of_heq hτ
  refine ⟨{ mulIso := fun n m ↦ mul L n m (n + m) rfl
            mul_zero_left := fun n ↦ ?_
            mul_zero_right := fun n ↦ ?_
            mul_one_right := fun n ↦ ?_
            mul_assoc := fun n m k ↦ ?_
            mul_comm := fun n m ↦ ?_ }⟩
  · exact (mul_reindex L 0 n (0 + n) n rfl (Int.zero_add n) (Int.zero_add n)).trans
      (mul_zero_left L n (Int.zero_add n))
  · exact (mul_reindex L n 0 (n + 0) n rfl (Int.add_zero n) (Int.add_zero n)).trans
      (mul_zero_right L n (Int.add_zero n))
  · change mul L n 1 (n + 1) rfl =
      whiskerLeftIso (pow L n) (powOneIso L) ≪≫
        DCAG.Equivalence.powSuccIso (tensorRightEquiv L) n (𝟙_ D)
    rw [mul_one_right L n (n + 1) rfl, powSuccIso, powSuccFunctorIso]
    exact congrArg (fun z ↦ whiskerLeftIso (pow L n) (powOneIso L) ≪≫ z)
      (DCAG.Equivalence.powSucc_app (tensorRightEquiv L) n (𝟙_ D))
  · change whiskerRightIso (mul L n m (n + m) rfl) (pow L k) ≪≫ mul L (n + m) k (n + m + k) rfl =
      α_ (pow L n) (pow L m) (pow L k) ≪≫ whiskerLeftIso (pow L n) (mul L m k (m + k) rfl) ≪≫
        mul L n (m + k) (n + (m + k)) rfl ≪≫ powReindex L (Int.add_assoc n m k).symm
    rw [mul_reindex L n (m + k) (n + (m + k)) (n + m + k) rfl (Int.add_assoc n m k).symm
      (by lia)]
    exact Iso.ext (mul_assoc L n m k (n + m) (m + k) (n + m + k) rfl rfl rfl)
  · change mul L n m (n + m) rfl =
      β_ (pow L n) (pow L m) ≪≫ mul L m n (m + n) rfl ≪≫ powReindex L (Int.add_comm m n)
    rw [mul_reindex L m n (m + n) (n + m) rfl (Int.add_comm m n) (by lia)]
    exact mul_comm L hsym hβ n m (n + m) rfl (by lia)

end Braided

end DCAG.MonoidalCategory

namespace DCAG.SheafOfModules.TensorPower

open CategoryTheory MonoidalCategory DCAG.MonoidalCategory

section SealedCounit

open DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The counit of `sheafificationForgetAdjunction R` is the counit of `sheafificationAdjunction R`
after the sheafification of `forgetCompRestrictScalarsIdIso R`. -/
private lemma sheafificationForgetAdjunction_counit_app (M : SheafOfModules.{w} (ringSheaf R)) :
    (sheafificationForgetAdjunction R).counit.app M =
      (sheafification R).map ((forgetCompRestrictScalarsIdIso R).inv.app M) ≫
        (sheafificationAdjunction R).counit.app M := by
  rw [← Adjunction.homEquiv_symm_id, sheafificationForgetAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp, Adjunction.homEquiv_counit]

omit [J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify J AddCommGrpCat] in
/-- Restricting scalars along the identity does not change a morphism of presheaves of modules into
the underlying presheaf of a sheaf of modules. -/
private lemma comp_forgetCompRestrictScalarsIdIso_inv_app
    {P : PresheafOfModules.{w} (ringSheaf R).obj} (M : SheafOfModules.{w} (ringSheaf R))
    (f : P ⟶ M.val) : f ≫ (forgetCompRestrictScalarsIdIso R).inv.app M = f := by
  ext X x
  rfl

/-- After the sheafification of a morphism into the underlying presheaf of a sheaf of
modules, the counits of `sheafificationForgetAdjunction R` and `sheafificationAdjunction R` agree.
-/
private lemma sheafification_map_comp_forget_counit_app
    {P : PresheafOfModules.{w} (ringSheaf R).obj} (M : SheafOfModules.{w} (ringSheaf R))
    (f : P ⟶ M.val) :
    (sheafification R).map f ≫ (sheafificationForgetAdjunction R).counit.app M =
      (sheafification R).map f ≫ (sheafificationAdjunction R).counit.app M := by
  rw [sheafificationForgetAdjunction_counit_app]
  exact ((sheafification R).map_comp_assoc f _ _).symm.trans
    (congrArg (fun g : P ⟶ (SheafOfModules.forget (ringSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringSheaf R).obj)).obj M ↦
      (sheafification R).map g ≫ (sheafificationAdjunction R).counit.app M)
      (comp_forgetCompRestrictScalarsIdIso_inv_app R M f))

end SealedCounit

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalCategory
  DCAG.SheafOfModules.Strict.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The symmetry constraint of the tensor product sheaf is a symmetry: this is
`DCAG.SheafOfModules.tensorSheafBraiding_trans_self`, read through
`DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding`. -/
theorem braiding_symmetry (M N : SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) := by
  rw [DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding O hO M N,
    DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding O hO N M]
  exact congrArg Iso.hom (DCAG.SheafOfModules.tensorSheafBraiding_trans_self O hO M N)

variable (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
  [DCAG.SheafOfModules.IsInvertible O hO L]
  [hRightEquivalence : (@CategoryTheory.MonoidalCategory.tensorRight _ _
      (DCAG.SheafOfModules.Strict.monoidalCategory O hO) L).IsEquivalence]

/-- The symmetry constraint on `L^{⊗ 1} ⊗ L^{⊗ 1}` is the identity. -/
theorem braiding_pow_one_self_eq_id :
    (β_ (pow L 1) (pow L 1)).hom = 𝟙 (pow L 1 ⊗ pow L 1) := by
  have hinv : DCAG.SheafOfModules.IsInvertible O hO (pow L 1) :=
    tensorPower_eq_pow O hO L 1 ▸ DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower
      O hO L 1
  exact congrArg Iso.hom
    ((DCAG.SheafOfModules.braiding_eq_tensorSheafBraiding O hO (pow L 1) (pow L 1)).trans
      (DCAG.SheafOfModules.tensorSheafBraiding_self_eq_refl O hO (pow L 1)))

omit [DCAG.SheafOfModules.IsInvertible O hO L] in
/-- The tensor product sheaf of an isomorphism with an identity is right whiskering. -/
theorem tensorSheafMapIso_refl_right
    {M M' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (i : M ≅ M')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    tensorSheafMapIso O hO i (Iso.refl N) = whiskerRightIso i N := by
  refine Iso.ext ?_
  rw [DCAG.SheafOfModules.tensorSheafMapIso_hom_eq]
  exact MonoidalCategory.tensorHom_id i.hom N

omit [DCAG.SheafOfModules.IsInvertible O hO L] in
/-- The tensor product sheaf of an identity with an isomorphism is left whiskering. -/
theorem tensorSheafMapIso_refl_left
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    {N N' : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (j : N ≅ N') :
    tensorSheafMapIso O hO (Iso.refl M) j = whiskerLeftIso M j := by
  refine Iso.ext ?_
  rw [DCAG.SheafOfModules.tensorSheafMapIso_hom_eq]
  exact MonoidalCategory.id_tensorHom M j.hom

omit [DCAG.SheafOfModules.IsInvertible O hO L] in
/-- The identification of the first tensor power with `L` is the left unit constraint of the tensor
product sheaf, hence the left unitor of the monoidal structure. -/
theorem tensorPowerOneIso_eq_powOneIso
    [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence] :
    tensorPowerOneIso O hO L = powOneIso L := by
  change tensorPowerOneIso O hO L = λ_ L
  rw [DCAG.SheafOfModules.leftUnitor_eq_tensorSheafLeftUnitor]
  exact Iso.ext (sheafification_map_comp_forget_counit_app
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ L _)

section Coherence

variable [hNativeEquivalence : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]

omit [DCAG.SheafOfModules.IsInvertible O hO L]
    hRightEquivalence in
/-- The abstract reindexing of `DCAG.MonoidalCategory.powReindexOf` is the reindexing of tensor
powers. -/
theorem powReindexOf_eq_tensorPowerReindex {n m : ℤ} (h : n = m) :
    @DCAG.MonoidalCategory.powReindexOf _ _
        (DCAG.SheafOfModules.Strict.monoidalCategory O hO)
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj L)
        hNativeEquivalence n m h =
      tensorPowerReindex O hO L h :=
  (tensorPowerReindex_eq_eqToIso O hO L h).symm

/-- The canonical coherent structure carried by the integer tensor powers of an invertible sheaf of
modules. -/
structure TensorPowerCoherence where
  /-- Every integer tensor power is again invertible. -/
  isInvertible (n : ℤ) : DCAG.SheafOfModules.IsInvertible O hO (tensorPower O hO L n)
  /-- Multiplication of tensor powers adds their exponents. -/
  mulIso (n m : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        ((tensorPower O hO L n))).obj ((tensorPower O hO L m))) ≅
      tensorPower O hO L (n + m)
  /-- Left multiplication by the zeroth power is the left unit constraint. -/
  mul_zero_left (n : ℤ) :
    mulIso 0 n ≪≫ tensorPowerReindex O hO L (Int.zero_add n) =
      DCAG.SheafOfModules.tensorSheafLeftUnitor O hO (tensorPower O hO L n)
  /-- Right multiplication by the zeroth power is the right unit constraint. -/
  mul_zero_right (n : ℤ) :
    mulIso n 0 ≪≫ tensorPowerReindex O hO L (Int.add_zero n) =
      DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO (tensorPower O hO L n)
  /-- Multiplication by the first power is one more iteration of right tensoring, after
  identifying the first power with `L`. -/
  mul_one_right (n : ℤ) :
    mulIso n 1 =
      tensorSheafMapIso O hO (Iso.refl (tensorPower O hO L n)) (tensorPowerOneIso O hO L) ≪≫
        tensorPowerSuccIso O hO L n
  /-- The successor comparison is natural in the sheaf the iterated autoequivalence acts on. -/
  pow_succ_natural (n : ℤ) {M N : SheafOfModules.{w}
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
      (f : M ⟶ N) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj L).map
        ((tensorPowerEquivalence O hO L n).functor.map f) ≫
        (DCAG.Equivalence.powSuccIso ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
          L).asEquivalence n N).hom =
      (DCAG.Equivalence.powSuccIso ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
          L).asEquivalence n M).hom ≫
        (tensorPowerEquivalence O hO L (n + 1)).functor.map f
  /-- Multiplication respects the associativity constraint of the tensor product sheaf. -/
  mul_assoc (n m k : ℤ) :
    tensorSheafMapIso O hO (mulIso n m) (Iso.refl (tensorPower O hO L k)) ≪≫
        mulIso (n + m) k =
      DCAG.SheafOfModules.tensorSheafAssociator O hO (tensorPower O hO L n)
          (tensorPower O hO L m) (tensorPower O hO L k) ≪≫
        tensorSheafMapIso O hO (Iso.refl (tensorPower O hO L n)) (mulIso m k) ≪≫
        mulIso n (m + k) ≪≫
        tensorPowerReindex O hO L (Int.add_assoc n m k).symm
  /-- Multiplication respects the symmetry constraint of the tensor product sheaf. -/
  mul_comm (n m : ℤ) :
    mulIso n m =
      DCAG.SheafOfModules.tensorSheafBraiding O hO (tensorPower O hO L n)
          (tensorPower O hO L m) ≪≫
        mulIso m n ≪≫ tensorPowerReindex O hO L (Int.add_comm m n)

omit hRightEquivalence in
/-- The integer tensor powers of an invertible sheaf of modules have a multiplication that is
unital, associative and commutative, is natural in the exponents, and in the degrees `(n, 1)` is the
successor isomorphism. -/
@[stacks 01CU "canonical multiplication and coherence", ega "0 5.4.4" "partial"]
theorem tensorPowerCoherence_exists : Nonempty (TensorPowerCoherence O hO L) := by
  have : (@tensorRight _ _ (Strict.monoidalCategory O hO) L).IsEquivalence :=
    (isEquivalence_tensorRight_iff O hO L).mpr inferInstance
  obtain ⟨⟨multiplication, leftUnit, rightUnit, rightOne, associativity, commutativity⟩⟩ :=
    @DCAG.MonoidalCategory.nonempty_powCoherence _ _ (Strict.monoidalCategory O hO)
    (Strict.braidedCategory O hO) L this
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj L)
    hNativeEquivalence (fun X ↦ (tensorSheafMapIso O hO (Iso.refl X) (tensorPowerOneIso O hO L) :))
    (tensorRightFunctor_eq O hO L)
    (heq_of_eq (funext fun X ↦ (tensorSheafMapIso_refl_left O hO X _).trans
      (congrArg (whiskerLeftIso X) (tensorPowerOneIso_eq_powOneIso O hO L))))
    (braiding_symmetry O hO) (braiding_pow_one_self_eq_id O hO L)
  have hr {n m : ℤ} (h : n = m) := powReindexOf_eq_tensorPowerReindex O hO L
    (hNativeEquivalence := hNativeEquivalence) h
  exact ⟨{
    isInvertible := isInvertible_tensorPower O hO L
    mulIso := multiplication
    mul_zero_left := fun n ↦ by rw [← hr, ← leftUnitor_eq_tensorSheafLeftUnitor]; exact leftUnit n
    mul_zero_right := fun n ↦ by
      rw [← hr, ← rightUnitor_eq_tensorSheafRightUnitor]; exact rightUnit n
    mul_one_right := rightOne
    pow_succ_natural := fun n M N f ↦
      @tensorPowerSuccIso_natural C _ J O hO _ _ L hNativeEquivalence n M N f
    mul_assoc := fun n m k ↦ by
      have h := associativity n m k
      rwa [← tensorSheafMapIso_refl_right O hO (multiplication n m),
        ← tensorSheafMapIso_refl_left O hO _ (multiplication m k),
        associator_eq_tensorSheafAssociator, hr] at h
    mul_comm := fun n m ↦ by
      rw [← hr, ← braiding_eq_tensorSheafBraiding]; exact commutativity n m }⟩

end Coherence

end DCAG.SheafOfModules.TensorPower

end

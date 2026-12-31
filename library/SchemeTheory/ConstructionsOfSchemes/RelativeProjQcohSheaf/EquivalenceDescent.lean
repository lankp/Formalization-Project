/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/EquivalenceDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union

/-!
# Isomorphisms of tensor powers from an isomorphism `L^{⊗ a} ≅ (L')^{⊗ a'}`

Let `L` be an invertible module on a scheme `T`.  Its Laurent algebra is the sum of the
tensor powers `L^{⊗ n}` over all integers `n`.  An isomorphism `β : L^{⊗ a} ≅ (L')^{⊗ a'}` gives
isomorphisms `L^{⊗ n a} ≅ (L')^{⊗ n a'}` for all integers `n`, which are multiplicative.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.mulPairIso`: the multiplication
  `L^{⊗ p} ⊗ L^{⊗ p'} ≅ L^{⊗ s}` for `p + p' = s`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaledIso`: the isomorphisms given by `β`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaledIso_one`: for `n = 1` the isomorphism is `β`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaledIso_mul`: the isomorphisms are multiplicative.

## Implementation notes

In negative degrees the tensor powers are defined by a quasi-inverse of `- ⊗ L`.  Hence the
isomorphisms for `n < 0` are defined by descending recursion, and the multiplicativity is proved by
induction in both directions, since `- ⊗ (L')^{⊗ a'}` is faithful.

## References

* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-
The ring sheaf of the category the right-tensor functor of Tag 01CA lives on is
`DCAG.SheafOfModules.Tensor.ringSheaf` of the structure sheaf written out as a pair, while the
Laurent algebra of Section 01NS is graded by `structureRingSheaf`, which reads the same sheaf off
the ringed space through `AlgebraicGeometry.SheafedSpace.sheaf`. Both are plain `def`s, so neither
unfolds at the `instances` transparency a `rw` matches at, and a goal mentioning both is not
type-correct there. They are made `implicit_reducible` for this file, as the files upstream of it
already do for the same crossing.
-/
attribute [local implicit_reducible] AlgebraicGeometry.SheafedSpace.sheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

variable {T : Scheme.{u}}

/-- The integral tensor powers of an invertible module are invertible. -/
theorem isInvertible_piece (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M] (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent M).piece n) :=
  isInvertible_tensorPower T.toRingedSpace.presheaf (isSheafStruct T) M n

attribute [local instance] isInvertible_piece

/-- If `n + m = s`, then `n b + m b = s b`. -/
theorem degMul {n m s : ℤ} (h : n + m = s) (b : ℤ) : n * b + m * b = s * b := by
  rw [← h]; ring

section Pair

variable (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]

/-- The multiplication `M^{⊗ p} ⊗ M^{⊗ p'} ≅ M^{⊗ s}` for `p + p' = s`. -/
abbrev mulPairIso {p p' s : ℤ} (h : p + p' = s) :
    (laurent M).piece p ⊗ (laurent M).piece p' ≅ (laurent M).piece s :=
  mulIso M p p' ≪≫ reindexIso M h

/-- The isomorphism of tensor powers given by the equality `n = n` is the identity. -/
theorem reindexIso_self {n : ℤ} (h : n = n) : reindexIso M h = Iso.refl _ := rfl

/-- The multiplication `M^{⊗ n b} ⊗ M^{⊗ 1 b} ≅ M^{⊗ (n + 1) b}`. -/
abbrev mulStepIso (b n : ℤ) :
    (laurent M).piece (n * b) ⊗ (laurent M).piece (1 * b) ≅ (laurent M).piece ((n + 1) * b) :=
  mulPairIso M (degMul (rfl : n + 1 = n + 1) b)

/-- The multiplications `mulPairIso` are associative. -/
theorem mulPairIso_assoc {p p' p'' s t r : ℤ}
    (h1 : p + p' = s) (h2 : p' + p'' = t) (h3 : s + p'' = r) (h4 : p + t = r) :
    ((mulPairIso M h1).hom ▷ (laurent M).piece p'') ≫ (mulPairIso M h3).hom =
      (α_ ((laurent M).piece p) ((laurent M).piece p') ((laurent M).piece p'')).hom ≫
        ((laurent M).piece p ◁ (mulPairIso M h2).hom) ≫ (mulPairIso M h4).hom := by
  subst h1
  subst h2
  subst h3
  simp only [Iso.trans_hom, reindexIso_self, Iso.refl_hom, Category.comp_id]
  exact mulIso_assoc M p p' p''

/-- The isomorphism `(M^{⊗ n b} ⊗ M^{⊗ m b}) ⊗ M^{⊗ 1 b} ≅ M^{⊗ n b} ⊗ M^{⊗ (m + 1) b}`. -/
def mulHead (b n m : ℤ) :
    ((laurent M).piece (n * b) ⊗ (laurent M).piece (m * b)) ⊗ (laurent M).piece (1 * b) ≅
      (laurent M).piece (n * b) ⊗ (laurent M).piece ((m + 1) * b) :=
  α_ ((laurent M).piece (n * b)) ((laurent M).piece (m * b)) ((laurent M).piece (1 * b)) ≪≫
    MonoidalCategory.whiskerLeftIso ((laurent M).piece (n * b)) (mulStepIso M b m)

/-- The morphism `mulHead` is the associator followed by the multiplication of the last two factors.
-/
theorem mulHead_hom (b n m : ℤ) :
    (mulHead M b n m).hom =
      (α_ ((laurent M).piece (n * b)) ((laurent M).piece (m * b))
          ((laurent M).piece (1 * b))).hom ≫
        ((laurent M).piece (n * b) ◁ (mulStepIso M b m).hom) :=
  rfl

/-- The form of `mulPairIso_assoc` with the sides exchanged. -/
theorem mulPairIso_assoc_symm {p p' p'' s t r : ℤ}
    (h1 : p + p' = s) (h2 : p' + p'' = t) (h3 : s + p'' = r) (h4 : p + t = r) :
    ((α_ ((laurent M).piece p) ((laurent M).piece p') ((laurent M).piece p'')).hom ≫
          ((laurent M).piece p ◁ (mulPairIso M h2).hom)) ≫ (mulPairIso M h4).hom =
      ((mulPairIso M h1).hom ▷ (laurent M).piece p'') ≫ (mulPairIso M h3).hom := by
  rw [Category.assoc]
  exact (mulPairIso_assoc M h1 h2 h3 h4).symm

end Pair

section Scaled

variable {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']
  {a a' : ℤ}

/-- The isomorphisms `L^{⊗ n a} ≅ (L')^{⊗ n a'}`.  The argument `β` is not used, but it determines
`L`, `L'`, `a` and `a'`. -/
abbrev ScaledCmp (_β : (laurent L).piece (1 * a) ≅ (laurent L').piece (1 * a')) (n : ℤ) :
    Type u :=
  (laurent L).piece (n * a) ≅ (laurent L').piece (n * a')

variable (β : (laurent L).piece (1 * a) ≅ (laurent L').piece (1 * a'))

/-- The isomorphism `L^{⊗ (n + 1) a} ≅ L^{⊗ n a} ⊗ (L')^{⊗ 1 a'}` given by `β`. -/
def scaledClimb (n : ℤ) :
    (laurent L).piece ((n + 1) * a) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
          ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
            T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
            (isSheafStruct T)⟩).flip.obj
        ((laurent L').piece (1 * a'))).obj ((laurent L).piece (n * a)) :=
  (mulStepIso L a n).symm ≪≫
    MonoidalCategory.whiskerLeftIso ((laurent L).piece (n * a)) β

/-- The isomorphism for `n + 1` given by one for `n`. -/
def scaledSucc (n : ℤ) (φ : ScaledCmp β n) : ScaledCmp β (n + 1) :=
  scaledClimb β n ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
        ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
          (isSheafStruct T)⟩).flip.obj
      ((laurent L').piece (1 * a'))).mapIso φ ≪≫
    mulStepIso L' a' n

/-- The isomorphism for `n` given by one for `n + 1`: the one that corresponds to it under the
equivalence `- ⊗ (L')^{⊗ 1 a'}`. -/
def scaledPred (n : ℤ) (ψ : ScaledCmp β (n + 1)) : ScaledCmp β n :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
        ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
          (isSheafStruct T)⟩).flip.obj
      ((laurent L').piece (1 * a'))).preimageIso
    ((scaledClimb β n).symm ≪≫ ψ ≪≫ (mulStepIso L' a' n).symm)

/-- The tensor product of `scaledPred β n ψ` with `(L')^{⊗ 1 a'}`. -/
private theorem mapIso_scaledPred (n : ℤ) (ψ : ScaledCmp β (n + 1)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
          ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
            T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
            (isSheafStruct T)⟩).flip.obj
        ((laurent L').piece (1 * a'))).mapIso (scaledPred β n ψ) =
      (scaledClimb β n).symm ≪≫ ψ ≪≫ (mulStepIso L' a' n).symm :=
  Iso.ext (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
      ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
        (isSheafStruct T)⟩).flip.obj
    ((laurent L').piece (1 * a'))).map_preimage _)

/-- The construction `scaledSucc` is left inverse to `scaledPred`. -/
@[simp] theorem scaledSucc_scaledPred (n : ℤ) (ψ : ScaledCmp β (n + 1)) :
    scaledSucc β n (scaledPred β n ψ) = ψ := by
  simp only [scaledSucc, mapIso_scaledPred]
  exact iso_conj_left _ _ _

/-- The isomorphism for `n = 0`: that given by `β`, by descent. -/
def scaledZero : ScaledCmp β 0 :=
  scaledPred β 0 β

/-- The isomorphisms for `n ≥ 0`, by recursion. -/
def scaledIsoNat : (j : ℕ) → ScaledCmp β (j : ℤ)
  | 0 => scaledZero β
  | j + 1 => scaledSucc β (j : ℤ) (scaledIsoNat j)

/-- The isomorphisms for `n < 0`, by recursion. -/
def scaledIsoNeg : (j : ℕ) → ScaledCmp β (Int.negSucc j)
  | 0 => scaledPred β (Int.negSucc 0) (scaledZero β)
  | j + 1 => scaledPred β (Int.negSucc (j + 1)) (scaledIsoNeg j)

/-- The isomorphism `L^{⊗ n a} ≅ (L')^{⊗ n a'}` given by `β`, for every integer `n`. -/
def scaledIso : (n : ℤ) → ScaledCmp β n
  | Int.ofNat j => scaledIsoNat β j
  | Int.negSucc j => scaledIsoNeg β j

/-- The isomorphism for a natural number `j` is `scaledIsoNat β j`. -/
@[simp] theorem scaledIso_ofNat (j : ℕ) : scaledIso β (j : ℤ) = scaledIsoNat β j := rfl

/-- The isomorphism for `-(j + 1)` is `scaledIsoNeg β j`. -/
@[simp] theorem scaledIso_negSucc (j : ℕ) :
    scaledIso β (Int.negSucc j) = scaledIsoNeg β j := rfl

/-- The isomorphism for `n + 1` is given by that for `n`. -/
theorem scaledIso_succ (n : ℤ) : scaledIso β (n + 1) = scaledSucc β n (scaledIso β n) := by
  match n with
  | Int.ofNat j => rfl
  | Int.negSucc 0 => exact (scaledSucc_scaledPred β (Int.negSucc 0) (scaledZero β)).symm
  | Int.negSucc (j + 1) =>
      exact (scaledSucc_scaledPred β (Int.negSucc (j + 1)) (scaledIsoNeg β j)).symm

/-- The isomorphism for `n = 1` is `β`. -/
theorem scaledIso_one : scaledIso β 1 = β :=
  (scaledIso_succ β 0).trans (scaledSucc_scaledPred β 0 β)

/-- The isomorphisms are compatible with the multiplications `mulStepIso`. -/
private theorem scaledIso_mulStep (n : ℤ) :
    (mulStepIso L a n).hom ≫ (scaledIso β (n + 1)).hom =
      ((laurent L).piece (n * a) ◁ β.hom) ≫
        ((scaledIso β n).hom ▷ (laurent L').piece (1 * a')) ≫ (mulStepIso L' a' n).hom := by
  rw [scaledIso_succ]
  have hmi : (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
            ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
              T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
              (isSheafStruct T)⟩).flip.obj
          ((laurent L').piece (1 * a'))).mapIso (scaledIso β n)).hom =
        (scaledIso β n).hom ▷ (laurent L').piece (1 * a') :=
    tensorRight_mapIso (X := T) _ _
  change (mulStepIso L a n).hom ≫
      (((mulStepIso L a n).inv ≫ ((laurent L).piece (n * a) ◁ β.hom)) ≫
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
              ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
                T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
                (isSheafStruct T)⟩).flip.obj
            ((laurent L').piece (1 * a'))).mapIso (scaledIso β n)).hom ≫
          (mulStepIso L' a' n).hom)) = _
  rw [hmi]
  simp only [Category.assoc]
  exact Iso.hom_inv_id_assoc (mulStepIso L a n) _

/-- The step from the degrees `(n, m)` and `(m, 1)` to `(n, m + 1)`, in an arbitrary monoidal
category. -/
private theorem monoidalStep_id {C : Type*} [Category C] [MonoidalCategory C]
    {A B D A' B' D' M N R : C} (x : A ⟶ A') (y : B ⟶ B') (z : D ⟶ D')
    (p : B' ⊗ D' ⟶ M) (q : A' ⊗ B' ⟶ N) (s : A' ⊗ M ⟶ R) (t : N ⊗ D' ⟶ R)
    (h : ((α_ A' B' D').hom ≫ (A' ◁ p)) ≫ s = (q ▷ D') ≫ t) :
    (α_ A B D).hom ≫ (A ◁ ((y ⊗ₘ z) ≫ p)) ≫ (x ▷ M) ≫ s =
      ((x ⊗ₘ y) ▷ D) ≫ (q ▷ D) ≫ (N ◁ z) ≫ t := by
  have h2 := monoidalStep x y z p q s t (𝟙 R) (by rw [Category.comp_id]; exact h)
  simpa using h2

/-- The isomorphisms are compatible with the multiplication in the degrees `n` and `m`, with sum
`s`. -/
abbrev MulCompat (n m s : ℤ) : Prop :=
  ∀ h : n + m = s,
    (mulPairIso L (degMul h a)).hom ≫ (scaledIso β s).hom =
      ((scaledIso β n).hom ⊗ₘ (scaledIso β m).hom) ≫ (mulPairIso L' (degMul h a')).hom

/-- Compatibility in the degrees `n` and `1`. -/
theorem mulCompat_one (n s : ℤ) (hs : n + 1 = s) : MulCompat β n 1 s := by
  subst hs
  intro h
  rw [scaledIso_mulStep, scaledIso_one, tensorHom_def', Category.assoc]

/-- The isomorphism `(L')^{⊗ (n + m) a'} ⊗ L^{⊗ 1 a} ≅ (L')^{⊗ (n + (m + 1)) a'}`. -/
def mulTail (n m : ℤ) :
    (laurent L').piece ((n + m) * a') ⊗ (laurent L).piece (1 * a) ≅
      (laurent L').piece ((n + (m + 1)) * a') :=
  MonoidalCategory.whiskerLeftIso ((laurent L').piece ((n + m) * a')) (scaledIso β 1) ≪≫
    mulPairIso L' (degMul (show n + m + 1 = n + (m + 1) by ring) a')

/-- The morphism `mulTail` is `scaledIso β 1` on the second factor followed by the multiplication.
-/
theorem mulTail_hom (n m : ℤ) :
    (mulTail β n m).hom =
      ((laurent L').piece ((n + m) * a') ◁ (scaledIso β 1).hom) ≫
        (mulPairIso L' (degMul (show n + m + 1 = n + (m + 1) by ring) a')).hom :=
  rfl

/-- The left side of the compatibility in the degrees `n` and `m + 1`, in terms of that in the
degrees `n` and `m`. -/
theorem mulCompat_lhs (n m : ℤ) :
    (α_ ((laurent L).piece (n * a)) ((laurent L).piece (m * a))
          ((laurent L).piece (1 * a))).hom ≫
        ((laurent L).piece (n * a) ◁ (mulStepIso L a m).hom) ≫
          ((mulPairIso L (degMul (show n + (m + 1) = n + (m + 1) from rfl) a)).hom ≫
            (scaledIso β (n + (m + 1))).hom) =
      (((mulPairIso L (degMul (show n + m = n + m from rfl) a)).hom ≫
            (scaledIso β (n + m)).hom) ▷ (laurent L).piece (1 * a)) ≫
        (mulTail β n m).hom := by
  rw [← Category.assoc, ← Category.assoc,
    mulPairIso_assoc_symm L (degMul (show n + m = n + m from rfl) a)
      (degMul (show m + 1 = m + 1 from rfl) a)
      (degMul (show n + m + 1 = n + (m + 1) by ring) a)
      (degMul (show n + (m + 1) = n + (m + 1) from rfl) a)]
  simp only [Category.assoc]
  rw [mulCompat_one β (n + m) (n + (m + 1)) (by ring) (by ring), mulTail_hom]
  simp only [Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight]

/-- The right side of the compatibility in the degrees `n` and `m + 1`, in terms of that in the
degrees `n` and `m`. -/
theorem mulCompat_rhs (n m : ℤ) :
    (α_ ((laurent L).piece (n * a)) ((laurent L).piece (m * a))
          ((laurent L).piece (1 * a))).hom ≫
        ((laurent L).piece (n * a) ◁ (mulStepIso L a m).hom) ≫
          (((scaledIso β n).hom ⊗ₘ (scaledIso β (m + 1)).hom) ≫
            (mulPairIso L' (degMul (show n + (m + 1) = n + (m + 1) from rfl) a')).hom) =
      ((((scaledIso β n).hom ⊗ₘ (scaledIso β m).hom) ≫
            (mulPairIso L' (degMul (show n + m = n + m from rfl) a')).hom) ▷
          (laurent L).piece (1 * a)) ≫
        (mulTail β n m).hom := by
  rw [tensorHom_def' (scaledIso β n).hom (scaledIso β (m + 1)).hom]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, mulCompat_one β m (m + 1) rfl rfl, mulTail_hom]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  exact monoidalStep_id (scaledIso β n).hom (scaledIso β m).hom (scaledIso β 1).hom
    (mulPairIso L' (degMul (show m + 1 = m + 1 from rfl) a')).hom
    (mulPairIso L' (degMul (show n + m = n + m from rfl) a')).hom
    (mulPairIso L' (degMul (show n + (m + 1) = n + (m + 1) from rfl) a')).hom
    (mulPairIso L' (degMul (show n + m + 1 = n + (m + 1) by ring) a')).hom
    (mulPairIso_assoc_symm L' (degMul (show n + m = n + m from rfl) a')
      (degMul (show m + 1 = m + 1 from rfl) a')
      (degMul (show n + m + 1 = n + (m + 1) by ring) a')
      (degMul (show n + (m + 1) = n + (m + 1) from rfl) a'))

/-- Compatibility in the degrees `n` and `m` implies that in the degrees `n` and `m + 1`. -/
theorem mulCompat_succ {n m s s' : ℤ} (hs : n + m = s) (hs' : n + (m + 1) = s')
    (h : MulCompat β n m s) : MulCompat β n (m + 1) s' := by
  subst hs
  subst hs'
  intro hh
  refine (Iso.cancel_iso_hom_left (mulHead L a n m) _ _).mp ?_
  rw [mulHead_hom]
  simp only [Category.assoc]
  rw [mulCompat_lhs, mulCompat_rhs, h rfl]

/-- Compatibility in the degrees `n` and `m + 1` implies that in the degrees `n` and `m`. -/
theorem mulCompat_of_succ {n m s s' : ℤ} (hs : n + m = s) (hs' : n + (m + 1) = s')
    (h : MulCompat β n (m + 1) s') : MulCompat β n m s := by
  subst hs
  subst hs'
  intro hh
  have h2 := congrArg (fun z ↦ (mulHead L a n m).hom ≫ z) (h rfl)
  rw [mulHead_hom] at h2
  simp only [Category.assoc] at h2
  rw [mulCompat_lhs, mulCompat_rhs] at h2
  exact eq_of_whiskerRight_eq ((laurent L).piece (1 * a))
    ((Iso.cancel_iso_hom_right _ _ (mulTail β n m)).mp h2)

/-- Compatibility in the degrees `n` and `0`. -/
theorem mulCompat_zero (n s : ℤ) (hs : n + 0 = s) : MulCompat β n 0 s :=
  mulCompat_of_succ β (m := 0) hs (show n + (0 + 1) = n + 1 by ring)
    (mulCompat_one β n (n + 1) rfl)

/-- The isomorphisms `L^{⊗ n a} ≅ (L')^{⊗ n a'}` are multiplicative. -/
theorem scaledIso_mul (n m s : ℤ) (hs : n + m = s) : MulCompat β n m s := by
  revert s
  induction m using Int.induction_on with
  | zero => intro s hs; exact mulCompat_zero β n s hs
  | succ i ih => intro s hs; exact mulCompat_succ β rfl hs (ih _ rfl)
  | pred i ih =>
      intro s hs
      refine mulCompat_of_succ β (m := -(i : ℤ) - 1) hs
        (show n + (-(i : ℤ) - 1 + 1) = n + -(i : ℤ) by ring) ?_
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring]
      exact ih _ rfl

end Scaled

section Transport

variable (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]

/-- The multiplication `M^{⊗ 0} ⊗ M^{⊗ 0} ⟶ M^{⊗ 0}` is the right unitor. -/
theorem mulIso_zero_zero : (mulIso M 0 0).hom = (ρ_ ((laurent M).piece 0)).hom :=
  (Category.comp_id _).symm.trans (mulIso_zero_right M 0)

end Transport

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

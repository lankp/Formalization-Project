/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/EquivalenceDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Equivalence
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback

/-!
# The comparison of two quadruples at the least common multiple of their degrees

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra (Situation 01NN), and let `(d, f, L, ψ)` and
`(d', f, L', ψ')` be quadruples of Section 01NS over a test scheme `T`, with `d` and `d'`
positive. Tag 01NW asserts that the three conditions

1. the two quadruples are compatible at the cofactors `(a₀, a₀')` of the least common multiple
   `m₀ = a₀ d = a₀' d'` of their degrees,
2. the two quadruples are equivalent, that is compatible at `(d', d)`,
3. the two quadruples are compatible at some positive common multiple of their degrees,

say the same thing.
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Equivalence` proves (1) implies (2) and
(2)
implies (3) — restriction to a more divisible common multiple, which is free — and reduces the
remaining implications to the *descent* of a comparison to a less divisible pair of degrees,
which it carries out in every positive degree
(`...Quadruple.hasCompAt_lcm_of_compatibleAt`). This file turns that degreewise family into a
comparison and closes the cycle.

## What had to be supplied

A comparison at `(a₀, a₀')` is not a single isomorphism but the isomorphism of graded algebras
`⨁_{n ∈ ℤ} L^{⊗ n a₀} ⟶ ⨁_{n ∈ ℤ} (L')^{⊗ n a₀'}` that `β : L^{⊗ a₀} ⟶ (L')^{⊗ a₀'}` induces, so
two things are needed beyond the descent in a positive degree.

* **The components in the non-positive degrees.** For `n ≤ 0` the component `ψ_{n a₀}` is no
  longer surjective, so the descent does not reach the degree `n a₀` from the degree `n a₀`
  itself. The component is nevertheless determined, and `scaledPred` constructs it: the two
  sides of the comparison at the index `n` tensored by `(L')^{⊗ a₀'}` are the two sides of the
  comparison at the index `n + 1`, and tensoring by an invertible module is an equivalence,
  hence fully faithful, so the comparison at `n` is the unique preimage. Taking that step
  downwards out of the index `1` builds `scaledIso` at every integer index.
* **Multiplicativity in an arbitrary pair of indices.** `scaledIso_mul` proves it for every pair
  of integer indices, negative ones included, by induction on the second index in both
  directions out of the index `0`; the step consumes the associativity law of Tag 01CU.

The compatibility of the resulting family with `ψ` is then proved at every index, positive or
not (`...Quadruple.isCompAt_scaledIso`). In a positive index this is the descent of
`Equivalence` together with the uniqueness that the surjectivity of `ψ` supplies; in a
non-positive index the component is cut out of the one at the index `1` by the one at the index
`1 - n`, and `...Quadruple.isCompAt_of_mul` is the observation that makes this work: of the two
degrees entering a descent, only the *second* has to be positive, because the surjection of the
second factor is whiskered into the first.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.mulPairIso`: **the homogeneous multiplication
  of the Laurent algebra with its total degree prescribed**, so that a multiplicativity square
  can be stated at the degrees a consumer asks for with no transport left over.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaledIso`: **the comparison
  `L^{⊗ n a} ≅ (L')^{⊗ n a'}` induced by an isomorphism `L^{⊗ a} ≅ (L')^{⊗ a'}`**, at every
  integer index `n`, as data.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaledIso_mul`: **the comparison is
  multiplicative at every pair of integer indices.**

## Implementation notes

The index `1` rather than the index `0` is where the recursion is anchored, in the following
sense: `scaledZero` is *defined* as the lowering step applied to the given isomorphism `β`, so
that `scaledIso_one` — the comparison at the index `1` is `β` — holds by the round-trip identity
of the two steps and needs no computation with the unit laws. That is what makes the
multiplicativity at the indices `(n, 1)` immediate from the successor law.

The generating isomorphism is taken at the degrees `(1 * a, 1 * a')` rather than at `(a, a')`.
The two are equal only propositionally, and taking the former means that the index-`1` component
of the family is the generator on the nose, with no reindexing anywhere in the induction.

Multiplicativity is stated with the total index a free variable constrained by a hypothesis,
`MulCompat β n m s` for any `s` with `n + m = s`, rather than at `s = n + m`. The inductive step
needs the square at the indices `(n + m, 1)` with total index `n + (m + 1)`, and the free total
index is what lets it be used there without transporting along the associativity of addition.

## References

* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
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

/-! ### The multiplication of the Laurent algebra at a prescribed total degree -/

variable {T : Scheme.{u}}

/-- **Every integral tensor power of an invertible module is invertible**, at the spelling the
Laurent algebra of Section 01NS is graded by. -/
theorem isInvertible_piece (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M] (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent M).piece n) :=
  isInvertible_tensorPower T.toRingedSpace.presheaf (isSheafStruct T) M n

attribute [local instance] isInvertible_piece

/-- Scaling an equality of degrees: if `n + m = s` then `n b + m b = s b`. -/
theorem degMul {n m s : ℤ} (h : n + m = s) (b : ℤ) : n * b + m * b = s * b := by
  rw [← h]; ring

section Pair

variable (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]

/-- **The homogeneous multiplication of the Laurent algebra with its total degree prescribed**:
the coherent multiplication `L^{⊗ p} ⊗ L^{⊗ p'} ≅ L^{⊗ (p + p')}` of Tag 01CU followed by the
transport of the total degree along an equality `p + p' = s`.

Prescribing the total degree rather than reading it off is what lets a multiplicativity square be
stated at the degrees a consumer asks for; no reindexing is then left over. -/
abbrev mulPairIso {p p' s : ℤ} (h : p + p' = s) :
    (laurent M).piece p ⊗ (laurent M).piece p' ≅ (laurent M).piece s :=
  mulIso M p p' ≪≫ reindexIso M h

/-- Reindexing along an equality of a degree with itself is the identity. -/
theorem reindexIso_self {n : ℤ} (h : n = n) : reindexIso M h = Iso.refl _ := rfl

/-- **Multiplying by the degree-`b` piece**, the step of the recursion below: the multiplication
`L^{⊗ n b} ⊗ L^{⊗ 1 b} ≅ L^{⊗ (n + 1) b}`. -/
abbrev mulStepIso (b n : ℤ) :
    (laurent M).piece (n * b) ⊗ (laurent M).piece (1 * b) ≅ (laurent M).piece ((n + 1) * b) :=
  mulPairIso M (degMul (rfl : n + 1 = n + 1) b)

/-- **The associativity law of Tag 01CU with all four total degrees prescribed.** Both sides
multiply the three pieces in degrees `p`, `p'` and `p''` into the degree `r`. -/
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

/-- The isomorphism against which the multiplicativity square at the indices `(n, m + 1)` is
cancelled on the left: the associator followed by the multiplication step at the index `m`. -/
def mulHead (b n m : ℤ) :
    ((laurent M).piece (n * b) ⊗ (laurent M).piece (m * b)) ⊗ (laurent M).piece (1 * b) ≅
      (laurent M).piece (n * b) ⊗ (laurent M).piece ((m + 1) * b) :=
  α_ ((laurent M).piece (n * b)) ((laurent M).piece (m * b)) ((laurent M).piece (1 * b)) ≪≫
    MonoidalCategory.whiskerLeftIso ((laurent M).piece (n * b)) (mulStepIso M b m)

theorem mulHead_hom (b n m : ℤ) :
    (mulHead M b n m).hom =
      (α_ ((laurent M).piece (n * b)) ((laurent M).piece (m * b))
          ((laurent M).piece (1 * b))).hom ≫
        ((laurent M).piece (n * b) ◁ (mulStepIso M b m).hom) :=
  rfl

/-- `mulPairIso_assoc`, read from right to left, which is the shape the inductive step of the
multiplicativity square consumes. -/
theorem mulPairIso_assoc' {p p' p'' s t r : ℤ}
    (h1 : p + p' = s) (h2 : p' + p'' = t) (h3 : s + p'' = r) (h4 : p + t = r) :
    ((α_ ((laurent M).piece p) ((laurent M).piece p') ((laurent M).piece p'')).hom ≫
          ((laurent M).piece p ◁ (mulPairIso M h2).hom)) ≫ (mulPairIso M h4).hom =
      ((mulPairIso M h1).hom ▷ (laurent M).piece p'') ≫ (mulPairIso M h3).hom := by
  rw [Category.assoc]
  exact (mulPairIso_assoc M h1 h2 h3 h4).symm

end Pair

/-! ### The comparison of two Laurent algebras along a pair of scaled degrees -/

section Scaled

variable {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']
  {a a' : ℤ}

/-- **A comparison in a single scaled degree**: an isomorphism `L^{⊗ n a} ≅ (L')^{⊗ n a'}`
between the degree-`n a` piece of the Laurent algebra of `L` and the degree-`n a'` piece of the
Laurent algebra of `L'`.

The generating isomorphism is an argument of the abbreviation although it does not occur in the
body, and is named `_β` for that reason: the two modules and the two scaling factors are
implicit everywhere in this section, and naming the isomorphism is what determines them. -/
abbrev ScaledCmp (_β : (laurent L).piece (1 * a) ≅ (laurent L').piece (1 * a')) (n : ℤ) :
    Type u :=
  (laurent L).piece (n * a) ≅ (laurent L').piece (n * a')

variable (β : (laurent L).piece (1 * a) ≅ (laurent L').piece (1 * a'))

/-- **Splitting off the top factor and exchanging it**: `L^{⊗ (n+1) a} ≅ L^{⊗ n a} ⊗ (L')^{⊗ a'}`,
the multiplication step of Tag 01CU read backwards followed by `β` in the second factor. The
target is written as the image of `L^{⊗ n a}` under right tensoring by `(L')^{⊗ a'}`, which is
the shape the cancellation of `scaledPred` consumes. -/
def scaledClimb (n : ℤ) :
    (laurent L).piece ((n + 1) * a) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
          ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
            T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
            (isSheafStruct T)⟩).flip.obj
        ((laurent L').piece (1 * a'))).obj ((laurent L).piece (n * a)) :=
  (mulStepIso L a n).symm ≪≫
    MonoidalCategory.whiskerLeftIso ((laurent L).piece (n * a)) β

/-- **Raising the index by one.** Split the extra factor off by `scaledClimb`, apply the
comparison at `n` in the first factor, and reassemble by the multiplication step on the `L'`
side. Nothing here uses the sign of `n`. -/
def scaledSucc (n : ℤ) (φ : ScaledCmp β n) : ScaledCmp β (n + 1) :=
  scaledClimb β n ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
        ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
          (isSheafStruct T)⟩).flip.obj
      ((laurent L').piece (1 * a'))).mapIso φ ≪≫
    mulStepIso L' a' n

/-- **Lowering the index by one.** There is no recursion available: the negative tensor powers of
Tag 01CU are iterates of a chosen quasi-inverse of right tensoring, and `β` has no reason to
commute with that choice. The step is taken by cancellation instead. Tensoring on the right by
`(L')^{⊗ a'}` is an equivalence, hence fully faithful, and the two sides of the comparison at `n`
tensored by `(L')^{⊗ a'}` are, by Tag 01CU, the two sides of the comparison at `n + 1`; so the
comparison at `n` is the unique preimage. -/
def scaledPred (n : ℤ) (ψ : ScaledCmp β (n + 1)) : ScaledCmp β n :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
        ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
          (isSheafStruct T)⟩).flip.obj
      ((laurent L').piece (1 * a'))).preimageIso
    ((scaledClimb β n).symm ≪≫ ψ ≪≫ (mulStepIso L' a' n).symm)

/-- Tensoring the lowering step by `(L')^{⊗ a'}` undoes the cancellation it was defined by: this
is `CategoryTheory.Functor.map_preimage` for the fully faithful functor `- ⊗ (L')^{⊗ a'}`. -/
theorem mapIso_scaledPred (n : ℤ) (ψ : ScaledCmp β (n + 1)) :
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

/-- Lowering and then raising the index is the identity. -/
@[simp] theorem scaledSucc_scaledPred (n : ℤ) (ψ : ScaledCmp β (n + 1)) :
    scaledSucc β n (scaledPred β n ψ) = ψ := by
  simp only [scaledSucc, mapIso_scaledPred]
  exact iso_conj_left _ _ _

/-- **The comparison at the index `0`.** It is not the identity: the degree-zero pieces of the
two Laurent algebras are both the structure sheaf, but the degrees `0 a` and `0 a'` are not the
integer `0` on the nose. Taking it as the lowering step applied to `β` is what makes the
comparison at the index `1` be `β` itself, with no unit-law computation. -/
def scaledZero : ScaledCmp β 0 :=
  scaledPred β 0 β

/-- The comparison at the nonnegative indices, by recursion. -/
def scaledIsoNat : (j : ℕ) → ScaledCmp β (j : ℤ)
  | 0 => scaledZero β
  | j + 1 => scaledSucc β (j : ℤ) (scaledIsoNat j)

/-- The comparison at the negative indices, by recursion downwards from the index `0`. -/
def scaledIsoNeg : (j : ℕ) → ScaledCmp β (Int.negSucc j)
  | 0 => scaledPred β (Int.negSucc 0) (scaledZero β)
  | j + 1 => scaledPred β (Int.negSucc (j + 1)) (scaledIsoNeg j)

/-- **The comparison `L^{⊗ n a} ≅ (L')^{⊗ n a'}` induced by an isomorphism
`L^{⊗ a} ≅ (L')^{⊗ a'}`, for every integer `n`, as data.** -/
def scaledIso : (n : ℤ) → ScaledCmp β n
  | Int.ofNat j => scaledIsoNat β j
  | Int.negSucc j => scaledIsoNeg β j

@[simp] theorem scaledIso_ofNat (j : ℕ) : scaledIso β (j : ℤ) = scaledIsoNat β j := rfl

@[simp] theorem scaledIso_negSucc (j : ℕ) :
    scaledIso β (Int.negSucc j) = scaledIsoNeg β j := rfl

/-- **The successor law, at every integer index.** -/
theorem scaledIso_succ (n : ℤ) : scaledIso β (n + 1) = scaledSucc β n (scaledIso β n) := by
  match n with
  | Int.ofNat j => rfl
  | Int.negSucc 0 => exact (scaledSucc_scaledPred β (Int.negSucc 0) (scaledZero β)).symm
  | Int.negSucc (j + 1) =>
      exact (scaledSucc_scaledPred β (Int.negSucc (j + 1)) (scaledIsoNeg β j)).symm

/-- **The comparison at the index `1` is the given isomorphism.** This is what the choice of
`scaledZero` buys. -/
theorem scaledIso_one : scaledIso β 1 = β :=
  (scaledIso_succ β 0).trans (scaledSucc_scaledPred β 0 β)

/-- **The successor law as a commuting square**: the comparison is compatible with the
multiplication step of Tag 01CU. -/
theorem scaledIso_mulStep (n : ℤ) :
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

/-! ### Multiplicativity of the comparison -/

/-- **The monoidal algebra behind the inductive step**, in the shape in which the two
multiplications in the target land in one and the same object, so that no transport of the total
degree is left over. This is `...LaurentPullback.monoidalStep` with its last morphism the
identity. -/
private theorem monoidalStep' {C : Type*} [Category C] [MonoidalCategory C]
    {A B D A' B' D' M N R : C} (x : A ⟶ A') (y : B ⟶ B') (z : D ⟶ D')
    (p : B' ⊗ D' ⟶ M) (q : A' ⊗ B' ⟶ N) (s : A' ⊗ M ⟶ R) (t : N ⊗ D' ⟶ R)
    (h : ((α_ A' B' D').hom ≫ (A' ◁ p)) ≫ s = (q ▷ D') ≫ t) :
    (α_ A B D).hom ≫ (A ◁ ((y ⊗ₘ z) ≫ p)) ≫ (x ▷ M) ≫ s =
      ((x ⊗ₘ y) ▷ D) ≫ (q ▷ D) ≫ (N ◁ z) ≫ t := by
  have h2 := monoidalStep x y z p q s t (𝟙 R) (by rw [Category.comp_id]; exact h)
  simpa using h2

/-- **The multiplicativity square of the comparison at the indices `(n, m)` with total index
`s`.** Multiplying in the Laurent algebra of `L` into the degree `s a` and then comparing agrees
with comparing at the indices `n` and `m` and then multiplying in the Laurent algebra of `L'`
into the degree `s a'`.

The total index is a free variable constrained by a hypothesis rather than read off as `n + m`:
that is what lets the inductive step use the square at the indices `(n + m, 1)` with total index
`n + (m + 1)` without any transport along the associativity of addition. -/
abbrev MulCompat (n m s : ℤ) : Prop :=
  ∀ h : n + m = s,
    (mulPairIso L (degMul h a)).hom ≫ (scaledIso β s).hom =
      ((scaledIso β n).hom ⊗ₘ (scaledIso β m).hom) ≫ (mulPairIso L' (degMul h a')).hom

/-- **Multiplicativity at the indices `(n, 1)`, for every integer `n`.** The multiplication step
is the successor step of the recursion, and the comparison is compatible with it
(`scaledIso_mulStep`); the comparison at the index `1` is `β` itself (`scaledIso_one`). -/
theorem mulCompat_one (n s : ℤ) (hs : n + 1 = s) : MulCompat β n 1 s := by
  subst hs
  intro h
  rw [scaledIso_mulStep, scaledIso_one, tensorHom_def', Category.assoc]

/-- The isomorphism against which the multiplicativity square at the indices `(n, m + 1)` is
cancelled on the right: compare at the index one, then multiply into the degree
`(n + (m + 1)) a'` on the `L'` side. -/
def mulTail (n m : ℤ) :
    (laurent L').piece ((n + m) * a') ⊗ (laurent L).piece (1 * a) ≅
      (laurent L').piece ((n + (m + 1)) * a') :=
  MonoidalCategory.whiskerLeftIso ((laurent L').piece ((n + m) * a')) (scaledIso β 1) ≪≫
    mulPairIso L' (degMul (show n + m + 1 = n + (m + 1) by ring) a')

theorem mulTail_hom (n m : ℤ) :
    (mulTail β n m).hom =
      ((laurent L').piece ((n + m) * a') ◁ (scaledIso β 1).hom) ≫
        (mulPairIso L' (degMul (show n + m + 1 = n + (m + 1) by ring) a')).hom :=
  rfl

/-- **The left-hand side of the square at the indices `(n, m + 1)`**, cut down by `mulHead` and
`mulTail` to the left-hand side of the square at the indices `(n, m)` whiskered by `L^{⊗ a}`.
The inputs are the associativity law of Tag 01CU and the case of the indices `(n + m, 1)`. -/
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
    mulPairIso_assoc' L (degMul (show n + m = n + m from rfl) a)
      (degMul (show m + 1 = m + 1 from rfl) a)
      (degMul (show n + m + 1 = n + (m + 1) by ring) a)
      (degMul (show n + (m + 1) = n + (m + 1) from rfl) a)]
  simp only [Category.assoc]
  rw [mulCompat_one β (n + m) (n + (m + 1)) (by ring) (by ring), mulTail_hom]
  simp only [Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight]

/-- **The right-hand side of the square at the indices `(n, m + 1)`**, cut down by `mulHead` and
`mulTail` to the right-hand side of the square at the indices `(n, m)` whiskered by `L^{⊗ a}`.
The inputs are the case of the indices `(m, 1)` and `monoidalStep'`. -/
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
  exact monoidalStep' (scaledIso β n).hom (scaledIso β m).hom (scaledIso β 1).hom
    (mulPairIso L' (degMul (show m + 1 = m + 1 from rfl) a')).hom
    (mulPairIso L' (degMul (show n + m = n + m from rfl) a')).hom
    (mulPairIso L' (degMul (show n + (m + 1) = n + (m + 1) from rfl) a')).hom
    (mulPairIso L' (degMul (show n + m + 1 = n + (m + 1) by ring) a')).hom
    (mulPairIso_assoc' L' (degMul (show n + m = n + m from rfl) a')
      (degMul (show m + 1 = m + 1 from rfl) a')
      (degMul (show n + m + 1 = n + (m + 1) by ring) a')
      (degMul (show n + (m + 1) = n + (m + 1) from rfl) a'))

/-- **The inductive step, upwards.** -/
theorem mulCompat_succ {n m s s' : ℤ} (hs : n + m = s) (hs' : n + (m + 1) = s')
    (h : MulCompat β n m s) : MulCompat β n (m + 1) s' := by
  subst hs
  subst hs'
  intro hh
  refine (Iso.cancel_iso_hom_left (mulHead L a n m) _ _).mp ?_
  rw [mulHead_hom]
  simp only [Category.assoc]
  rw [mulCompat_lhs, mulCompat_rhs, h rfl]

/-- Two morphisms that agree after right whiskering by an invertible module are equal. -/
private theorem eq_of_whiskerRight_eq
    {M N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    (X : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) X]
    {g g' : M ⟶ N} (h : g ▷ X = g' ▷ X) : g = g' :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
      ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        T.toRingedSpace.presheaf (forget₂ CommRingCat RingCat)
        (isSheafStruct T)⟩).flip.obj X).map_injective
    ((bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T) g X).trans
      (h.trans (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T) g' X).symm))

/-- **The inductive step, downwards.** This is the direction that reaches the non-positive
indices, and it is where the invertibility of `L^{⊗ a}` is used: the two sides of the square at
the indices `(n, m)` become equal after tensoring on the right by `L^{⊗ a}`, and tensoring by an
invertible module is an equivalence, hence faithful. -/
theorem mulCompat_of_succ {n m s s' : ℤ} (hs : n + m = s) (hs' : n + (m + 1) = s')
    (h : MulCompat β n (m + 1) s') : MulCompat β n m s := by
  subst hs
  subst hs'
  intro hh
  have h2 := congrArg (fun z => (mulHead L a n m).hom ≫ z) (h rfl)
  rw [mulHead_hom] at h2
  simp only [Category.assoc] at h2
  rw [mulCompat_lhs, mulCompat_rhs] at h2
  exact eq_of_whiskerRight_eq ((laurent L).piece (1 * a))
    ((Iso.cancel_iso_hom_right _ _ (mulTail β n m)).mp h2)

/-- **Multiplicativity at the indices `(n, 0)`** — the anchor of the induction, obtained from the
case of the indices `(n, 1)` read down one step. -/
theorem mulCompat_zero (n s : ℤ) (hs : n + 0 = s) : MulCompat β n 0 s :=
  mulCompat_of_succ β (m := 0) hs (show n + (0 + 1) = n + 1 by ring)
    (mulCompat_one β n (n + 1) rfl)

/-- **The comparison `L^{⊗ n a} ≅ (L')^{⊗ n a'}` is multiplicative at every pair of integer
indices**, negative ones included. The induction is on the second index, in both directions out
of the index `0`. -/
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

/-! ### Reindexing, and an isomorphism of the unit object which is multiplicative -/

section Transport

variable (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]

/-- **The homogeneous multiplication of the Laurent algebra in the bidegree `(0, 0)` is the right
unitor** of Tag 01CA: the unit law of Tag 01CU, with the transport of the total degree `0 + 0` to
`0` the identity. -/
theorem mulIso_zero_zero : (mulIso M 0 0).hom = (ρ_ ((laurent M).piece 0)).hom :=
  (Category.comp_id _).symm.trans (mulIso_zero_right M 0)

end Transport

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

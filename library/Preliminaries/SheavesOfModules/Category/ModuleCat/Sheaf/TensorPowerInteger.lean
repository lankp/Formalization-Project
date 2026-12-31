/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerInteger.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Pullback
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# The canonical multiplication on the integer tensor powers of an invertible object

## Main definitions

* `DCAG.MonoidalCategory.tensorRightMapIso`: Transport of right-tensoring along an isomorphism of
  the tensor factor.
* `DCAG.MonoidalCategory.cancelRightEquiv`: Cancellation of an equivalence composed on the right.
* `DCAG.MonoidalCategory.tensorRightEquiv`: the autoequivalence given by tensoring on the right by
  an invertible object.
* `DCAG.MonoidalCategory.pow`: the `n`th tensor power of an invertible object, for `n : ℤ`.
* `DCAG.MonoidalCategory.powSuccFunctorIso`: the successor comparison `(e ^ n).functor ⋙ - ⊗ L ≅ (e
  ^ p).functor` for the iterated autoequivalence `e = tensorRightEquiv L`, where `n + 1 = p`.
* `DCAG.MonoidalCategory.powSuccIso`: the successor comparison for tensor powers.
* `DCAG.MonoidalCategory.powStepIso`: tensoring on the right by `L^{⊗ (n+1)}` is tensoring by `L^{⊗
  n}` and then by `L`.
* `DCAG.MonoidalCategory.powFunctorIsoNat`: the comparison `(e ^ k).functor ≅ - ⊗ L^{⊗ k}` at a
  natural exponent `k`, where `e = tensorRightEquiv L`.
* `DCAG.MonoidalCategory.powFunctorIsoPred`: One step down in the exponent, by cancelling the
  equivalence `- ⊗ L`.
* `DCAG.MonoidalCategory.powFunctorIsoNegSucc`: the comparison `(e ^ n).functor ≅ - ⊗ L^{⊗ n}` at a
  negative exponent `n = -(k + 1)`, where `e = tensorRightEquiv L`.
* `DCAG.MonoidalCategory.powFunctorIso`: tensoring `n` times by `L` is tensoring once by `L^{⊗ n}`.
* `DCAG.MonoidalCategory.powFunctorIsoApp`: `powFunctorIso` evaluated at an object, with its target
  written as a tensor product.
* `DCAG.MonoidalCategory.powAddIso`: the addition law for the iterated autoequivalence, evaluated at
  the unit.
* `DCAG.MonoidalCategory.mul`: the multiplication isomorphism of the integer tensor powers.
* `DCAG.MonoidalCategory.powOneIso`: the first tensor power is `L`, via the left unit constraint.
* `DCAG.MonoidalCategory.powRightUnitor`: the right unit constraint, with the unit written as the
  zeroth tensor power.
* `DCAG.MonoidalCategory.powLeftUnitor`: the left unit constraint, with the unit written as the
  zeroth tensor power.
* `DCAG.MonoidalCategory.powAppOne`: `powFunctorIso` at the exponent one, with its source written as
  a tensor product.
* `DCAG.MonoidalCategory.powAppUnit`: `powFunctorIso` at the tensor unit, with its source written as
  the tensor power.
* `DCAG.MonoidalCategory.powAddZeroLeftIso`: the addition law at left exponent zero, with both ends
  written as the tensor power.
* `DCAG.MonoidalCategory.mulConj`: the multiplication, conjugated into a comparison of the two
  right-tensor functors.
* `DCAG.MonoidalCategory.mulFunctorConj`: the addition law for the iterated autoequivalence,
  conjugated the same way.
* `DCAG.MonoidalCategory.mulConjStep`: the conjugation by which the two sides of the key
  compatibility both recurse.

## Main results

* `DCAG.MonoidalCategory.tensorRightMapIso_hom_app`: the component of `tensorRightMapIso i` at `X`
  is `X ◁ i.hom`.
* `DCAG.MonoidalCategory.tensorRightMapIso_inv_app`: the inverse component of `tensorRightMapIso i`
  at `X` is `X ◁ i.inv`.
* `DCAG.MonoidalCategory.map_cancelRightEquiv_hom_app`: Applying `F` to a component of
  `cancelRightEquiv F i` recovers the component of `i`.
* `DCAG.MonoidalCategory.isoWhiskerRight_cancelRightEquiv`: Whiskering `cancelRightEquiv F i` on the
  right by `F` recovers `i`.
* `DCAG.MonoidalCategory.pow_functor_congr`: equal autoequivalences have equal integer powers.
* `DCAG.MonoidalCategory.powFunctorIso_succ`: the uniform recursion for `powFunctorIso`, valid at
  every integer exponent.
* `DCAG.MonoidalCategory.powAppOne_eq`: the first-power comparison: `L^{⊗ 1}` sits inside the tensor
  product via the left unit constraint of `L`.
* `DCAG.MonoidalCategory.mul_zero_right`: multiplication by the zeroth power on the right is the
  right unit constraint.
* `DCAG.MonoidalCategory.mul_one_right_eq`: multiplication by the first power, unfolded as
  `powAppOne` followed by the successor comparison.
* `DCAG.MonoidalCategory.mul_one_right`: multiplication by the first power is the successor
  comparison of the defining iteration.
* `DCAG.MonoidalCategory.leftUnitor_powSucc`: the left unit constraint of a tensor power through the
  successor comparison.
* `DCAG.MonoidalCategory.powAddZeroLeftIso_eq`: the addition law at left exponent zero is the
  identity isomorphism.
* `DCAG.MonoidalCategory.mul_zero_left_eq`: multiplication by the zeroth power on the left, unfolded
  as the inverse of `powAppUnit` followed by `powAddZeroLeftIso`.
* `DCAG.MonoidalCategory.mul_zero_left`: multiplication by the zeroth power on the left is the left
  unit constraint.
* `DCAG.MonoidalCategory.powFunctorIsoApp_succ_inv`: the component recursion for the inverse of
  `powFunctorIsoApp`.
* `DCAG.MonoidalCategory.powAdd_succ_right`: the recursion of the addition law in its right
  exponent.
* `DCAG.MonoidalCategory.conj_step_functor`: Pure coherence, with two generic morphisms: the
  conjugation identity behind the recursion of `mulFunctorConj`.
* `DCAG.MonoidalCategory.conj_step_mul`: Pure coherence, with two generic morphisms: the conjugation
  identity behind the recursion of `mulConj`.
* `DCAG.MonoidalCategory.powAdd_zero_right_app`: the component of the addition law at right exponent
  zero is the identity.
* `DCAG.MonoidalCategory.powFunctorIsoApp_inv_naturality`: Naturality of the inverse of
  `powFunctorIsoApp` in the object.
* `DCAG.MonoidalCategory.powAdd_assoc_app`: the cocycle identity
  `CategoryTheory.Equivalence.powAdd_assoc`, evaluated at an object.
* `DCAG.MonoidalCategory.powAddIso_assoc`: the cocycle identity for the addition law, evaluated at
  the unit.
* `DCAG.MonoidalCategory.mulConj_succ`: the recursion of `mulConj` in its right exponent.
* `DCAG.MonoidalCategory.mulFunctorConj_succ`: the recursion of `mulFunctorConj` in its right
  exponent.
* `DCAG.MonoidalCategory.mulConj_eq`: the key compatibility.
* `DCAG.MonoidalCategory.mul_assoc`: Associativity of the canonical multiplication, against the
  associativity constraint of the monoidal category.
* `DCAG.SheafOfModules.TensorPower.tensorRightFunctor_eq`: the right-tensor functor is that of the
  monoidal structure.
* `DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRight_iff`: tensoring on the right by `L` is
  an equivalence if and only if `L` is invertible in the monoidal category.
* `DCAG.SheafOfModules.TensorPower.tensorPower_eq_pow`: the integer tensor powers of `L` are those
  of the invertible object `L` of the monoidal category.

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

/-- Transport of right-tensoring along an isomorphism of the tensor factor. -/
noncomputable def tensorRightMapIso {A B : D} (i : A ≅ B) :
    CategoryTheory.MonoidalCategory.tensorRight A ≅ CategoryTheory.MonoidalCategory.tensorRight B :=
  (tensoringRight D).mapIso i

/-- The component of `tensorRightMapIso i` at `X` is `X ◁ i.hom`. -/
@[simp]
theorem tensorRightMapIso_hom_app {A B : D} (i : A ≅ B) (X : D) :
    (tensorRightMapIso i).hom.app X = X ◁ i.hom := rfl

/-- The inverse component of `tensorRightMapIso i` at `X` is `X ◁ i.inv`. -/
@[simp]
theorem tensorRightMapIso_inv_app {A B : D} (i : A ≅ B) (X : D) :
    (tensorRightMapIso i).inv.app X = X ◁ i.inv := rfl

omit [MonoidalCategory D] in
/-- Cancellation of an equivalence composed on the right. -/
noncomputable def cancelRightEquiv (F : D ⥤ D) [F.IsEquivalence] {P Q : D ⥤ D}
    (i : P ⋙ F ≅ Q ⋙ F) : P ≅ Q :=
  NatIso.ofComponents (fun X ↦ F.preimageIso (i.app X))
    (fun {X Y} f ↦ F.map_injective (by
      rw [F.map_comp, F.map_comp, Functor.preimageIso_hom,
        Functor.preimageIso_hom, Functor.map_preimage, Functor.map_preimage]
      exact i.hom.naturality f))

omit [MonoidalCategory D] in
/-- Applying `F` to a component of `cancelRightEquiv F i` recovers the component of `i`. -/
@[simp]
theorem map_cancelRightEquiv_hom_app (F : D ⥤ D) [F.IsEquivalence] {P Q : D ⥤ D}
    (i : P ⋙ F ≅ Q ⋙ F) (X : D) :
    F.map ((cancelRightEquiv F i).hom.app X) = i.hom.app X :=
  F.map_preimage (i.app X).hom

omit [MonoidalCategory D] in
/-- Whiskering `cancelRightEquiv F i` on the right by `F` recovers `i`. -/
theorem isoWhiskerRight_cancelRightEquiv (F : D ⥤ D) [F.IsEquivalence] {P Q : D ⥤ D}
    (i : P ⋙ F ≅ Q ⋙ F) :
    Functor.isoWhiskerRight (cancelRightEquiv F i) F = i := by
  ext X
  exact map_cancelRightEquiv_hom_app F i X

omit [MonoidalCategory D] in
/-- Equal autoequivalences have equal integer powers. -/
theorem pow_functor_congr {F G : D ⥤ D} [F.IsEquivalence] [G.IsEquivalence] (h : F = G) (n : ℤ) :
    (F.asEquivalence ^ n).functor = (G.asEquivalence ^ n).functor := by
  subst h
  rfl

section Pow

variable (L : D) [(CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence]

/-- The autoequivalence given by tensoring on the right by an invertible object. -/
noncomputable abbrev tensorRightEquiv : D ≌ D :=
  (CategoryTheory.MonoidalCategory.tensorRight L).asEquivalence

/-- The `n`th tensor power of an invertible object, for `n : ℤ`. -/
noncomputable def pow (n : ℤ) : D := ((tensorRightEquiv L) ^ n).functor.obj (𝟙_ D)

/-- The successor comparison `(e ^ n).functor ⋙ - ⊗ L ≅ (e ^ p).functor` for the iterated
autoequivalence `e = tensorRightEquiv L`, where `n + 1 = p`. -/
noncomputable def powSuccFunctorIso (n p : ℤ) (h : n + 1 = p) :
    ((tensorRightEquiv L) ^ n).functor ⋙ CategoryTheory.MonoidalCategory.tensorRight L ≅
      ((tensorRightEquiv L) ^ p).functor :=
  CategoryTheory.Equivalence.powSucc (tensorRightEquiv L) n p h

/-- The successor comparison for tensor powers. -/
noncomputable def powSuccIso (n p : ℤ) (h : n + 1 = p) : pow L n ⊗ L ≅ pow L p :=
  (powSuccFunctorIso L n p h).app (𝟙_ D)

/-- Tensoring on the right by `L^{⊗ (n+1)}` is tensoring by `L^{⊗ n}` and then by `L`. -/
noncomputable def powStepIso (n p : ℤ) (h : n + 1 = p) :
    CategoryTheory.MonoidalCategory.tensorRight (pow L p) ≅
      CategoryTheory.MonoidalCategory.tensorRight (pow L n) ⋙
        CategoryTheory.MonoidalCategory.tensorRight L :=
  (tensorRightMapIso (powSuccIso L n p h)).symm ≪≫ tensorRightTensor (pow L n) L

/-- The comparison `(e ^ k).functor ≅ - ⊗ L^{⊗ k}` at a natural exponent `k`, where `e =
tensorRightEquiv L`. -/
noncomputable def powFunctorIsoNat : (k : ℕ) →
    (((tensorRightEquiv L) ^ (Int.ofNat k)).functor ≅
      CategoryTheory.MonoidalCategory.tensorRight (pow L (Int.ofNat k)))
  | 0 => (rightUnitorNatIso D).symm
  | k + 1 =>
      (powSuccFunctorIso L (Int.ofNat k) (Int.ofNat (k + 1)) rfl).symm ≪≫
        Functor.isoWhiskerRight (powFunctorIsoNat k)
          (CategoryTheory.MonoidalCategory.tensorRight L) ≪≫
        (powStepIso L (Int.ofNat k) (Int.ofNat (k + 1)) rfl).symm

/-- One step down in the exponent, by cancelling the equivalence `- ⊗ L`. -/
noncomputable def powFunctorIsoPred (n p : ℤ) (h : n + 1 = p)
    (x : ((tensorRightEquiv L) ^ p).functor ≅
      CategoryTheory.MonoidalCategory.tensorRight (pow L p)) :
    ((tensorRightEquiv L) ^ n).functor ≅ CategoryTheory.MonoidalCategory.tensorRight (pow L n) :=
  cancelRightEquiv (CategoryTheory.MonoidalCategory.tensorRight L)
    (powSuccFunctorIso L n p h ≪≫ x ≪≫ powStepIso L n p h)

/-- The comparison `(e ^ n).functor ≅ - ⊗ L^{⊗ n}` at a negative exponent `n = -(k + 1)`, where `e =
tensorRightEquiv L`. -/
noncomputable def powFunctorIsoNegSucc : (k : ℕ) →
    (((tensorRightEquiv L) ^ (Int.negSucc k)).functor ≅
      CategoryTheory.MonoidalCategory.tensorRight (pow L (Int.negSucc k)))
  | 0 => powFunctorIsoPred L (Int.negSucc 0) (Int.ofNat 0) rfl (powFunctorIsoNat L 0)
  | k + 1 =>
      powFunctorIsoPred L (Int.negSucc (k + 1)) (Int.negSucc k) rfl (powFunctorIsoNegSucc k)

/-- Tensoring `n` times by `L` is tensoring once by `L^{⊗ n}`. -/
noncomputable def powFunctorIso : (n : ℤ) →
    (((tensorRightEquiv L) ^ n).functor ≅ CategoryTheory.MonoidalCategory.tensorRight (pow L n))
  | Int.ofNat k => powFunctorIsoNat L k
  | Int.negSucc k => powFunctorIsoNegSucc L k

/-- The uniform recursion for `powFunctorIso`, valid at every integer exponent. -/
theorem powFunctorIso_succ (n p : ℤ) (h : n + 1 = p) :
    powFunctorIso L p =
      (powSuccFunctorIso L n p h).symm ≪≫
        Functor.isoWhiskerRight (powFunctorIso L n)
          (CategoryTheory.MonoidalCategory.tensorRight L) ≪≫
        (powStepIso L n p h).symm := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by lia⟩
    obtain rfl : p = ((k + 1 : ℕ) : ℤ) := by lia
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = Int.negSucc k := ⟨(-n - 1).toNat, by lia⟩
    have hp : powFunctorIso L (Int.negSucc k) =
        powFunctorIsoPred L (Int.negSucc k) p h (powFunctorIso L p) := by
      cases k with
      | zero =>
          obtain rfl : p = (0 : ℤ) := by lia
          rfl
      | succ j =>
          obtain rfl : p = Int.negSucc j := by lia
          rfl
    rw [hp, powFunctorIsoPred, isoWhiskerRight_cancelRightEquiv]
    simp [Iso.trans_assoc]

/-- `powFunctorIso` evaluated at an object, with its target written as a tensor product. -/
noncomputable def powFunctorIsoApp (m : ℤ) (X : D) :
    ((tensorRightEquiv L) ^ m).functor.obj X ≅ X ⊗ pow L m :=
  (powFunctorIso L m).app X

/-- The addition law for the iterated autoequivalence, evaluated at the unit. -/
noncomputable def powAddIso (n m p : ℤ) (h : n + m = p) :
    ((tensorRightEquiv L) ^ m).functor.obj (pow L n) ≅ pow L p :=
  (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) n m p h).app (𝟙_ D)

/-- The multiplication isomorphism of the integer tensor powers. -/
noncomputable def mul (n m p : ℤ) (h : n + m = p) : pow L n ⊗ pow L m ≅ pow L p :=
  (powFunctorIsoApp L m (pow L n)).symm ≪≫ powAddIso L n m p h

/-! ### The unit constraints in the degrees `0` and `1`

`pow L 0` is `𝟙_ D` and `pow L 1` is `𝟙_ D ⊗ L` by unfolding, not syntactically; the constraints are
named with their types in terms of `pow`. -/

/-- The first tensor power is `L`, via the left unit constraint. -/
noncomputable def powOneIso : pow L 1 ≅ L := λ_ L

/-- The right unit constraint, with the unit written as the zeroth tensor power. -/
noncomputable def powRightUnitor (X : D) : X ⊗ pow L 0 ≅ X := ρ_ X

/-- The left unit constraint, with the unit written as the zeroth tensor power. -/
noncomputable def powLeftUnitor (X : D) : pow L 0 ⊗ X ≅ X := λ_ X

/-- `powFunctorIso` at the exponent one, with its source written as a tensor product. -/
noncomputable def powAppOne (X : D) : X ⊗ L ≅ X ⊗ pow L 1 := powFunctorIsoApp L 1 X

/-! ### The component recursion -/

/-- The component form of the uniform recursion for `powFunctorIso`. -/
theorem powFunctorIsoApp_succ_hom (n p : ℤ) (h : n + 1 = p) (X : D) :
    (powFunctorIsoApp L p X).hom =
      (powSuccFunctorIso L n p h).inv.app X ≫ ((powFunctorIsoApp L n X).hom ▷ L) ≫
        (α_ X (pow L n) L).hom ≫ (X ◁ (powSuccIso L n p h).hom) := by
  rw [powFunctorIsoApp, powFunctorIso_succ L n p h, powStepIso]
  simp [powFunctorIsoApp]

/-- The first-power comparison: `L^{⊗ 1}` sits inside the tensor product via the left unit
constraint of `L`. -/
theorem powAppOne_eq (X : D) : powAppOne L X = whiskerLeftIso X (powOneIso L).symm := by
  apply Iso.ext
  change (powFunctorIsoApp L 1 X).hom = X ◁ (powOneIso L).inv
  refine (powFunctorIsoApp_succ_hom L 0 1 rfl X).trans ?_
  change 𝟙 (X ⊗ L) ≫ ((ρ_ X).inv ▷ L) ≫ (α_ X (𝟙_ D) L).hom ≫ (X ◁ 𝟙 (𝟙_ D ⊗ L)) =
    X ◁ (λ_ L).inv
  monoidal

/-! ### The unit normalisations -/

/-- The addition law at right exponent zero is the identity. -/
theorem powAddIso_zero_right_hom (n : ℤ) (h : n + 0 = n) :
    (powAddIso L n 0 n h).hom = 𝟙 (pow L n) :=
  (NatTrans.congr_app (congrArg Iso.hom
    (CategoryTheory.Equivalence.powAdd_zero_right (tensorRightEquiv L) n)) (𝟙_ D)).trans rfl

/-- The addition law at left exponent zero is the identity. -/
theorem powAddIso_zero_left_hom (n : ℤ) (h : 0 + n = n) :
    (powAddIso L 0 n n h).hom = 𝟙 (pow L n) :=
  (NatTrans.congr_app (congrArg Iso.hom
    (CategoryTheory.Equivalence.powAdd_zero_left (tensorRightEquiv L) n)) (𝟙_ D)).trans rfl

/-- Multiplication by the zeroth power on the right is the right unit constraint. -/
theorem mul_zero_right (n : ℤ) (h : n + 0 = n) :
    mul L n 0 n h = powRightUnitor L (pow L n) := by
  apply Iso.ext
  change (powRightUnitor L (pow L n)).hom ≫ (powAddIso L n 0 n h).hom =
    (powRightUnitor L (pow L n)).hom
  rw [powAddIso_zero_right_hom]
  simp

/-- Multiplication by the first power, unfolded as `powAppOne` followed by the successor comparison.
-/
theorem mul_one_right_eq (n p : ℤ) (h : n + 1 = p) :
    mul L n 1 p h = (powAppOne L (pow L n)).symm ≪≫ powSuccIso L n p h := rfl

/-- Multiplication by the first power is the successor comparison of the defining iteration. -/
theorem mul_one_right (n p : ℤ) (h : n + 1 = p) :
    mul L n 1 p h = whiskerLeftIso (pow L n) (powOneIso L) ≪≫ powSuccIso L n p h := by
  rw [mul_one_right_eq, powAppOne_eq]
  apply Iso.ext
  simp

/-- `powFunctorIso` at the tensor unit, with its source written as the tensor power. -/
noncomputable def powAppUnit (n : ℤ) : pow L n ≅ pow L 0 ⊗ pow L n :=
  powFunctorIsoApp L n (pow L 0)

/-- The recursion for the component at the tensor unit. -/
theorem powAppUnit_succ_hom (n p : ℤ) (h : n + 1 = p) :
    (powAppUnit L p).hom =
      (powSuccIso L n p h).inv ≫ ((powAppUnit L n).hom ▷ L) ≫
        (α_ (pow L 0) (pow L n) L).hom ≫ (pow L 0 ◁ (powSuccIso L n p h).hom) :=
  powFunctorIsoApp_succ_hom L n p h (pow L 0)

/-- The left unit constraint of a tensor power through the successor comparison. -/
theorem leftUnitor_powSucc (n p : ℤ) (h : n + 1 = p) :
    ((powLeftUnitor L (pow L n)).inv ▷ L) ≫ (α_ (pow L 0) (pow L n) L).hom ≫
        (pow L 0 ◁ (powSuccIso L n p h).hom) =
      (powSuccIso L n p h).hom ≫ (powLeftUnitor L (pow L p)).inv := by
  change ((λ_ (pow L n)).inv ▷ L) ≫ (α_ (𝟙_ D) (pow L n) L).hom ≫
      (𝟙_ D ◁ (powSuccIso L n p h).hom) = (powSuccIso L n p h).hom ≫ (λ_ (pow L p)).inv
  simp only [MonoidalCategory.leftUnitor_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.leftUnitor_inv_naturality]

/-- The left unit normalisation at the exponent `p = n + 1` is equivalent to the one at `n`. -/
private theorem powAppUnit_hom_iff (n p : ℤ) (h : n + 1 = p) :
    (powAppUnit L p).hom = (powLeftUnitor L (pow L p)).inv ↔
      (powAppUnit L n).hom = (powLeftUnitor L (pow L n)).inv := by
  have key := leftUnitor_powSucc L n p h
  rw [powAppUnit_succ_hom L n p h]
  constructor
  · intro H
    apply (CategoryTheory.MonoidalCategory.tensorRight L).map_injective
    change (powAppUnit L n).hom ▷ L = (powLeftUnitor L (pow L n)).inv ▷ L
    rw [← cancel_mono ((α_ (pow L 0) (pow L n) L).hom ≫ (pow L 0 ◁ (powSuccIso L n p h).hom)),
      key, ← H, Iso.hom_inv_id_assoc]
  · intro H
    rw [H, key]
    simp

/-- The left unit normalisation, in its functorial form: `powFunctorIso` at the tensor unit is the
inverse of the left unit constraint of the tensor power. -/
theorem powAppUnit_hom (n : ℤ) :
    (powAppUnit L n).hom = (powLeftUnitor L (pow L n)).inv := by
  induction n using Int.induction_on with
  | zero =>
      change (ρ_ (𝟙_ D)).inv = (λ_ (𝟙_ D)).inv
      exact MonoidalCategory.unitors_inv_equal.symm
  | succ i ih =>
      exact (powAppUnit_hom_iff L i (i + 1) rfl).2 ih
  | pred i ih => exact (powAppUnit_hom_iff L (-(i : ℤ) - 1) (-(i : ℤ)) (by lia)).1 ih

/-- The addition law at left exponent zero, with both ends written as the tensor power. -/
noncomputable def powAddZeroLeftIso (n : ℤ) (h : 0 + n = n) : pow L n ≅ pow L n :=
  powAddIso L 0 n n h

/-- The addition law at left exponent zero is the identity isomorphism. -/
theorem powAddZeroLeftIso_eq (n : ℤ) (h : 0 + n = n) : powAddZeroLeftIso L n h = Iso.refl _ :=
  Iso.ext (powAddIso_zero_left_hom L n h)

/-- Multiplication by the zeroth power on the left, unfolded as the inverse of `powAppUnit` followed
by `powAddZeroLeftIso`. -/
theorem mul_zero_left_eq (n : ℤ) (h : 0 + n = n) :
    mul L 0 n n h = (powAppUnit L n).symm ≪≫ powAddZeroLeftIso L n h := rfl

/-- Multiplication by the zeroth power on the left is the left unit constraint. -/
theorem mul_zero_left (n : ℤ) (h : 0 + n = n) :
    mul L 0 n n h = powLeftUnitor L (pow L n) := by
  rw [mul_zero_left_eq, powAddZeroLeftIso_eq, Iso.trans_refl]
  apply Iso.ext
  change (powAppUnit L n).inv = (powLeftUnitor L (pow L n)).hom
  rw [← cancel_epi (powAppUnit L n).hom, Iso.hom_inv_id, powAppUnit_hom]
  simp

/-! ### The one-step recursion for the multiplication -/

/-- The component recursion for the inverse of `powFunctorIsoApp`. -/
theorem powFunctorIsoApp_succ_inv (n p : ℤ) (h : n + 1 = p) (X : D) :
    (powFunctorIsoApp L p X).inv =
      (X ◁ (powSuccIso L n p h).inv) ≫ (α_ X (pow L n) L).inv ≫
        ((powFunctorIsoApp L n X).inv ▷ L) ≫ (powSuccFunctorIso L n p h).hom.app X := by
  rw [← cancel_epi (powFunctorIsoApp L p X).hom, Iso.hom_inv_id,
    powFunctorIsoApp_succ_hom L n p h X]
  simp

/-- The recursion of the addition law in its right exponent. -/
theorem powAdd_succ_right (m k t k' t' : ℤ) (h : m + k = t) (hk : k + 1 = k')
    (ht : t + 1 = t') (X : D) :
    ((CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k t h).hom.app X ▷ L) ≫
        (powSuccFunctorIso L t t' ht).hom.app X =
      (powSuccFunctorIso L k k' hk).hom.app (((tensorRightEquiv L) ^ m).functor.obj X) ≫
        (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k' t'
          (by lia)).hom.app X := by
  have hassoc := CategoryTheory.Equivalence.powAdd_assoc (tensorRightEquiv L) m k 1 t k' t' h hk ht
  exact NatTrans.congr_app (congrArg Iso.hom hassoc) X

/-- The inverted form of `powAdd_succ_right`: the addition law at right exponent `k + 1`. -/
private theorem powAdd_succ_right_inv_app (m k t k' t' : ℤ) (h : m + k = t) (hk : k + 1 = k')
    (ht : t + 1 = t') (X : D) :
    (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k' t' (by lia)).hom.app X =
      (powSuccFunctorIso L k k' hk).inv.app (((tensorRightEquiv L) ^ m).functor.obj X) ≫
        ((CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k t h).hom.app X ▷ L) ≫
          (powSuccFunctorIso L t t' ht).hom.app X := by
  rw [powAdd_succ_right L m k t k' t' h hk ht X, ← Category.assoc, Iso.inv_hom_id_app,
    Category.id_comp]

/-- The forward map of the multiplication is the inverse of `powFunctorIsoApp` followed by the
addition law. -/
theorem mul_hom (n m p : ℤ) (h : n + m = p) :
    (mul L n m p h).hom = (powFunctorIsoApp L m (pow L n)).inv ≫ (powAddIso L n m p h).hom := rfl

/-- The recursion of the multiplication in its right exponent. -/
theorem mul_succ_hom (m k t k' t' : ℤ) (h : m + k = t) (hk : k + 1 = k') (ht : t + 1 = t') :
    (mul L m k' t' (by lia)).hom =
      (pow L m ◁ (powSuccIso L k k' hk).inv) ≫ (α_ (pow L m) (pow L k) L).inv ≫
        ((mul L m k t h).hom ▷ L) ≫ (powSuccIso L t t' ht).hom := by
  have hP : (powAddIso L m k' t' (by lia)).hom =
      (powSuccFunctorIso L k k' hk).inv.app (pow L m) ≫
        ((powAddIso L m k t h).hom ▷ L) ≫ (powSuccIso L t t' ht).hom :=
    powAdd_succ_right_inv_app L m k t k' t' h hk ht (𝟙_ D)
  rw [mul_hom L m k' t', powFunctorIsoApp_succ_inv L k k' hk (pow L m), hP, mul_hom L m k t h]
  simp

/-! ### The key compatibility, and associativity -/
omit [(CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence] in
/-- Pure coherence, with two generic morphisms: the conjugation identity behind the recursion of
`mulFunctorConj`. -/
@[reassoc]
theorem conj_step_functor {W Y A B' : D} (g : W ⟶ Y) (f : B' ⟶ A ⊗ L) :
    (g ▷ B') ≫ (Y ◁ f) ≫ (α_ Y A L).inv =
      (W ◁ f) ≫ (α_ W A L).inv ≫ ((g ▷ A) ▷ L) := by
  rw [← whisker_exchange_assoc, MonoidalCategory.associator_inv_naturality_left]

omit [(CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence] in
/-- Pure coherence, with two generic morphisms: the conjugation identity behind the recursion of
`mulConj`. -/
@[reassoc]
theorem conj_step_mul {X B A A' T : D} (f : A' ⟶ A ⊗ L) (u : B ⊗ A ⟶ T) :
    (α_ X B A').hom ≫ (X ◁ (B ◁ f)) ≫ (X ◁ (α_ B A L).inv) ≫ (X ◁ (u ▷ L)) ≫
        (α_ X T L).inv =
      ((X ⊗ B) ◁ f) ≫ (α_ (X ⊗ B) A L).inv ≫ ((α_ X B A).hom ▷ L) ≫ ((X ◁ u) ▷ L) := by
  monoidal

/-- The component of the addition law at right exponent zero is the identity. -/
theorem powAdd_zero_right_app (m : ℤ) (h : m + 0 = m) (X : D) :
    (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m 0 m h).hom.app X = 𝟙 _ :=
  (NatTrans.congr_app (congrArg Iso.hom
    (CategoryTheory.Equivalence.powAdd_zero_right (tensorRightEquiv L) m)) X).trans rfl

/-- Naturality of the inverse of `powFunctorIsoApp` in the object. -/
@[reassoc]
theorem powFunctorIsoApp_inv_naturality (k : ℤ) {Y Z : D} (f : Y ⟶ Z) :
    (f ▷ pow L k) ≫ (powFunctorIsoApp L k Z).inv =
      (powFunctorIsoApp L k Y).inv ≫ ((tensorRightEquiv L) ^ k).functor.map f :=
  (powFunctorIso L k).inv.naturality f

/-- The cocycle identity `CategoryTheory.Equivalence.powAdd_assoc`, evaluated at an object. -/
theorem powAdd_assoc_app (n m k p t s : ℤ) (h₁ : n + m = p) (h₂ : m + k = t) (h₃ : p + k = s)
    (X : D) :
    ((tensorRightEquiv L) ^ k).functor.map
          ((CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) n m p h₁).hom.app X) ≫
        (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) p k s h₃).hom.app X =
      (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k t h₂).hom.app
          (((tensorRightEquiv L) ^ n).functor.obj X) ≫
        (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) n t s (by lia)).hom.app X :=
  NatTrans.congr_app (congrArg Iso.hom
    (CategoryTheory.Equivalence.powAdd_assoc (tensorRightEquiv L) n m k p t s h₁ h₂ h₃)) X

/-- The cocycle identity for the addition law, evaluated at the unit. -/
theorem powAddIso_assoc (n m k p t s : ℤ) (h₁ : n + m = p) (h₂ : m + k = t) (h₃ : p + k = s) :
    ((tensorRightEquiv L) ^ k).functor.map (powAddIso L n m p h₁).hom ≫
        (powAddIso L p k s h₃).hom =
      (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k t h₂).hom.app (pow L n) ≫
        (powAddIso L n t s (by lia)).hom :=
  powAdd_assoc_app L n m k p t s h₁ h₂ h₃ (𝟙_ D)

/-- The multiplication, conjugated into a comparison of the two right-tensor functors. -/
noncomputable def mulConj (m k t : ℤ) (h : m + k = t) (X : D) :
    (X ⊗ pow L m) ⊗ pow L k ⟶ ((tensorRightEquiv L) ^ t).functor.obj X :=
  (α_ X (pow L m) (pow L k)).hom ≫ (X ◁ (mul L m k t h).hom) ≫ (powFunctorIsoApp L t X).inv

/-- The addition law for the iterated autoequivalence, conjugated the same way. -/
noncomputable def mulFunctorConj (m k t : ℤ) (h : m + k = t) (X : D) :
    (X ⊗ pow L m) ⊗ pow L k ⟶ ((tensorRightEquiv L) ^ t).functor.obj X :=
  ((powFunctorIsoApp L m X).inv ▷ pow L k) ≫
    (powFunctorIsoApp L k (((tensorRightEquiv L) ^ m).functor.obj X)).inv ≫
      (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) m k t h).hom.app X

/-- The conjugation by which the two sides of the key compatibility both recurse. -/
noncomputable def mulConjStep (m k k' : ℤ) (hk : k + 1 = k') (X : D) :
    ((X ⊗ pow L m) ⊗ pow L k) ⊗ L ≅ (X ⊗ pow L m) ⊗ pow L k' :=
  α_ (X ⊗ pow L m) (pow L k) L ≪≫ whiskerLeftIso (X ⊗ pow L m) (powSuccIso L k k' hk)

/-- The recursion of `mulConj` in its right exponent. -/
theorem mulConj_succ (m k t k' t' : ℤ) (h : m + k = t) (hk : k + 1 = k') (ht : t + 1 = t')
    (X : D) :
    mulConj L m k' t' (by lia) X =
      (mulConjStep L m k k' hk X).inv ≫ (mulConj L m k t h X ▷ L) ≫
        (powSuccFunctorIso L t t' ht).hom.app X := by
  rw [mulConj, mul_succ_hom L m k t k' t' h hk ht, powFunctorIsoApp_succ_inv L t t' ht X,
    mulConjStep, mulConj]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← whiskerLeft_comp_assoc X (powSuccIso L t t' ht).hom (powSuccIso L t t' ht).inv,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, conj_step_mul_assoc]

/-- The recursion of `mulFunctorConj` in its right exponent. -/
theorem mulFunctorConj_succ (m k t k' t' : ℤ) (h : m + k = t) (hk : k + 1 = k')
    (ht : t + 1 = t') (X : D) :
    mulFunctorConj L m k' t' (by lia) X =
      (mulConjStep L m k k' hk X).inv ≫ (mulFunctorConj L m k t h X ▷ L) ≫
        (powSuccFunctorIso L t t' ht).hom.app X := by
  have hP' := powAdd_succ_right_inv_app L m k t k' t' h hk ht X
  rw [mulFunctorConj, hP',
    powFunctorIsoApp_succ_inv L k k' hk (((tensorRightEquiv L) ^ m).functor.obj X),
    mulConjStep, mulFunctorConj]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Category.assoc, comp_whiskerRight,
    Iso.hom_inv_id_app_assoc]
  rw [conj_step_functor_assoc]

/-- The key compatibility. -/
theorem mulConj_eq (m k : ℤ) : ∀ (t : ℤ) (h : m + k = t) (X : D),
    mulConj L m k t h X = mulFunctorConj L m k t h X := by
  induction k using Int.induction_on with
  | zero =>
      intro t h X
      obtain rfl : t = m := by lia
      have hz : (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) t 0 t h).hom.app X =
          𝟙 (((tensorRightEquiv L) ^ t).functor.obj X) :=
        powAdd_zero_right_app L t h X
      rw [mulConj, mulFunctorConj, mul_zero_right]
      change (α_ X (pow L t) (𝟙_ D)).hom ≫ (X ◁ (ρ_ (pow L t)).hom) ≫
          (powFunctorIsoApp L t X).inv =
        ((powFunctorIsoApp L t X).inv ▷ 𝟙_ D) ≫
          ((ρ_ (((tensorRightEquiv L) ^ t).functor.obj X)).hom ≫
            (CategoryTheory.Equivalence.powAdd (tensorRightEquiv L) t 0 t h).hom.app X)
      rw [hz, Category.comp_id]
      simp
  | succ i ih =>
      intro t' h X
      rw [mulConj_succ L m i (t' - 1) (i + 1) t' (by lia) rfl (by lia) X,
        mulFunctorConj_succ L m i (t' - 1) (i + 1) t' (by lia) rfl (by lia) X,
        ih (t' - 1) (by lia) X]
  | pred i ih =>
      intro t h X
      have key := ih (t + 1) (by lia) X
      rw [mulConj_succ L m (-(i : ℤ) - 1) t (-(i : ℤ)) (t + 1) h (by lia) rfl X,
        mulFunctorConj_succ L m (-(i : ℤ) - 1) t (-(i : ℤ)) (t + 1) h (by lia) rfl X] at key
      rw [Iso.cancel_iso_inv_left] at key
      rw [cancel_mono] at key
      exact (CategoryTheory.MonoidalCategory.tensorRight L).map_injective key

/-- Associativity of the canonical multiplication, against the associativity constraint of the
monoidal category. -/
theorem mul_assoc (n m k p t s : ℤ) (h₁ : n + m = p) (h₂ : m + k = t) (h₃ : p + k = s) :
    ((mul L n m p h₁).hom ▷ pow L k) ≫ (mul L p k s h₃).hom =
      (α_ (pow L n) (pow L m) (pow L k)).hom ≫ (pow L n ◁ (mul L m k t h₂).hom) ≫
        (mul L n t s (by lia)).hom := by
  have hK := mulConj_eq L m k t h₂ (pow L n)
  have hR : (α_ (pow L n) (pow L m) (pow L k)).hom ≫ (pow L n ◁ (mul L m k t h₂).hom) ≫
      (mul L n t s (by lia)).hom =
      mulConj L m k t h₂ (pow L n) ≫ (powAddIso L n t s (by lia)).hom := by
    rw [mulConj, mul_hom L n t s]
    simp only [Category.assoc]
  have hL : ((mul L n m p h₁).hom ▷ pow L k) ≫ (mul L p k s h₃).hom =
      mulFunctorConj L m k t h₂ (pow L n) ≫ (powAddIso L n t s (by lia)).hom := by
    rw [mul_hom L n m p, mul_hom L p k s, mulFunctorConj, comp_whiskerRight, Category.assoc,
      powFunctorIsoApp_inv_naturality_assoc]
    simp only [Category.assoc]
    rw [powAddIso_assoc L n m k p t s h₁ h₂ h₃]
  rw [hL, hR, hK]

end Pow

end DCAG.MonoidalCategory

namespace DCAG.SheafOfModules.TensorPower

open CategoryTheory MonoidalCategory DCAG.MonoidalCategory

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalCategory
attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- The right-tensor functor is that of the monoidal structure. -/
theorem tensorRightFunctor_eq : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj L =
    CategoryTheory.MonoidalCategory.tensorRight L := by
  refine CategoryTheory.Functor.ext (fun X ↦ rfl) (fun X Y f ↦ ?_)
  change ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).map f = 𝟙 _ ≫ (CategoryTheory.MonoidalCategory.tensorRight L).map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (DCAG.SheafOfModules.whiskerRight_eq_sheafify_map O hO f L).symm

/-- Tensoring on the right by `L` is an equivalence if and only if `L` is invertible in the monoidal
category. -/
theorem isEquivalence_tensorRight_iff :
    (CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence ↔
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
          L).IsEquivalence :=
  Iff.of_eq (congrArg Functor.IsEquivalence (tensorRightFunctor_eq O hO L)).symm

/-- The integer tensor powers of `L` are those of the invertible object `L` of the monoidal
category. -/
theorem tensorPower_eq_pow [((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
    [(CategoryTheory.MonoidalCategory.tensorRight L).IsEquivalence] (n : ℤ) :
    tensorPower O hO L n = pow L n :=
  congrArg (fun F ↦ Functor.obj F (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)))
    (@DCAG.MonoidalCategory.pow_functor_congr _ _ _ _ ‹_› ‹_› (tensorRightFunctor_eq O hO L) n)

end DCAG.SheafOfModules.TensorPower

end

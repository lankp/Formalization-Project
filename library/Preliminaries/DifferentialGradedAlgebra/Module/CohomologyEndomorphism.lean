/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/CohomologyEndomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleDefs
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyClassOfClosedMap
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory

/-!
# The map from the cohomology of `A` to the endomorphisms of a bimodule

Let `N` be a differential graded `(A, B)`-bimodule. A cocycle `a` of `A` of degree `k` acts on `N`
by a homomorphism `N → N[k]` of right differential graded `B`-modules, and boundaries act by
homomorphisms homotopic to zero. This gives the canonical map $$H^k(A) \longrightarrow \Hom_{D(B,
d)}(N, N[k]).$$

## Main definitions

* `DifferentialGraded.Bimodule.leftMultiplication`: the action of a homogeneous element of `A` as a
  homogeneous map
* `DifferentialGraded.Bimodule.cocycleAction`: the homomorphism `N → N[k]` of a cocycle
* `DifferentialGraded.Bimodule.cohomologyEndomorphismComparison`: the canonical map

## References

* [Stacks Project, Tag 09R9](https://stacks.math.columbia.edu/tag/09R9)
* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule CochainComplex.HomComplex

universe u

/- The underlying cochain complex is made locally reducible: the components of the left action
cochain are elements of `N.rightModule.toCochainComplex.X i`, which is the homogeneous piece
`N.rightModule.grading i` by definition but not reducibly so, and instance search and the
tactic-level type checks run below default transparency. -/
attribute [local implicit_reducible] DifferentialGradedModule.toCochainComplex

namespace DifferentialGraded.Bimodule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R} (N : Bimodule A B)

/-- Left multiplication by a homogeneous element of degree `k`, as a degree-`k` homogeneous right
`B`-linear endomorphism of the bimodule. -/
def leftMultiplication (k : ℤ) (a : A.grading k) :
    HomogeneousMap B N.rightModule N.rightModule k :=
  (N.leftAction.2 k a).choose

/-- On a homogeneous element, left multiplication is the corresponding component of the left
action cochain of the bimodule. -/
theorem leftMultiplication_apply (k p : ℤ) (a : A.grading k) (x : N.rightModule.grading p) :
    (N.leftMultiplication k a).1 x =
      ((show N.rightModule.grading (p + k) from
        (N.leftAction.1.action k a).v p (p + k) rfl x) : N.rightModule.M) :=
  ((N.leftAction.2 k a).choose_spec p x).symm

/-- Left multiplication by zero is zero. -/
theorem leftMultiplication_zero (k : ℤ) : N.leftMultiplication k 0 = 0 := by
  refine homogeneousMap_ext fun p x ↦ ?_
  simp only [leftMultiplication_apply, map_zero, Cochain.zero_v]
  dsimp

/-- Left multiplication is additive in the acting element. -/
theorem leftMultiplication_sub (k : ℤ) (a b : A.grading k) :
    N.leftMultiplication k (a - b) =
      N.leftMultiplication k a - N.leftMultiplication k b := by
  refine homogeneousMap_ext fun p x ↦ ?_
  change (N.leftMultiplication k (a - b)).1 x =
    (N.leftMultiplication k a).1 x - (N.leftMultiplication k b).1 x
  simp only [leftMultiplication_apply, map_sub, Cochain.sub_v]
  dsimp

/-- Left multiplication intertwines the differential of the algebra with the Hom differential: the
Hom differential of left multiplication by `a` is left multiplication by `d a`. -/
theorem homogeneousMapDifferential_leftMultiplication (k : ℤ) (a : A.grading k) :
    homogeneousMapDifferential B (N.leftMultiplication k a) =
      N.leftMultiplication (k + 1) ⟨A.d a, A.d_mem k a a.property⟩ := by
  refine homogeneousMap_ext fun p x ↦ ?_
  change N.rightModule.d ((N.leftMultiplication k a).1 x) -
    gradedSign R k • (N.leftMultiplication k a).1 (N.rightModule.d x) = _
  rw [leftMultiplication_apply, leftMultiplication_apply, N.leftAction.1.map_d,
    δ_v k (k + 1) rfl _ p (p + (k + 1)) rfl (p + k) (p + 1) (by lia) rfl]
  have hcomponent (i j : ℤ) (hij : i + k = j) (y : N.rightModule.grading i) :
      ((show N.rightModule.grading j from
        (N.leftAction.1.action k a).v i j hij y) : N.rightModule.M) =
        (N.leftMultiplication k a).1 y := by
    subst j
    exact (leftMultiplication_apply N k i a y).symm
  have hd (i j : ℤ) (hij : i + 1 = j) (y : N.rightModule.grading i) :
      ((show N.rightModule.grading j from
        N.rightModule.toCochainComplex.d i j y) : N.rightModule.M) = N.rightModule.d y := by
    exact DifferentialGradedModule.toCochainComplex_d_apply _ hij y
  change _ =
    ((show N.rightModule.grading (p + (k + 1)) from
      N.rightModule.toCochainComplex.d (p + k) (p + (k + 1))
        ((N.leftAction.1.action k a).v p (p + k) rfl x)) : N.rightModule.M) +
    ((k + 1).negOnePow : ℤ) •
      ((show N.rightModule.grading (p + (k + 1)) from
        (N.leftAction.1.action k a).v (p + 1) (p + (k + 1)) (by lia)
          (N.rightModule.toCochainComplex.d p (p + 1) x)) : N.rightModule.M)
  rw [hd (p + k) (p + (k + 1)) (by lia), hcomponent, DifferentialGradedModule.toCochainComplex_d,
    Int.negOnePow_add, Int.negOnePow_one, mul_neg_one, Units.val_neg, neg_smul, sub_eq_add_neg,
    ← Int.cast_smul_eq_zsmul R, intCast_negOnePow, hcomponent]
  dsimp

/-- The action of a cocycle is closed for the Hom differential. -/
theorem homogeneousMapDifferential_leftMultiplication_eq_zero (k : ℤ) (a : A.Cocycle k) :
    homogeneousMapDifferential B (N.leftMultiplication k a.1) = 0 := by
  rw [homogeneousMapDifferential_leftMultiplication,
    show (⟨A.d a.1, A.d_mem k a.1 a.1.property⟩ : A.grading (k + 1)) = 0 from Subtype.ext a.2,
    leftMultiplication_zero]

/-- A degree-`k` cocycle of `A` acts on the bimodule by a homomorphism `N ⟶ N[k]` of differential
graded `B`-modules. -/
def cocycleAction (k : ℤ) (a : A.Cocycle k) :
    N.rightModule ⟶ N.rightModule.shift k :=
  ((homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B _ _ k
    (N.leftMultiplication k a.1)).mp
      (N.homogeneousMapDifferential_leftMultiplication_eq_zero k a)).choose

/-- The homomorphism attached to a cocycle has left multiplication as its underlying linear
map. -/
theorem cocycleAction_toFun (k : ℤ) (a : A.Cocycle k) :
    (N.cocycleAction k a).toFun = (N.leftMultiplication k a.1).1 :=
  ((homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B _ _ k
    (N.leftMultiplication k a.1)).mp
      (N.homogeneousMapDifferential_leftMultiplication_eq_zero k a)).choose_spec

/-- Cohomologous cocycles act by the same morphism of the homotopy category. -/
theorem toHomotopyCategory_map_cocycleAction_eq (k : ℤ) (a b : A.Cocycle k)
    (h : ∃ c : A.grading (k - 1), (a.1 : A.A) - b.1 = A.d c) :
    (toHomotopyCategory B).map (N.cocycleAction k a) =
      (toHomotopyCategory B).map (N.cocycleAction k b) := by
  obtain ⟨c, hc⟩ := h
  have hd : (homogeneousMapDifferential B (N.leftMultiplication (k - 1) c)).1 =
      (N.leftMultiplication k a.1 - N.leftMultiplication k b.1).1 := by
    rw [homogeneousMapDifferential_leftMultiplication, ← leftMultiplication_sub]
    generalize hl : k - 1 = l at c hc ⊢
    obtain rfl : k = l + 1 := by lia
    congr 2
    exact Subtype.ext hc.symm
  exact (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential B
    (N.cocycleAction_toFun k a) (N.cocycleAction_toFun k b)).mpr
      ⟨N.leftMultiplication (k - 1) c, by rw [hd, Submodule.coe_sub]⟩

/-- The canonical map `H^k(A) → Hom_{D(B, d)}(N, N[k])` induced by the left action of `A` on the
bimodule. The target is formed with the image of the shifted differential graded module, the
canonical model of `N[k]`. -/
def cohomologyEndomorphismComparison (k : ℤ) :
    A.Cohomology k →
      (((toHomotopyCategory B) ⋙ (quasiIsomorphisms B).Q).obj N.rightModule ⟶
        ((toHomotopyCategory B) ⋙ (quasiIsomorphisms B).Q).obj (N.rightModule.shift k)) :=
  Quotient.lift
    (fun a ↦ ((toHomotopyCategory B) ⋙ (quasiIsomorphisms B).Q).map (N.cocycleAction k a))
    (fun _ _ h ↦ congrArg ((quasiIsomorphisms B).Q.map)
      (N.toHomotopyCategory_map_cocycleAction_eq k _ _ h))

/-- On the class of a cocycle, the canonical comparison is the image in the derived category of
the action of that cocycle. -/
theorem cohomologyEndomorphismComparison_mk (k : ℤ) (a : A.Cocycle k) :
    N.cohomologyEndomorphismComparison k (Quotient.mk _ a) =
      ((toHomotopyCategory B) ⋙ (quasiIsomorphisms B).Q).map (N.cocycleAction k a) :=
  rfl

end DifferentialGraded.Bimodule

end

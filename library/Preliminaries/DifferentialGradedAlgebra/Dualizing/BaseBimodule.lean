/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseBimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DifferentialGradedResolution
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroAlgebra

/-!
# Every right differential graded module is a bimodule over the base ring

Let `R` be a commutative ring and `(B, d)` a differential graded `R`-algebra. The base ring
placed in degree zero with zero differential, `Dualizing.baseAlgebra R`, is the unit of the
differential graded world, and this file records the corresponding statement about modules: a
right differential graded `B`-module is a differential graded `(R, B)`-bimodule in exactly one
way, the left action being scalar multiplication by `R`. "Exactly one" is literal: the left action
is not merely canonical but forced, so a bimodule over the base ring carries no information beyond
its right module and the two notions are *equal*, not just equivalent.

Specialised to `B = A` placed in degree zero, and composed with the equivalence
`DifferentialGradedModule.degreeZeroEquivalence` between differential graded modules over `A` in
degree zero and cochain complexes of `A`-modules, this turns an ordinary complex of `A`-modules
into a differential graded `(R, A)`-bimodule.

## Main definitions

* `Dualizing.baseLeftAction` — **the scalar left action of the base ring in degree zero on an
  arbitrary cochain complex of `R`-modules.**

## Main results

* `Dualizing.baseLeftAction_v_coe` — the scalar action evaluated on a homogeneous element: in
  every degree it is multiplication by the scalar. This single formula covers all degrees,
  because a homogeneous element of nonzero degree of `Dualizing.baseAlgebra R` is zero.
* `Dualizing.baseLeftAction_unique` — **the scalar action is the only left action of the base ring
  in degree zero**, and `Dualizing.bimodule_eq_baseBimodule` — **every differential graded
  `(R, B)`-bimodule is the one attached to its right module.** Consequently
  `Dualizing.derivedTensorFunctor_eq_baseBimodule`: the derived tensor product of Stacks 09LS with
  a bimodule over the base ring depends only on its right module. In particular the left
  `R`-action used in tensoring over the base ring is always the one induced by the structure
  homomorphism — for every bimodule, with no hypothesis, since there is no other action available.

## Implementation notes

The left action is not written out by hand. Left differential graded actions of `A` on a complex
`M`, recorded as cochains, correspond to homomorphisms of differential graded algebras from `A`
into the endomorphism algebra of `M` (`DifferentialGradedAlgebra.leftActionEquivHom`, the
cochain-level form of Tag 0FQ3, whose module statement is
`DifferentialGraded.LeftModule.toEndomorphismHom_spec_surjective_eq_iff`), and
`Dualizing.baseHom` already provides such a homomorphism out of `Dualizing.baseAlgebra R` for
*every* differential graded algebra, the endomorphism algebra included. So the action is obtained
by transporting `Dualizing.baseHom` through that correspondence, and the only thing left to prove
is the formula for its homogeneous pieces, which comes from `R`-linearity of the correspondence
together with the fact that the unit goes to the identity cochain.

The grading of `Dualizing.baseAlgebra R` is all of `R` in degree zero and trivial elsewhere, so a
homogeneous element of nonzero degree vanishes. That is why `Dualizing.baseLeftAction_v_coe` can
be stated uniformly in the degree: in a nonzero degree both sides are zero. It is stated at an
arbitrary target index with a proof of `p + n = q`, rather than at `p + n`, because `p + 0` is not
syntactically `p` for a variable `p`, so that the formula applies at whichever index is at hand.

Both the differential graded algebras and their modules live in a single universe, which is the
encoding of the differential graded chapter in this tree (Tag 09JJ).

## References

* [Stacks Project, Tag 0FQI](https://stacks.math.columbia.edu/tag/0FQI), bimodules as a right
  module with a compatible left action.
* [Stacks Project, Tag 0FQ3](https://stacks.math.columbia.edu/tag/0FQ3), left actions as
  homomorphisms into the endomorphism algebra.
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex DifferentialGraded
  DifferentialGradedModule

universe u

namespace Dualizing

variable {R : Type u} [CommRing R]

/-! ### The scalar left action of the base ring -/

/-- The identity cochain of degree zero, evaluated on a homogeneous element at an arbitrary
target index: it is the element itself. -/
private theorem ofHom_id_v_coe (B : DifferentialGradedAlgebra.{u, u} R)
    (M : DifferentialGradedModule B) (p q : ℤ) (h : p + 0 = q) (x : M.grading p) :
    ((show M.grading q from ((Cochain.ofHom (𝟙 M.toCochainComplex)).v p q h) x) : M.M) =
      (x : M.M) := by
  obtain rfl : p = q := by omega
  rw [Cochain.ofHom_v]
  rfl

/-- **The canonical left action of the base ring in degree zero on an arbitrary complex of
`R`-modules.** A scalar acts by scalar multiplication; the action is obtained by transporting
`Dualizing.baseHom` into the endomorphism algebra through `leftActionEquivHom`, the cochain-level
form of Tag 0FQ3. -/
def baseLeftAction (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (baseAlgebra R).LeftAction M :=
  (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1.symm
    (baseHom (endomorphismDGA M).algebra)

/-- In degree zero the scalar action is the scalar multiple of the identity cochain. -/
theorem baseLeftAction_action_zero (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (a : (baseAlgebra R).grading 0) :
    (baseLeftAction M).action 0 a = (a : R) • Cochain.ofHom (𝟙 M) := by
  have hhom : (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1
      (baseLeftAction M) = baseHom (endomorphismDGA M).algebra :=
    (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1.apply_symm_apply _
  rw [← (DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).2
    (baseLeftAction M) 0 a]
  generalize_proofs p1 p2 p3 p4
  have hv : ((DifferentialGradedAlgebra.leftActionEquivHom (baseAlgebra R) M).1
      (baseLeftAction M)).toAlgebraHom (a : R) =
      (a : R) • (1 : (endomorphismDGA M).algebra.A) := by
    rw [congrArg (fun ψ => DifferentialGradedAlgebra.Hom.toAlgebraHom ψ (a : R)) hhom]
    change (algebraMap R (endomorphismDGA M).algebra.A) (a : R) = _
    rw [Algebra.algebraMap_eq_smul_one]
  rw [show (⟨_, p3⟩ : (endomorphismDGA M).algebra.grading 0) =
      (a : R) • ⟨1, SetLike.one_mem_graded (endomorphismDGA M).algebra.grading⟩ from
    Subtype.ext hv, map_smul, (endomorphismDGA M).map_one]

/-- A homogeneous element of nonzero degree of `Dualizing.baseAlgebra R` is zero. -/
private theorem baseAlgebra_grading_eq_zero {n : ℤ} (hn : n ≠ 0) (a : (baseAlgebra R).grading n) :
    a = 0 := by
  ext; simpa [DifferentialGradedAlgebra.degreeZeroGrading, hn] using a.property

/-- Outside degree zero the scalar action vanishes, the grading of `Dualizing.baseAlgebra R`
being trivial there. -/
theorem baseLeftAction_action_of_ne (M : CochainComplex (ModuleCat.{u} R) ℤ) {n : ℤ} (hn : n ≠ 0)
    (a : (baseAlgebra R).grading n) : (baseLeftAction M).action n a = 0 := by
  rw [baseAlgebra_grading_eq_zero hn a, map_zero]

/-- **The scalar action evaluated on a homogeneous element: it is multiplication by the
scalar.** One formula for every degree, since a homogeneous element of nonzero degree of
`Dualizing.baseAlgebra R` is zero and both sides then vanish. -/
theorem baseLeftAction_v_coe (B : DifferentialGradedAlgebra.{u, u} R)
    (M : DifferentialGradedModule B) {n : ℤ} (a : (baseAlgebra R).grading n)
    (p q : ℤ) (h : p + n = q) (x : M.grading p) :
    ((show M.grading q from
        ((baseLeftAction M.toCochainComplex).action n a).v p q h x) : M.M) =
      (a : R) • (x : M.M) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [baseLeftAction_action_zero, Cochain.smul_v]
    change (a : R) • ((show M.grading q from
      ((Cochain.ofHom (𝟙 M.toCochainComplex)).v p q h) x : M.M)) = _
    rw [ofHom_id_v_coe]
  · rw [baseLeftAction_action_of_ne _ hn, Cochain.zero_v, baseAlgebra_grading_eq_zero hn a]
    change (0 : M.M) = _
    rw [ZeroMemClass.coe_zero, zero_smul]

/-! ### The scalar action is the only one -/

/-- **The scalar action is the only left action of the base ring in degree zero.** The action map
in each degree is `R`-linear and the unit acts as the identity, so a degree-zero homogeneous
element `a` acts as `a • 1`; in a nonzero degree the only homogeneous element is zero. -/
theorem baseLeftAction_unique (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (L : (baseAlgebra R).LeftAction M) : L = baseLeftAction M := by
  refine DifferentialGradedAlgebra.LeftAction.ext_action fun n a => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have ha : ((a : R) • ⟨1, SetLike.one_mem_graded (baseAlgebra R).grading⟩ :
        (baseAlgebra R).grading 0) = a := by
      refine Subtype.ext ?_
      change (a : R) • (1 : R) = (a : R)
      rw [smul_eq_mul, mul_one]
    calc (L.action 0) a = (L.action 0) ((a : R) • ⟨1, _⟩) := by rw [ha]
      _ = (a : R) • (L.action 0) ⟨1, _⟩ := map_smul _ _ _
      _ = (a : R) • Cochain.ofHom (𝟙 M) := by rw [L.map_one]
      _ = (baseLeftAction M).action 0 a := (baseLeftAction_action_zero M a).symm
  · rw [baseLeftAction_action_of_ne _ hn, baseAlgebra_grading_eq_zero hn a, map_zero]

end Dualizing

end

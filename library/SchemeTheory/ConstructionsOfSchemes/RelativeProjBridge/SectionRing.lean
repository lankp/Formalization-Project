/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/SectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Algebra

/-!
# The graded ring of sections of a sheaf of graded algebras

Let `A = ⨁_{n ≥ 0} A_n` be a commutative graded `𝒪_S`-algebra with quasi-coherent parts `A_n`, a
`SheafGradedAlgebra` ([Stacks, Tag 01NN]), and let `U` be an open of `S`. The direct sum of the
`Γ(A_n, U)` for `n ≥ 0` is a commutative graded ring, with a homomorphism from `𝒪_S(U)` to its
degree-zero part.

## Main definitions

* `sectionPieces`: the degree-`n` homogeneous sections over an open.
* `sectionRing`: the graded ring of sections of `A` over an open: the direct sum of the homogeneous
  parts.
* `grading`: the degree-`n` part of the section ring, as an additive subgroup: the range of the
  inclusion of the degree-`n` summand.
* `strHom`: the homomorphism from the functions on an open to the graded ring of sections of `A`; it
  sends a function to its multiple of the unit.

## Main results

* `instGCommRing`: the homogeneous sections of a quasi-coherent graded algebra over an open form a
  commutative graded ring.
* `instCommRing`: the ring of sections is commutative.
* `instGradedRing`: the section ring is an `ℕ`-graded ring.
* `strHom_mul_of`: multiplication by the image of a function is the action of the function.
* `strHom_mul_apply`: multiplication by the image of a function acts on each homogeneous component
  as the function.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DirectSum

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- The degree-`n` homogeneous sections over an open. -/
abbrev sectionPieces (n : ℕ) : Type u := Γ(A.piece (n : ℤ), U)

/-- The unit of the graded sections is the unit section of `A`, in degree `0`. -/
noncomputable instance instGOne : GradedMonoid.GOne (A.sectionPieces U) := ⟨A.one U⟩

/-- The product of homogeneous sections is the algebra's multiplication `A.mul n m` over `U`. -/
noncomputable instance instGMul : GradedMonoid.GMul (A.sectionPieces U) :=
  ⟨fun {n m} a b ↦ (A.mul (n : ℤ) (m : ℤ)).app U a b⟩

/-- The graded product of two homogeneous sections is `A.mul n m` applied to them. -/
theorem gMul_def {n m : ℕ} (a : A.sectionPieces U n) (b : A.sectionPieces U m) :
    (GradedMonoid.GMul.mul a b : A.sectionPieces U (n + m)) =
      (A.mul (n : ℤ) (m : ℤ)).app U a b := rfl

/-- The homogeneous sections form a graded monoid. -/
noncomputable instance instGMonoid : GradedMonoid.GMonoid (A.sectionPieces U) where
  one_mul a := Sigma.ext (Nat.zero_add a.1) (A.one_mul _ U a.2)
  mul_one a := Sigma.ext (Nat.add_zero a.1) (A.mul_one _ U a.2)
  mul_assoc a b c := Sigma.ext (Nat.add_assoc a.1 b.1 c.1) (A.mul_assoc _ _ _ U a.2 b.2 c.2)

/-- The homogeneous sections form a graded ring. -/
noncomputable instance instGRing : DirectSum.GRing (A.sectionPieces U) where
  mul_zero a := map_zero _
  zero_mul b := by rw [gMul_def, map_zero]; rfl
  mul_add a b c := map_add _ _ _
  add_mul a b c := by rw [gMul_def, map_add]; rfl
  natCast n := n • A.one U
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ _
  intCast n := n • A.one U
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _

/-- [Stacks, Tag 01NN] The homogeneous sections of a quasi-coherent graded algebra over an open form
a commutative graded ring. -/
@[stacks 01NN "graded rings of local sections"]
noncomputable instance instGCommRing : DirectSum.GCommRing (A.sectionPieces U) where
  mul_comm a b := Sigma.ext (Nat.add_comm a.1 b.1) (A.mul_comm _ _ U a.2 b.2)

/-- The graded ring of sections of `A` over an open: the direct sum of the homogeneous parts. -/
abbrev sectionRing : Type u := ⨁ n : ℕ, A.sectionPieces U n

/-- The ring of sections is commutative. -/
noncomputable instance instCommRing : CommRing (A.sectionRing U) := inferInstance

/-! ### Degree bookkeeping -/

/-- Homogeneous sections of equal degrees which are heterogeneously equal are equal in the graded
monoid. -/
theorem gradedMonoid_ext {i j : ℕ} (hij : i = j) {a : A.sectionPieces U i}
    {b : A.sectionPieces U j} (h : HEq a b) :
    (GradedMonoid.mk i a : GradedMonoid (A.sectionPieces U)) = GradedMonoid.mk j b :=
  Sigma.ext hij h

/-- Scalar multiples of heterogeneously equal sections of equal degrees are heterogeneously equal.
-/
theorem heq_smul {i j : ℕ} (hij : i = j) (r : Γ(S, U)) {z : A.sectionPieces U i}
    {y : A.sectionPieces U j} (h : HEq z y) : HEq (r • z) (r • y) := by
  subst hij
  rw [eq_of_heq h]

/-- The product of the unit with itself is the unit. -/
theorem mul_one_one : (A.mul 0 0).app U (A.one U) (A.one U) = A.one U :=
  eq_of_heq (A.one_mul 0 U (A.one U))

/-- The product of two multiples of the unit. -/
theorem app_zero_zero_smul (r s : Γ(S, U)) :
    (A.mul 0 0).app U (r • A.one U) (s • A.one U) = (r * s) • A.one U := by
  rw [(A.mul 0 0).map_smul_left, (A.mul 0 0).map_smul_right, A.mul_one_one U, smul_smul]

/-- A multiple of the unit multiplies a homogeneous section by acting on it. -/
theorem heq_app_zero_smul (r : Γ(S, U)) {n : ℕ} (y : A.sectionPieces U n) :
    HEq ((A.mul 0 (n : ℤ)).app U (r • A.one U) y) (r • y) := by
  rw [(A.mul 0 (n : ℤ)).map_smul_left]
  exact A.heq_smul U (Nat.zero_add n) r (A.one_mul (n : ℤ) U y)

/-! ### The internal grading -/

/-- The degree-`n` part of the section ring, as an additive subgroup: the range of the inclusion of
the degree-`n` summand. -/
noncomputable abbrev grading (n : ℕ) : AddSubgroup (A.sectionRing U) :=
  (DirectSum.of (A.sectionPieces U) n).range

/-- The additive subgroups of the section ring form an `AddSubgroupClass`. -/
noncomputable instance instAddSubgroupClass :
    AddSubgroupClass (AddSubgroup (A.sectionRing U)) (A.sectionRing U) := inferInstance

/-- A homogeneous section of degree `n` lies in the degree-`n` part of the section ring. -/
theorem of_mem_grading {n : ℕ} (y : A.sectionPieces U n) :
    DirectSum.of (A.sectionPieces U) n y ∈ A.grading U n := ⟨y, rfl⟩

/-- An element lies in the degree-`n` part exactly when it is the inclusion of a homogeneous section
of degree `n`. -/
theorem mem_grading_iff {n : ℕ} (x : A.sectionRing U) :
    x ∈ A.grading U n ↔ ∃ y, DirectSum.of (A.sectionPieces U) n y = x := Iff.rfl

/-- The section ring is the direct sum of its homogeneous parts. -/
@[instance_reducible]
noncomputable def decomposition : DirectSum.Decomposition (A.grading U) := by
  let d : A.sectionRing U →+ ⨁ n : ℕ, A.grading U n :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun n ↦ A.grading U n) n).comp
        (DirectSum.of (A.sectionPieces U) n).rangeRestrict
  refine DirectSum.Decomposition.ofAddHom _ d ?_ ?_
  · apply DirectSum.addHom_ext
    intro n x
    simp [d]
  · apply DirectSum.addHom_ext
    intro n y
    obtain ⟨x, hx⟩ := y
    obtain ⟨a, rfl⟩ := hx
    simp only [d, AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, DirectSum.toAddMonoid_of,
      AddMonoidHom.id_apply]
    exact congrArg (DirectSum.of (fun i ↦ A.grading U i) n)
      (Subtype.ext (AddMonoidHom.coe_rangeRestrict (DirectSum.of (A.sectionPieces U) n) a))

/-- The section ring is an `ℕ`-graded ring. -/
noncomputable instance instGradedRing : GradedRing (A.grading U) where
  toDecomposition := A.decomposition U
  one_mem := ⟨_, (DirectSum.one_def _).symm⟩
  mul_mem := by
    rintro n m a b ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (DirectSum.of_mul_of (A := A.sectionPieces U) a b).symm⟩

/-! ### The structure map -/

/-- The homomorphism from the functions on an open to the graded ring of sections of `A`; it sends a
function to its multiple of the unit. -/
@[stacks 01NN "graded rings of local sections"]
noncomputable def strHom : Γ(S, U) →+* A.sectionRing U where
  toFun r := DirectSum.of (A.sectionPieces U) 0 (r • A.one U)
  map_one' := by rw [one_smul]; exact (DirectSum.one_def _).symm
  map_mul' r s := by
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq
      (A.gradedMonoid_ext U rfl (heq_of_eq (A.app_zero_zero_smul U r s).symm))
  map_zero' := by rw [zero_smul, map_zero]
  map_add' r s := by rw [add_smul, map_add]

/-- The structure map sends a function to its multiple of the unit, in degree `0`. -/
@[stacks 01NN "graded rings of local sections"]
theorem strHom_apply (r : Γ(S, U)) :
    A.strHom U r = DirectSum.of (A.sectionPieces U) 0 (r • A.one U) := rfl

/-- The structure map lands in the degree-`0` part of the section ring. -/
theorem strHom_mem (r : Γ(S, U)) : A.strHom U r ∈ A.grading U 0 :=
  A.of_mem_grading U _

/-- Multiplication by the image of a function is the action of the function. -/
theorem strHom_mul_of (r : Γ(S, U)) {n : ℕ} (y : A.sectionPieces U n) :
    A.strHom U r * DirectSum.of (A.sectionPieces U) n y =
      DirectSum.of (A.sectionPieces U) n (r • y) := by
  rw [A.strHom_apply U r, DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_gradedMonoid_eq
    (A.gradedMonoid_ext U (Nat.zero_add n) (A.heq_app_zero_smul U r y))

/-- Multiplication by the image of a function acts on each homogeneous component as the function. -/
theorem strHom_mul_apply (r : Γ(S, U)) (w : A.sectionRing U) (n : ℕ) :
    (A.strHom U r * w) n = r • w n := by
  induction w using DirectSum.induction_on with
  | zero => rw [mul_zero]; simp
  | of m y =>
    rw [A.strHom_mul_of U r y, DirectSum.of_apply, DirectSum.of_apply]
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · simp [hmn]
  | add x y hx hy => rw [mul_add]; simp [hx, hy]

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end

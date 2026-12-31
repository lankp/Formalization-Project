/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TateResolvingBimodule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TateDifferentialGradedResolution
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomLeftOrthogonal
public import Preliminaries.DifferentialGradedAlgebra.Module.ExhaustiveCellFiltration

/-!
# Tate resolutions compute derived Hom

Let `E` be a differential graded `R`-algebra in degrees `≤ 0` with free homogeneous pieces, for
instance a Tate resolution. Then `Hom(E, R)` is `RHom(E, R)`.

## Main definitions

* `DividedPowers.TateResolution.gradeCoords`: the coordinates of a graded module with free
  homogeneous pieces.

## Main results

* `Dualizing.leftOrthogonal_acyclic_resolvingBimodule`: homotopy classes of maps from `E` to acyclic
  modules are zero.
* `Dualizing.computesDerivedHom_of_leftOrthogonal`: then `Hom(E, R)` is `RHom(E, R)`.
* `DividedPowers.TateResolution.Resolution.computesDerivedHom_resolvingBimodule`: this holds for
  Tate resolutions.

## References

* [Stacks Project, Tag 0BYW](https://stacks.math.columbia.edu/tag/0BYW)
* [Stacks Project, Tag 0BZ0](https://stacks.math.columbia.edu/tag/0BZ0)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule
open scoped DirectSum

universe u

/-! ### Orthogonality to the acyclic modules -/

namespace Dualizing

variable {R : Type u} [CommRing R]

/-- The right action of the image of `r : R` on a differential graded module is the action of `r`.
-/
theorem op_smul_eq_smul {A : DifferentialGradedAlgebra.{u, u} R}
    (M : DifferentialGradedModule A) {a : A.A} {r : R} (ha : a = algebraMap R A.A r) (x : M.M) :
    MulOpposite.op a • x = r • x := by
  subst ha
  rw [show MulOpposite.op (algebraMap R A.A r) = algebraMap R A.Aᵐᵒᵖ r from rfl,
    IsScalarTower.algebraMap_smul A.Aᵐᵒᵖ r x]

variable (E : DifferentialGradedAlgebra.{u, u} R)

/-- An element of `R` in degree zero is homogeneous of degree `n ≠ 0` if and only if it is zero. -/
private theorem mem_degreeZeroGrading_iff {n : ℤ} {x : R} :
    x ∈ DifferentialGradedAlgebra.degreeZeroGrading R R n ↔ (n ≠ 0 → x = 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [DifferentialGradedAlgebra.degreeZeroGrading_zero]
  · simp [DifferentialGradedAlgebra.degreeZeroGrading_eq_bot R R hn, hn]

/-- Let `E` have coordinates over `R` in degrees `-m` for `m ≥ 0`, such that the differential of an
element supported in degrees `m < k` is supported in degrees `m < k - 1`. Then `E` is left
orthogonal to the acyclic modules. -/
theorem leftOrthogonal_acyclic_resolvingBimodule {I : ℕ → Type u}
    (coords : E.A ≃ₗ[R] ⨁ (m : ℕ), (⨁ (_ : I m), R))
    (hgrading : ∀ (n : ℤ) (x : E.A), x ∈ E.grading n ↔ ∀ m : ℕ, n + (m : ℤ) ≠ 0 → coords x m = 0)
    (hd : ∀ (k : ℕ) (x : E.A), (∀ m : ℕ, k ≤ m → coords x m = 0) →
      ∀ m : ℕ, k ≤ m + 1 → coords (E.d x) m = 0) :
    (acyclic (baseAlgebra R)).leftOrthogonal
      ((toHomotopyCategory (baseAlgebra R)).obj (resolvingBimodule E).rightModule) := by
  refine leftOrthogonal_acyclic_of_exhaustiveCellCoords (A := baseAlgebra R)
    (M := (resolvingBimodule E).rightModule) (I := I) (fun m _ ↦ (m : ℤ)) coords ?_ ?_ ?_ ?_
  · intro a x m
    have key : ∀ (y : E.A) (b : R), coords (b • y) m = MulOpposite.op b • coords y m := by
      intro y b
      rw [map_smul]
      refine DirectSum.ext fun i ↦ ?_
      change b • (((coords y) m) i) = ((coords y) m) i * b
      rw [smul_eq_mul, mul_comm]
    rw [op_smul_eq_smul (resolvingBimodule E).rightModule (a := a) (r := a) rfl x]
    exact key x a
  · intro n x
    exact (hgrading n x).trans (forall_congr' fun m ↦
      ⟨fun h i ↦ mem_degreeZeroGrading_iff.mpr fun hn ↦ congrArg (fun y ↦ y i) (h hn),
        fun h hn ↦ DirectSum.ext fun i ↦ mem_degreeZeroGrading_iff.mp (h i) hn⟩)
  · exact fun k x hx m hm ↦ hd k x hx m (by lia)
  · intro k x hx i
    exact show ((coords (E.d x)) k) i = ((-1 : ℤ) ^ (k : ℤ).natAbs) • (0 : R) by
      rw [hd (k + 1) x hx k (by lia), DirectSum.zero_apply, smul_zero]

/-- If `E` is left orthogonal to the acyclic modules, then `Hom(E, R)` is `RHom(E, R)`. -/
theorem computesDerivedHom_of_leftOrthogonal
    (h : (acyclic (baseAlgebra R)).leftOrthogonal
      ((toHomotopyCategory (baseAlgebra R)).obj (resolvingBimodule E).rightModule)) :
    ComputesDerivedHom (resolvingBimodule E) := by
  have := DerivedHomData.isIso_comparison_of_bijective_q_map E (baseAlgebra R)
    (resolvingBimodule E).rightModule (resolvingBimodule E).leftAction
    (derivedHomData E (baseAlgebra R) (resolvingBimodule E).rightModule
      (resolvingBimodule E).leftAction)
    (fun P ↦ bijective_q_map_of_leftOrthogonal h P)
  exact NatIso.isIso_app_of_isIso _ _

end Dualizing

/-! ### Coordinates -/

namespace DividedPowers.TateResolution

section Coords

variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]
  (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]

omit [DirectSum.Decomposition 𝒜] in
/-- An element is homogeneous of degree `p` if and only if its other components are zero. -/
theorem mem_grade_iff_forall_decompose_eq_zero [DirectSum.Decomposition 𝒜] (x : A) (p : ℕ) :
    x ∈ 𝒜 p ↔ ∀ m : ℕ, m ≠ p → ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) = 0 := by
  refine ⟨fun hx m hm ↦ DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm hm), fun h ↦ ?_⟩
  have hdec : DirectSum.decompose 𝒜 x =
      DirectSum.of (fun i ↦ 𝒜 i) p (DirectSum.decompose 𝒜 x p) := by
    refine DirectSum.ext fun m ↦ ?_
    rcases eq_or_ne m p with rfl | hm
    · rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hm]
      exact Subtype.ext (h m hm)
  have hx := congrArg (DirectSum.decompose 𝒜).symm hdec
  rw [Equiv.symm_apply_apply, DirectSum.decompose_symm_of] at hx
  rw [hx]
  exact (DirectSum.decompose 𝒜 x p).2

/-- An element is zero if and only if its components are zero. -/
theorem eq_zero_iff_forall_decompose_eq_zero (x : A) :
    x = 0 ↔ ∀ m : ℕ, ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl m
    simp
  · classical
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    exact Finset.sum_eq_zero fun m _ ↦ h m

variable [∀ n, Module.Free R (𝒜 n)]

/-- The index set of a basis of the homogeneous piece of degree `n`. It is reducible so that the
instances of `Module.Free.ChooseBasisIndex` apply. -/
abbrev gradeBasisIndex (n : ℕ) : Type u := Module.Free.ChooseBasisIndex R (𝒜 n)

/-- The coordinates of the homogeneous piece of degree `n`. -/
def gradeCoordEquiv (n : ℕ) : 𝒜 n ≃ₗ[R] (⨁ (_ : gradeBasisIndex 𝒜 n), R) :=
  letI := Classical.decEq (gradeBasisIndex 𝒜 n)
  (Module.Free.chooseBasis R (𝒜 n)).repr.trans
    (finsuppLEquivDirectSum R R (gradeBasisIndex 𝒜 n))

/-- The coordinates of a graded module with free homogeneous pieces. -/
def gradeCoords : A ≃ₗ[R] ⨁ (m : ℕ), (⨁ (_ : gradeBasisIndex 𝒜 m), R) :=
  (DirectSum.decomposeLinearEquiv 𝒜).trans
    (DFinsupp.mapRange.linearEquiv (gradeCoordEquiv 𝒜))

/-- The coordinates of degree `m` of `x` are those of the component of degree `m`. -/
theorem gradeCoords_apply (x : A) (m : ℕ) :
    gradeCoords 𝒜 x m = gradeCoordEquiv 𝒜 m (DirectSum.decompose 𝒜 x m) := rfl

/-- The coordinates of degree `m` are zero if and only if the component of degree `m` is zero. -/
theorem gradeCoords_eq_zero_iff (x : A) (m : ℕ) :
    gradeCoords 𝒜 x m = 0 ↔ ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) = 0 := by
  rw [gradeCoords_apply, LinearEquiv.map_eq_zero_iff, Submodule.coe_eq_zero]

end Coords

/-! ### The cohomological grading -/

section Cohomological

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- An element has cohomological degree `n` if and only if its components of homological degree
`m ≠ -n` are zero. -/
theorem mem_cohomologicalGrade_iff_forall_decompose_eq_zero (n : ℤ) (x : A) :
    x ∈ cohomologicalGrade 𝒜 n ↔
      ∀ m : ℕ, n + (m : ℤ) ≠ 0 → ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) = 0 := by
  rcases lt_or_ge 0 n with hn | hn
  · rw [cohomologicalGrade_of_pos 𝒜 hn, Submodule.mem_bot,
      eq_zero_iff_forall_decompose_eq_zero 𝒜 x]
    exact ⟨fun h m _ ↦ h m, fun h m ↦ h m (by lia)⟩
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = -(p : ℤ) := ⟨(-n).toNat, by lia⟩
    rw [cohomologicalGrade_neg_natCast, mem_grade_iff_forall_decompose_eq_zero 𝒜 x p]
    exact ⟨fun h m hm ↦ h m (by lia), fun h m hm ↦ h m (by lia)⟩

end Cohomological

/-! ### The differential -/

section Differential

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d]

/-- The differential of an element of degree `j` has no component of degree `m ≥ j`. -/
theorem decompose_d_eq_zero_of_mem {j m : ℕ} {x : A} (hx : x ∈ 𝒜 j) (hjm : j ≤ m) :
    ((DirectSum.decompose 𝒜 (d x) m : 𝒜 m) : A) = 0 := by
  cases j with
  | zero =>
      rw [IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) (d := d) hx]
      simp
  | succ n =>
      exact DirectSum.decompose_of_mem_ne 𝒜
        (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (d := d) hx) (by lia)

/-- The homogeneous component of degree `m` as an additive map. -/
private def gradeComponent (m : ℕ) : A →+ A :=
  ((𝒜 m).subtype.toAddMonoidHom).comp
    ((DFinsupp.evalAddMonoidHom (β := fun i ↦ 𝒜 i) m).comp
      (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom)

/-- The value of `gradeComponent` is the homogeneous component. -/
private theorem gradeComponent_apply (m : ℕ) (x : A) :
    gradeComponent 𝒜 m x = ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) := rfl

/-- The differential of an element supported in degrees below `k` is supported in degrees below
`k - 1`. -/
theorem decompose_d_eq_zero {k : ℕ} {x : A}
    (hx : ∀ m : ℕ, k ≤ m → ((DirectSum.decompose 𝒜 x m : 𝒜 m) : A) = 0)
    {m : ℕ} (hm : k ≤ m + 1) : ((DirectSum.decompose 𝒜 (d x) m : 𝒜 m) : A) = 0 := by
  classical
  have hdx : d x = ∑ j ∈ (DirectSum.decompose 𝒜 x).support,
      d ((DirectSum.decompose 𝒜 x j : 𝒜 j) : A) := by
    rw [← map_sum, DirectSum.sum_support_decompose 𝒜 x]
  rw [← gradeComponent_apply 𝒜 m, hdx, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j < k := by
    by_contra hc
    exact (DFinsupp.mem_support_iff.mp hj) (Subtype.ext (hx j (by lia)))
  rw [gradeComponent_apply]
  exact decompose_d_eq_zero_of_mem 𝒜 d (DirectSum.decompose 𝒜 x j).2 (by lia)

end Differential

/-! ### Graded algebras with free homogeneous pieces -/

section Regraded

variable {R : Type u} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [∀ n, Module.Free R (𝒜 n)] (d : A →ₗ[R] A)
  [IsDifferentialGradedAlgebra 𝒜 d]

/-- A graded algebra in degrees `≤ 0` with free homogeneous pieces computes derived Hom. -/
theorem computesDerivedHom_resolvingBimodule_regraded :
    Dualizing.ComputesDerivedHom
      (Dualizing.resolvingBimodule (regradedDifferentialGradedAlgebra 𝒜 d)) := by
  refine Dualizing.computesDerivedHom_of_leftOrthogonal _
    (Dualizing.leftOrthogonal_acyclic_resolvingBimodule _ (gradeCoords 𝒜) ?_ ?_)
  · intro n x
    exact (mem_cohomologicalGrade_iff_forall_decompose_eq_zero 𝒜 n x).trans
      (forall₂_congr fun m _ ↦ (gradeCoords_eq_zero_iff 𝒜 x m).symm)
  · intro k x hx m hm
    exact (gradeCoords_eq_zero_iff 𝒜 _ m).mpr (decompose_d_eq_zero 𝒜 d (k := k)
      (fun j hj ↦ (gradeCoords_eq_zero_iff 𝒜 x j).mp (hx j hj)) hm)

end Regraded

/-! ### Tate resolutions -/

namespace Resolution

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

section General

variable {σ : Type u} {φ : MvPolynomial σ R →ₐ[R] S} (T : Resolution R S σ φ)

/-- A Tate resolution computes derived Hom. -/
theorem computesDerivedHom_resolvingBimodule :
    Dualizing.ComputesDerivedHom (Dualizing.resolvingBimodule T.regradedAlgebra) :=
  let : Ring T.A := T.ring
  let : Algebra R T.A := T.algebra
  let : GradedAlgebra T.grade := T.graded
  let : IsDifferentialGradedAlgebra T.grade T.differential := T.dga
  let : ∀ n, Module.Free R (T.grade n) := T.free
  computesDerivedHom_resolvingBimodule_regraded T.grade T.differential

end General

end Resolution

end DividedPowers.TateResolution

end

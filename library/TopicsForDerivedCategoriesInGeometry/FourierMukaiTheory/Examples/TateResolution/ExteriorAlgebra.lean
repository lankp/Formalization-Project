/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycles
public import Preliminaries.DividedPowerAlgebra.TateResolution.CycleTowerResolution
public import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorKoszulDga
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomologyIso
import Preliminaries.DividedPowerAlgebra.TateResolution.AcyclicClosureExistence
import Preliminaries.DividedPowerAlgebra.TateResolution.ExteriorHomology

/-!
# Non-vacuity of the notions used for Tate resolutions of complete intersections

The notions on which the proof of [Avr98, Corollary 6.1.9] and the construction of acyclic
closures rest are satisfiable.

## Main results

* `DCAG.Examples.isRegularCycleSequence_ι_one`,
  `DCAG.Examples.isHomologyGeneratedFrom_ι_one`: in the exterior algebra
  of $R$ with the zero differential, the generator of degree $1$ is a regular sequence on the
  homology and generates it in positive degrees.
* `DCAG.Examples.isRegularSequence_exteriorGenerator`: the generator of
  degree $1$ is a regular sequence on the homology of this algebra, without divided powers.
* `DCAG.Examples.isQuasiIso_id`: the identity is a
  quasi-isomorphism.
* `DCAG.Examples.isIrredundant_cycleTowerBase_one`,
  `DCAG.Examples.isHomologyGenerated_cycleTowerBase_one`: over a nonzero
  ring, the family consisting of the element $1$ of the base of a tower is irredundant and
  generates the homology in degree $0$.
* `DCAG.Examples.exists_isAcyclicClosure_field`: a field has an
  acyclic closure of its residue field.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2, Corollary 6.1.9 and
  Construction 6.3.1.

## Tags

regular sequence, quasi-isomorphism, acyclic closure, non-vacuity
-/

@[expose] public section

namespace DCAG.Examples

open DividedPowers DividedPowers.TateResolution

universe u

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

section Exterior

variable (R : Type*) [CommRing R]

/-- In the exterior algebra of $R$ with the zero differential, the generator of degree $1$ is a
regular sequence on the homology. -/
theorem isRegularCycleSequence_ι_one :
    IsRegularCycleSequence (exteriorGrade R R) (0 : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R)
      1 fun _ : Fin 1 ↦ ExteriorAlgebra.ι R (1 : R) :=
  isRegularCycleSequence_ι_of_apply_eq (fun _ ↦ 1) (fun _ ↦ LinearMap.id) fun i j ↦ by
    simp [Subsingleton.elim i j]

/-- In the exterior algebra of $R$ with the zero differential, the generator of degree $1$
generates the homology in positive degrees. -/
theorem isHomologyGeneratedFrom_ι_one :
    IsHomologyGeneratedFrom (exteriorGrade R R) (0 : ExteriorAlgebra R R →ₗ[R] ExteriorAlgebra R R)
      1 fun _ : Fin 1 ↦ ExteriorAlgebra.ι R (1 : R) :=
  isHomologyGeneratedFrom_ι_of_span_eq_top (fun _ ↦ 1) <| by
    rw [Set.range_const, Ideal.submodule_span_eq, Ideal.span_singleton_one]

end Exterior

section ExteriorSequence

variable (R : Type u) [CommRing R]

/-- The exterior algebra $\bigwedge R^r$ with the zero differential, as a divided power
differential graded algebra. -/
noncomputable abbrev exteriorDatum (r : ℕ) : TateDatum.{u, u} R :=
  tateDatumOfZeroDifferential (koszulGradedDPAlgebra R r)

variable {R}

/-- In $\bigwedge R = R \oplus R \xi$, if $\xi a = c b$ then $a = \xi a' + c b'$ for some $a'$ and
$b'$: contract with the functional that is $1$ on $\xi$. -/
theorem exists_eq_ι_mul_add_smul {c : R} {a b : ExteriorAlgebra R (Fin 1 → R)}
    (h : ExteriorAlgebra.ι R (1 : Fin 1 → R) * a = c • b) :
    ∃ a' b', a = ExteriorAlgebra.ι R (1 : Fin 1 → R) * a' + c • b' := by
  refine ⟨Koszul.contraction (LinearMap.proj 0) a, Koszul.contraction (LinearMap.proj 0) b, ?_⟩
  have h' := congrArg (Koszul.contraction (LinearMap.proj (0 : Fin 1))) h
  rw [Koszul.contraction_ι_mul, map_smul, LinearMap.proj_apply, Pi.one_apply, one_smul] at h'
  rw [← h', add_sub_cancel]

/-- The generator $\xi$ of $\bigwedge R = R \oplus R \xi$, as a homogeneous cycle of degree $1$. -/
noncomputable def exteriorGenerator (R : Type u) [CommRing R] :
    (exteriorDatum R 1).toStrictCommDGAlgebra.HomogeneousCycle where
  degree := 1
  val := ExteriorAlgebra.ι R (1 : Fin 1 → R)
  mem_grade := ExteriorAlgebra.ι_mem_exteriorPower_one _
  differential_eq_zero := rfl

/-- In $\bigwedge R = R \oplus R \xi$ with the zero differential, the class of $\xi$ is a regular
sequence. -/
theorem isRegularSequence_exteriorGenerator :
    StrictCommDGAlgebra.IsRegularSequence [exteriorGenerator R] := by
  refine StrictCommDGAlgebra.isRegularSequence_concat (l := []).2
    ⟨StrictCommDGAlgebra.isRegularSequence_nil, fun n x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [show {y : (exteriorDatum R 1).toStrictCommDGAlgebra.HomogeneousCycle | y ∈ []} = ∅ by simp,
    StrictCommDGAlgebra.classIdeal_empty, Submodule.mem_bot] at hx
  obtain ⟨c, -, hc⟩ := (gradeHomologyMulLeft_mk_eq_zero_iff _ _ _ _ _ _ x).1 hx
  let a : ExteriorAlgebra R (Fin 1 → R) := ((x :
    (exteriorDatum R 1).toStrictCommDGAlgebra.grade n) :
      (exteriorDatum R 1).toStrictCommDGAlgebra.carrier)
  have h0 : ExteriorAlgebra.ι R (1 : Fin 1 → R) * a = (0 : R) • 0 := by
    rw [zero_smul]
    exact hc.symm
  obtain ⟨a', b', ha⟩ := exists_eq_ι_mul_add_smul h0
  rw [zero_smul, add_zero] at ha
  rw [ite_eq_right (show ¬ Even (exteriorGenerator R).degree from Nat.not_even_one),
    StrictCommDGAlgebra.classIdeal_insert]
  exact Submodule.mem_sup_left ((mk_mem_mulClassRange_iff x).2 ⟨a', rfl,
    ha ▸ gradeCycles.coe_mem x, 0, zero_mem _, (add_zero _).trans ha.symm⟩)

end ExteriorSequence

section Identity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) (dA : A →ₗ[R] A)

/-- The identity of a differential graded algebra is a quasi-isomorphism. -/
theorem isQuasiIso_id : IsQuasiIso 𝒜 dA 𝒜 dA (RingHom.id A) :=
  IsQuasiIso.id 𝒜 dA

end Identity

section Tower

variable (R : Type u) [CommRing R]

/-- Over a nonzero ring, the family consisting of the element $1$ of the base of a tower is
irredundant modulo boundaries. -/
theorem isIrredundant_cycleTowerBase_one [Nontrivial R] :
    (cycleTowerBase fun _ : PUnit.{u + 1} ↦
      (1 : resolutionCoefficientRing R R PEmpty.{u + 1})).IsIrredundant :=
  isIrredundant_cycleTowerBase fun i hi ↦ by
    have hempty : ({i}ᶜ : Set PUnit.{u + 1}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun j hj ↦ hj (Subsingleton.elim j i)
    rw [hempty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hi
    exact one_ne_zero hi

/-- The family consisting of the element $1$ of the base of a tower generates the homology in
degree $0$. -/
theorem isHomologyGenerated_cycleTowerBase_one :
    (cycleTowerBase fun _ : PUnit.{u + 1} ↦
      (1 : resolutionCoefficientRing R R PEmpty.{u + 1})).IsHomologyGenerated :=
  TateStageData.isHomologyGenerated_of_cycles_le _ fun x _ ↦ by
    obtain ⟨r, rfl⟩ := (algebraMap_resolutionCoefficientRing_bijective (R := R) (S := R)
      (σ := PEmpty.{u + 1})).2 x
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.mem_sup_right
      (Submodule.smul_mem _ r (Submodule.subset_span ⟨PUnit.unit, rfl⟩))

end Tower

/-- A field has an acyclic closure of its residue field, with finitely many variables in each
degree. -/
theorem exists_isAcyclicClosure_field (k : Type u) [Field k] :
    ∃ (φ : MvPolynomial PEmpty.{u + 1} k →ₐ[k] IsLocalRing.ResidueField k)
      (T : Resolution k (IsLocalRing.ResidueField k) PEmpty.{u + 1} φ),
      T.IsAcyclicClosure ∧ ∀ i : ℕ, Finite (T.polynomialIndices i) :=
  exists_isAcyclicClosure_residueField k

end DCAG.Examples

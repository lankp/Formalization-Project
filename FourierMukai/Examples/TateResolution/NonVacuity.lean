/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureExistence
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.ExteriorHomology
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.RegularClassSequence

/-!
# Non-vacuity of the notions used for Tate resolutions of complete intersections

The notions on which the proof of [Avr98, Corollary 6.1.9] and the construction of acyclic
closures rest are satisfiable.

## Main results

* `DividedPowers.TateResolution.NonVacuity.isRegularCycleSequence_ι_one`,
  `DividedPowers.TateResolution.NonVacuity.isHomologyGeneratedFrom_ι_one`: in the exterior algebra
  of $R$ with the zero differential, the generator of degree $1$ is a regular sequence on the
  homology and generates it in positive degrees.
* `DividedPowers.TateResolution.NonVacuity.exteriorUnder`: the exterior algebra of a free module
  with the zero differential is an algebra over itself.
* `DividedPowers.TateResolution.NonVacuity.isRegularClassSequence_exteriorCycle`: in the exterior
  algebra of a free module of rank $1$ over a domain, with the zero differential, a nonzero
  constant $c$ of degree $0$, the generator $\xi$ of degree $1$ and then the element $1$ of
  degree $0$ repeated form a regular sequence.
* `DividedPowers.TateResolution.NonVacuity.isQuasiIso_id`: the identity is a
  quasi-isomorphism.
* `DividedPowers.TateResolution.NonVacuity.isIrredundant_cycleTowerBase_one`,
  `DividedPowers.TateResolution.NonVacuity.isHomologyGenerated_cycleTowerBase_one`: over a nonzero
  ring, the family consisting of the element $1$ of the base of a tower is irredundant and
  generates the homology in degree $0$.
* `DividedPowers.TateResolution.NonVacuity.exists_isAcyclicClosure_field`: a field has an
  acyclic closure of its residue field.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2, Corollary 6.1.9 and
  Construction 6.3.1.

## Tags

regular sequence, quasi-isomorphism, acyclic closure, non-vacuity
-/

namespace DividedPowers.TateResolution.NonVacuity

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

/-- The exterior algebra $\bigwedge R^r$ with the zero differential is an algebra over itself. -/
noncomputable def exteriorUnder (r : ℕ) : (exteriorDatum R r).Under :=
  TateDatum.Under.refl _

/-- The degrees $0, 1, 0, 0, \dots$ of the cycles `exteriorCycle`. -/
def exteriorCycleDegree : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- The cycles $c, \xi, 1, 1, \dots$ of $\bigwedge R = R \oplus R \xi$ with the zero differential,
of the degrees $0, 1, 0, 0, \dots$, for an element $c$ of $R$. -/
noncomputable def exteriorCycle (c : R) :
    ∀ j, (exteriorDatum R 1).cycles (exteriorCycleDegree j)
  | 0 => ⟨algebraMap R (ExteriorAlgebra R (Fin 1 → R)) c, TateDatum.mem_cycles_iff.2
      ⟨SetLike.algebraMap_mem_graded (exteriorGrade R (Fin 1 → R)) c, rfl⟩⟩
  | 1 => ⟨ExteriorAlgebra.ι R (1 : Fin 1 → R),
      TateDatum.mem_cycles_iff.2 ⟨ExteriorAlgebra.ι_mem_exteriorPower_one _, rfl⟩⟩
  | _ + 2 => ⟨(1 : ExteriorAlgebra R (Fin 1 → R)),
      TateDatum.mem_cycles_iff.2 ⟨SetLike.one_mem_graded (exteriorGrade R (Fin 1 → R)), rfl⟩⟩

variable {R}

/-- Over a domain, multiplication by a nonzero constant is injective on the exterior algebra of a
free module. -/
theorem exteriorAlgebra_smul_eq_zero [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] {c : R} (hc : c ≠ 0) {a : ExteriorAlgebra R M} (h : c • a = 0) : a = 0 := by
  refine (Submodule.mem_bot R).1 (mem_of_forall_gradedPart_mem (𝒜 := exteriorGrade R M) fun m ↦ ?_)
  have hm : c • (⟨gradedPart (exteriorGrade R M) a m, gradedPart_mem (exteriorGrade R M) a m⟩ :
      ⋀[R]^m M) = 0 := by
    refine Subtype.ext ?_
    have h' := gradedPart_mul_of_left_mem (𝒜 := exteriorGrade R M)
      (SetLike.algebraMap_mem_graded (exteriorGrade R M) c) a m
    rw [zero_add, ← Algebra.smul_def, h, gradedPart_zero, ← Algebra.smul_def] at h'
    exact h'.symm
  exact (Submodule.mem_bot R).2 (congrArg Subtype.val ((smul_eq_zero_iff_right hc).1 hm))

/-- In $\bigwedge R = R \oplus R \xi$, if $\xi a = c b$ then $a = \xi a' + c b'$ for some $a'$ and
$b'$: contract with the functional that is $1$ on $\xi$. -/
theorem exists_eq_ι_mul_add_smul {c : R} {a b : ExteriorAlgebra R (Fin 1 → R)}
    (h : ExteriorAlgebra.ι R (1 : Fin 1 → R) * a = c • b) :
    ∃ a' b', a = ExteriorAlgebra.ι R (1 : Fin 1 → R) * a' + c • b' := by
  refine ⟨Koszul.contraction (LinearMap.proj 0) a, Koszul.contraction (LinearMap.proj 0) b, ?_⟩
  have h' := congrArg (Koszul.contraction (LinearMap.proj (0 : Fin 1))) h
  rw [Koszul.contraction_ι_mul, map_smul, LinearMap.proj_apply, Pi.one_apply, one_smul] at h'
  rw [← h', add_sub_cancel]

/-- Over a domain, for $c \ne 0$, the first $n$ of the cycles $c, \xi, 1, 1, \dots$ of
$\bigwedge R = R \oplus R \xi$ with the zero differential, of degrees $0, 1, 0, 0, \dots$, form a
regular sequence, for every $n$. -/
theorem isRegularClassSequence_exteriorCycle [IsDomain R] {c : R} (hc : c ≠ 0) (n : ℕ) :
    (exteriorDatum R 1).IsRegularClassSequence exteriorCycleDegree (exteriorCycle R c) n := by
  rintro (_ | _ | j) - (a : ExteriorAlgebra R (Fin 1 → R)) ha h
  · rw [TateDatum.classIdeal_zero] at h
    obtain ⟨e, he⟩ := h
    have h0 : c • a = 0 := (Algebra.smul_def c a).trans he.symm
    rw [exteriorAlgebra_smul_eq_zero hc h0]
    exact zero_mem _
  · obtain ⟨b, -, hb⟩ := (TateDatum.mem_classIdeal_succ_iff _ _ _).1 h
    rw [TateDatum.classIdeal_zero] at hb
    obtain ⟨e, he⟩ := hb
    obtain ⟨a', b', rfl⟩ := exists_eq_ι_mul_add_smul
      ((sub_eq_zero.1 he.symm).trans (Algebra.smul_def c b).symm)
    refine (TateDatum.mem_classIdeal_succ_iff _ _ _).2 ⟨a', rfl, ?_⟩
    refine (TateDatum.mem_classIdeal_succ_iff _ _ _).2 ⟨b', rfl, ?_⟩
    rw [TateDatum.classIdeal_zero]
    have h0 : ExteriorAlgebra.ι R (1 : Fin 1 → R) * a' + c • b' -
        ExteriorAlgebra.ι R (1 : Fin 1 → R) * a' - algebraMap R _ c * b' = 0 := by
      rw [add_sub_cancel_left, Algebra.smul_def, sub_self]
    exact ⟨0, h0.symm⟩
  · have h1 : a ∈ (exteriorDatum R 1).classIdeal _ (exteriorCycle R c) (j + 2) :=
      (one_mul a).symm ▸ h
    exact h1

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

end DividedPowers.TateResolution.NonVacuity

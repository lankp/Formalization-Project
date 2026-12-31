/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TateColimitResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.BoundaryKernel
public import Preliminaries.DividedPowerAlgebra.TateResolution.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateColimitDifferential
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation

/-!
# Tate's resolution

For a surjection $\varphi : R[x_i] \to S$, Tate's sequence with base $R[x_i]$ and ideal
$\ker \varphi$ has a colimit that is a resolution of $S$: a differential graded algebra with
divided powers and part $R[x_i]$ of degree $0$, free over $R$ in every degree.

## Main definitions

* `DividedPowers.TateResolution.tateResolution`: this resolution.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

/-- The ring $R[x_i]$ in the universe of the resolution, which also contains the universe of $S$. It
is an abbreviation so that the ring structure is found. -/
abbrev resolutionCoefficientRing (R : Type u) (_S : Type v) (σ : Type w) [CommRing R] :
    Type (max u v w) := ULift.{max v w} (MvPolynomial σ R)

/-- The isomorphism with $R[x_i]$. -/
noncomputable def resolutionCoefficientEquiv (R : Type u) (S : Type v) (σ : Type w)
    [CommRing R] : resolutionCoefficientRing R S σ ≃ₐ[R] MvPolynomial σ R :=
  ULift.algEquiv

section Resolution

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]
  (φ : MvPolynomial σ R →ₐ[R] S)

/-- The homomorphism $\varphi$ on this copy of $R[x_i]$. -/
noncomputable def resolutionPresentation : resolutionCoefficientRing R S σ →ₐ[R] S :=
  φ.comp (resolutionCoefficientEquiv R S σ).toAlgHom

/-- The base of the sequence: $R[x_i]$ in degree $0$ with the ideal $\ker \varphi$. This and the
next two are abbreviations so that the lemmas on Tate's sequence apply. -/
noncomputable abbrev resolutionBase : TateStageData.{u, max v w} R 0 :=
  tateBase (R := R) (resolutionCoefficientRing R S σ)
    (RingHom.ker (resolutionPresentation φ))

/-- The colimit of the sequence. -/
noncomputable abbrev resolutionAlgebra : GradedDPAlgebra.{u, max u v w} R :=
  tateColimit (resolutionBase φ)

/-- The differential on the colimit. -/
noncomputable abbrev resolutionDifferential :
    (resolutionAlgebra φ).carrier →ₗ[R] (resolutionAlgebra φ).carrier :=
  tateColimitDifferential (resolutionBase φ)

/-- The homomorphism from $R[x_i]$ to the colimit. -/
noncomputable def resolutionCoefficient :
    MvPolynomial σ R →ₐ[R] (resolutionAlgebra φ).carrier :=
  (tateCoefficient (resolutionBase φ)).hom.comp
    (resolutionCoefficientEquiv R S σ).symm.toAlgHom

/-- The variables of all degrees. -/
noncomputable def resolutionVariable
    (j : Σ n : ℕ, tateIndex (resolutionBase φ) n) : (resolutionAlgebra φ).carrier :=
  tateVariable (resolutionBase φ) j.1 j.2

/-- The variables of the $n$-th step have degree $n + 1$. -/
theorem resolutionVariable_mem (j : Σ n : ℕ, tateIndex (resolutionBase φ) n) :
    resolutionVariable φ j ∈ (resolutionAlgebra φ).grade (j.1 + 1) :=
  tateVariable_mem (resolutionBase φ) j.1 j.2

/-- The image of $R[x_i]$ lies in degree $0$. -/
theorem resolutionCoefficient_mem_grade_zero (p : MvPolynomial σ R) :
    resolutionCoefficient φ p ∈ (resolutionAlgebra φ).grade 0 :=
  (tateCoefficient (resolutionBase φ)).map_grade 0 _
    (mem_degreeZeroGrade_zero R (resolutionCoefficientRing R S σ) _)

/-- The homomorphism from $R[x_i]$ is injective. -/
theorem resolutionCoefficient_injective :
    Function.Injective (resolutionCoefficient φ) :=
  (tateInclusion_injective (resolutionBase φ) 0).comp
    (resolutionCoefficientEquiv R S σ).symm.injective

private theorem resolutionCoefficient_equiv (b : resolutionCoefficientRing R S σ) :
    resolutionCoefficient φ (resolutionCoefficientEquiv R S σ b) =
      (tateCoefficient (resolutionBase φ)).hom b :=
  congrArg (tateCoefficient (resolutionBase φ)).hom
    ((resolutionCoefficientEquiv R S σ).symm_apply_apply b)

/-- Its image is the image of the base of the sequence. -/
theorem range_resolutionCoefficient :
    Set.range (resolutionCoefficient φ) =
      Set.range (tateCoefficient (resolutionBase φ)).hom := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hy
    exact ⟨(resolutionCoefficientEquiv R S σ).symm p, rfl⟩
  · obtain ⟨b, rfl⟩ := hy
    exact ⟨_, resolutionCoefficient_equiv φ b⟩

/-- The colimit is a differential graded algebra. -/
instance resolutionDifferential_isDGA :
    IsDifferentialGradedAlgebra (resolutionAlgebra φ).grade (resolutionDifferential φ) :=
  tateColimitDga (resolutionBase φ)

/-- Its divided powers are compatible with the differential. -/
instance resolutionDifferential_isCompatible :
    IsCompatibleWithDifferential (resolutionAlgebra φ).gamma (resolutionDifferential φ) :=
  tateColimitCompatible (resolutionBase φ)

/-- The part of degree $0$ of the colimit is $R[x_i]$. -/
theorem mem_resolutionAlgebra_grade_zero_iff (a : (resolutionAlgebra φ).carrier) :
    a ∈ (resolutionAlgebra φ).grade 0 ↔ ∃ p : MvPolynomial σ R, resolutionCoefficient φ p = a := by
  refine (mem_tateColimit_grade_zero_iff (R := R) (resolutionCoefficientRing R S σ)
    (RingHom.ker (resolutionPresentation φ)) a).trans ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hy
    exact ⟨_, (resolutionCoefficient_equiv φ q).trans hq⟩
  · obtain ⟨p, hp⟩ := hy
    exact ⟨(resolutionCoefficientEquiv R S σ).symm p, hp⟩

/-- Every element of the colimit lies in a finite stage of the variables. -/
theorem resolutionAlgebra_finite_support (x : (resolutionAlgebra φ).carrier) :
    ∃ T : Finset (Σ n : ℕ, tateIndex (resolutionBase φ) n),
      x ∈ finiteVariableStage (resolutionAlgebra φ).gamma (resolutionCoefficient φ)
        (resolutionVariable φ) T := by
  obtain ⟨T, hT⟩ := chainColimit_finite_support (tateAlgebra (resolutionBase φ))
    (tateStep (resolutionBase φ)) (tateIndex (resolutionBase φ))
    (tateGenerator (resolutionBase φ)) (fun n ↦ n + 1) (fun n ↦ n.succ_pos)
    (tateStage_isSetVariableExtension (resolutionBase φ)) (resolutionVariable φ)
    (fun n j ↦ ⟨⟨n, j⟩, rfl⟩) x
  refine ⟨T, ?_⟩
  rwa [finiteVariableStage_congr_coefficient (resolutionAlgebra φ).gamma
    (tateCoefficient (resolutionBase φ)).hom (resolutionVariable φ) (resolutionCoefficient φ)
    (range_resolutionCoefficient φ) T]

/-- The colimit has the mapping property for $R[x_i]$ and the variables. -/
theorem resolutionAlgebra_hasVariableMappingProperty :
    HasVariableMappingProperty (resolutionAlgebra φ).gamma (resolutionCoefficient φ)
      (resolutionVariable φ) := by
  intro E f hf t ht
  obtain ⟨F, hF1, hF2⟩ := tateColimit_exists_gradedDPHom (resolutionBase φ) E
    (degreeZeroDPHom R (resolutionCoefficientRing R S σ) E
      (f.comp (resolutionCoefficientEquiv R S σ).toAlgHom) (fun p ↦ hf _))
    (fun n j ↦ t ⟨n, j⟩) (fun n j ↦ ht ⟨n, j⟩)
  refine ⟨F.hom.toRingHom, fun p ↦ ?_, fun j ↦ hF2 j.1 j.2, F.map_grade, F.map_dpow⟩
  refine (hF1 ((resolutionCoefficientEquiv R S σ).symm p)).trans ?_
  change f (resolutionCoefficientEquiv R S σ ((resolutionCoefficientEquiv R S σ).symm p)) = f p
  rw [AlgEquiv.apply_symm_apply]

/-- The coefficients have degree $0$ and the variables are homogeneous. -/
instance resolutionIsHomogeneousVariableFamily :
    IsHomogeneousVariableFamily (resolutionAlgebra φ).grade (resolutionCoefficient φ)
      (resolutionVariable φ) where
  coefficient_mem := resolutionCoefficient_mem_grade_zero φ
  variable_homogeneous j := ⟨j.1 + 1, resolutionVariable_mem φ j⟩

/-- The colimit is a graded divided power polynomial algebra over $R[x_i]$. -/
noncomputable def resolutionPolynomial :
    GradedDividedPowerPolynomial (resolutionAlgebra φ).grade (resolutionAlgebra φ).gamma
      (resolutionCoefficient φ) :=
  gradedDividedPowerPolynomialOfMappingProperty (resolutionAlgebra φ).gamma
    (resolutionCoefficient φ) (resolutionVariable φ) (resolutionVariable_mem φ)
    (resolutionCoefficient_injective φ) (resolutionAlgebra_finite_support φ)
    (resolutionAlgebra_hasVariableMappingProperty φ)

end Resolution

section Augmentation

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]
  (φ : MvPolynomial σ R →ₐ[R] S)

/-- There is a homomorphism of graded algebras with divided powers from the colimit to $S$ in degree
$0$ that is $\varphi$ on $R[x_i]$ and zero at the variables. -/
theorem exists_resolutionAugmentation :
    ∃ F : GradedDPHom (resolutionAlgebra φ) (degreeZeroDPAlgebra R S),
      (∀ p : resolutionCoefficientRing R S σ,
          F.hom ((tateCoefficient (resolutionBase φ)).hom p) = resolutionPresentation φ p) ∧
        (∀ (n : ℕ) (j : tateIndex (resolutionBase φ) n),
          F.hom (tateVariable (resolutionBase φ) n j) = 0) :=
  tateColimit_exists_gradedDPHom (resolutionBase φ) (degreeZeroDPAlgebra R S)
    (degreeZeroDPHom R (resolutionCoefficientRing R S σ) (degreeZeroDPAlgebra R S)
      (show resolutionCoefficientRing R S σ →ₐ[R] S from resolutionPresentation φ)
      (fun _ ↦ mem_degreeZeroGrade_zero R S _))
    (fun _ _ ↦ 0) (fun _ _ ↦ Submodule.zero_mem _)

/-- The augmentation, a homomorphism from the colimit to $S$ that is $\varphi$ on $R[x_i]$ and zero
at the variables. -/
noncomputable def resolutionAugmentation :
    GradedDPHom (resolutionAlgebra φ) (degreeZeroDPAlgebra R S) :=
  (exists_resolutionAugmentation φ).choose

/-- The augmentation is $\varphi$ on the base of the sequence. -/
theorem resolutionAugmentation_base (p : resolutionCoefficientRing R S σ) :
    (resolutionAugmentation φ).hom ((tateCoefficient (resolutionBase φ)).hom p) =
      resolutionPresentation φ p :=
  (exists_resolutionAugmentation φ).choose_spec.1 p

/-- The augmentation vanishes in positive degrees. -/
theorem resolutionAugmentation_positive {n : ℕ} (hn : n ≠ 0)
    {a : (resolutionAlgebra φ).carrier} (ha : a ∈ (resolutionAlgebra φ).grade n) :
    (resolutionAugmentation φ).hom a = 0 :=
  eq_zero_of_mem_degreeZeroDPAlgebra_grade R S hn
    ((resolutionAugmentation φ).map_grade n a ha)

/-- The augmentation is $\varphi$ on $R[x_i]$. -/
theorem resolutionAugmentation_coefficient (p : MvPolynomial σ R) :
    (resolutionAugmentation φ).hom (resolutionCoefficient φ p) = φ p := by
  refine (resolutionAugmentation_base φ ((resolutionCoefficientEquiv R S σ).symm p)).trans ?_
  change φ (resolutionCoefficientEquiv R S σ ((resolutionCoefficientEquiv R S σ).symm p)) = φ p
  rw [AlgEquiv.apply_symm_apply]

/-- The augmentation vanishes at the boundaries of the variables. -/
theorem resolutionAugmentation_differential_variable
    (j : Σ n : ℕ, tateIndex (resolutionBase φ) n) :
    (resolutionAugmentation φ).hom
      (resolutionDifferential φ (resolutionVariable φ j)) = 0 := by
  obtain ⟨n, j⟩ := j
  have hD : resolutionDifferential φ (resolutionVariable φ ⟨n, j⟩) =
      (tateInclusion (resolutionBase φ) n).hom (tateCycle (resolutionBase φ) n j) :=
    tateColimitDifferential_variable (resolutionBase φ) n j
  rw [hD]
  match n with
  | 0 =>
      have hker : resolutionPresentation φ (tateCycle (resolutionBase φ) 0 j) = 0 :=
        RingHom.mem_ker.1 j.2
      exact (resolutionAugmentation_base φ (tateCycle (resolutionBase φ) 0 j)).trans hker
  | m + 1 =>
      refine resolutionAugmentation_positive φ (Nat.succ_ne_zero m) ?_
      exact (tateInclusion (resolutionBase φ) (m + 1)).map_grade (m + 1) _
        (tateCycle_mem (resolutionBase φ) (m + 1) j)

/-- The augmentation vanishes at all boundaries. -/
theorem resolutionAugmentation_differential (x : (resolutionAlgebra φ).carrier) :
    (resolutionAugmentation φ).hom (resolutionDifferential φ x) = 0 := by
  obtain ⟨T, hT⟩ := resolutionAlgebra_finite_support φ x
  exact map_differential_eq_zero_of_mem_finiteVariableStage (𝒜 := (resolutionAlgebra φ).grade)
    (resolutionAlgebra φ).gamma (resolutionCoefficient φ) (resolutionVariable φ)
    (resolutionCoefficient_mem_grade_zero φ) (fun j ↦ j.1 + 1) (resolutionVariable_mem φ)
    (resolutionAugmentation_differential_variable φ) T hT

/-- Every element of degree $0$ in the kernel of the augmentation is the boundary of an element of
degree $1$. -/
theorem exists_resolutionDifferential_eq_of_mem_grade_zero (a : (resolutionAlgebra φ).carrier)
    (ha : a ∈ (resolutionAlgebra φ).grade 0) (haug : (resolutionAugmentation φ).hom a = 0) :
    ∃ b ∈ (resolutionAlgebra φ).grade 1, resolutionDifferential φ b = a := by
  obtain ⟨p, rfl⟩ := (mem_resolutionAlgebra_grade_zero_iff φ a).1 ha
  have hker : (resolutionCoefficientEquiv R S σ).symm p ∈ RingHom.ker (resolutionPresentation φ) :=
    (resolutionAugmentation_base φ _).symm.trans haug
  obtain ⟨j, hj⟩ := exists_tateBase_cycle_eq.{u, max v w} (R := R)
    (resolutionCoefficientRing R S σ) (RingHom.ker (resolutionPresentation φ)) hker
  obtain ⟨b, hb, hdb⟩ := exists_tateColimitDifferential_boundary_of_base (resolutionBase φ) j
  exact ⟨b, hb, hdb.trans (congrArg (tateCoefficient (resolutionBase φ)).hom hj)⟩

end Augmentation

section Existence

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]

/-- Every surjection $\varphi : R[x_i] \to S$ extends to a resolution of $S$ that is a differential
graded algebra with divided powers, free over $R$ in every degree, and a graded divided power
polynomial algebra over its part $R[x_i]$ of degree $0$. -/
@[stacks 09PN "resolution of any polynomial presentation"]
noncomputable def tateResolution (φ : MvPolynomial σ R →ₐ[R] S)
    (hφ : Function.Surjective φ) : Resolution R S σ φ where
  A := (resolutionAlgebra φ).carrier
  ring := (resolutionAlgebra φ).ring
  algebra := (resolutionAlgebra φ).algebra
  grade := (resolutionAlgebra φ).grade
  graded := (resolutionAlgebra φ).graded
  free := fun n ↦ (resolutionPolynomial φ).free_grade n
  strict := (resolutionAlgebra φ).strict
  gamma := (resolutionAlgebra φ).gamma
  differential := resolutionDifferential φ
  dga := resolutionDifferential_isDGA φ
  compatible := resolutionDifferential_isCompatible φ
  coefficient := resolutionCoefficient φ
  augmentation := (resolutionAugmentation φ).hom
  polynomial := resolutionPolynomial φ
  augmentation_surjective := by
    intro s
    obtain ⟨p, hp⟩ := hφ s
    exact ⟨resolutionCoefficient φ p, (resolutionAugmentation_coefficient φ p).trans hp⟩
  degree_zero := mem_resolutionAlgebra_grade_zero_iff φ
  augmentation_coefficient := AlgHom.ext (resolutionAugmentation_coefficient φ)
  augmentation_positive := fun n a hn ha ↦
    resolutionAugmentation_positive φ (Nat.pos_iff_ne_zero.1 hn) ha
  augmentation_differential := resolutionAugmentation_differential φ
  exact_zero := exists_resolutionDifferential_eq_of_mem_grade_zero φ
  exact_positive := by
    intro n a hn ha hda
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
    exact exists_tateColimitDifferential_boundary_of_cycle (resolutionBase φ) m ha hda

end Existence

end DividedPowers.TateResolution

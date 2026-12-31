/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.DividedPowerAlgebra.TateResolution.AcyclicClosure
public import Preliminaries.DividedPowerAlgebra.TateResolution.BoundaryKernel
public import Preliminaries.DividedPowerAlgebra.TateResolution.CycleTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.QuotientPresentation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation

/-!
# The resolution given by a tower killing prescribed cycles

Let $\varphi \colon R[x_i] \to S$ be a surjection from a polynomial ring and let $t$ be a family
generating $\ker\varphi$.  Adjoin to $R[x_i]$ variables of degree $1$ with differentials the
members of $t$, and then, for $n \ge 1$, variables of degree $n + 1$ whose differentials are
cycles of degree $n$ whose classes generate the homology in degree $n$ of the algebra obtained so
far.  The colimit $A$ is a divided power differential graded algebra, free over $R$ in every
degree, a divided power polynomial algebra over $R[x_i]$ on the variables adjoined, and
$A \to S$ is a quasi-isomorphism.

## Main definitions

* `DividedPowers.TateResolution.cycleTowerBase`: the base of the tower, the polynomial ring with
  the family `t`.
* `DividedPowers.TateResolution.cycleTowerCoefficient`, `cycleTowerPolynomial`,
  `cycleTowerAugmentation`: the map from the polynomial ring, the presentation of the colimit as
  a divided power polynomial algebra, and the augmentation to `S`.
* `DividedPowers.TateResolution.cycleTowerResolution`: the colimit as a `Resolution`.

## Main results

* `DividedPowers.TateResolution.exists_resolution_cycleTower`: the resolution, with its variables
  and their differentials expressed in the stages of the tower.
* `DividedPowers.TateResolution.exists_resolution_cycleTower_of_isIrredundant`: if the families
  killed are irredundant modulo boundaries, the boundaries of the variables of each degree of the
  resolution are irredundant modulo the boundaries of the subalgebra on the variables of lower
  degree.

## Implementation notes

The tower is `cycleTowerStage`; the adjunction of one family of variables is AxiomMath's
`exists_tateStep` (Stacks, Tag 09PN) and the colimit is AxiomMath's `chainColimit`.  The
case of one fixed choice of finite families over a Noetherian ring is AxiomMath's
`finiteTateResolution`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.3.1.
* [Stacks] The Stacks Project, Tag 09PN.

## Tags

Tate resolution, divided power variable, acyclic closure
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

attribute [local instance] TateDatum.dga TateDatum.compatible

/-! ### The base of the tower and the polynomial ring -/

section Base

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R]

/-- The base of a tower resolving `φ`: the polynomial ring in degree `0` with a family `t`
of its elements to be killed by the variables of degree `1`. -/
noncomputable def cycleTowerBase {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ) :
    TateStageData.{u, max v w} R 0 where
  datum := tateDatumOfZeroDifferential (degreeZeroDPAlgebra R (resolutionCoefficientRing R S σ))
  kill := J
  value := t
  value_mem _ := mem_degreeZeroGrade_zero R (resolutionCoefficientRing R S σ) _
  value_cycle _ := LinearMap.congr_fun (tateDatumOfZeroDifferential_differential _) _

/-- The algebra of the base of the tower is the polynomial ring with the zero differential. -/
@[simp]
theorem cycleTowerBase_datum {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ) :
    (cycleTowerBase t).datum =
      tateDatumOfZeroDifferential (degreeZeroDPAlgebra R (resolutionCoefficientRing R S σ)) :=
  rfl

/-- The family killed after the base of the tower is indexed by the index set of `t`. -/
@[simp]
theorem cycleTowerBase_kill {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ) :
    (cycleTowerBase t).kill = J :=
  rfl

/-- The family killed after the base of the tower is `t`. -/
@[simp]
theorem cycleTowerBase_value {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ)
    (j : J) : (cycleTowerBase t).value j = t j :=
  rfl

/-- The base of the tower has no boundaries other than `0`. -/
theorem boundaries_cycleTowerBase {J : Type (max u v w)}
    (t : J → resolutionCoefficientRing R S σ) (m : ℕ) :
    (cycleTowerBase t).datum.boundaries m = ⊥ :=
  TateDatum.boundaries_tateDatumOfZeroDifferential _ m

/-- A family of elements of the polynomial ring of which no member lies in the ideal generated
by the others is irredundant modulo boundaries as the family of the base of the tower: the base
has no boundaries other than `0`, and all its elements have degree `0`. -/
theorem isIrredundant_cycleTowerBase {J : Type (max u v w)}
    {t : J → resolutionCoefficientRing R S σ}
    (ht : ∀ i : J, t i ∉ Ideal.span (t '' {i}ᶜ)) : (cycleTowerBase t).IsIrredundant := by
  intro i hi
  have hmul (a b : resolutionCoefficientRing R S σ) (hb : b ∈ Submodule.span R (t '' {i}ᶜ)) :
      a * b ∈ Ideal.span (t '' {i}ᶜ) :=
    Ideal.mul_mem_left _ a (Submodule.span_le_restrictScalars R _ _ hb)
  have hle : ∀ x ∈ (cycleTowerBase t).datum.algebra.grade 0 *
      Submodule.span R ((cycleTowerBase t).value '' {i}ᶜ), x ∈ Ideal.span (t '' {i}ᶜ) :=
    fun x hx ↦ Submodule.mul_induction_on hx (fun a _ b hb ↦ hmul a b hb)
      fun _ _ hx hy ↦ Ideal.add_mem _ hx hy
  rw [boundaries_cycleTowerBase, bot_sup_eq] at hi
  exact ht i (hle _ hi)

variable {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ)
  {X : ∀ n : ℕ, TateStageData.{u, max v w} R n → Type z} (x₀ : X 0 (cycleTowerBase t))
  (next : ∀ (n : ℕ) (B : TateStageData.{u, max v w} R n), X n B →
    Σ K : (Σ J : Type (max u v w), J → (tateStepDatum B).cycles (n + 1)), X (n + 1) (B.next K))

/-- Every element of the base of the tower has degree `0`. -/
theorem mem_cycleTowerAlgebra_zero_grade_zero
    (p : (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0).carrier) :
    p ∈ (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0).grade 0 :=
  mem_degreeZeroGrade_zero R (resolutionCoefficientRing R S σ) p

/-- An algebra map from the base of the tower into the degree `0` of a graded divided power
algebra is a map of graded divided power algebras. -/
theorem exists_gradedDPHom_cycleTowerAlgebra_zero (E : GradedDPAlgebra.{u, max u v w} R)
    (f : (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0).carrier →ₐ[R] E.carrier)
    (hf : ∀ p : (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0).carrier, f p ∈ E.grade 0) :
    ∃ F : GradedDPHom (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0) E,
      ∀ p : (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0).carrier, F.hom p = f p :=
  ⟨degreeZeroDPHom R (resolutionCoefficientRing R S σ) E f hf,
    DFunLike.congr_fun (degreeZeroDPHom_hom R (resolutionCoefficientRing R S σ) E f hf)⟩

/-- Over the polynomial ring in no variables, the base of the tower consists of the
constants. -/
theorem algebraMap_cycleTowerAlgebra_zero_surjective [IsEmpty σ] :
    Function.Surjective (algebraMap R (cycleTowerAlgebra (cycleTowerBase t) x₀ next 0).carrier) :=
  (algebraMap_resolutionCoefficientRing_bijective (S := S) (σ := σ)).2

/-- The map from the polynomial ring to the colimit of the tower over it. -/
noncomputable def cycleTowerCoefficient :
    MvPolynomial σ R →ₐ[R] (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier :=
  (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom.comp
    (resolutionCoefficientEquiv R S σ).symm.toAlgHom

/-- The map from the polynomial ring is the map from the base of the tower, read through the
identification of the base with the polynomial ring. -/
theorem cycleTowerCoefficient_apply (p : MvPolynomial σ R) :
    cycleTowerCoefficient t x₀ next p =
      (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom
        ((resolutionCoefficientEquiv R S σ).symm p) :=
  rfl

/-- The polynomial ring and the base of the tower have the same image in the colimit. -/
theorem range_cycleTowerCoefficient :
    Set.range (cycleTowerCoefficient t x₀ next) =
      Set.range (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom :=
  (resolutionCoefficientEquiv R S σ).symm.surjective.range_comp
    (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom

/-- The polynomial ring maps into degree `0` of the colimit. -/
theorem cycleTowerCoefficient_mem_grade_zero (p : MvPolynomial σ R) :
    cycleTowerCoefficient t x₀ next p ∈ (cycleTowerColimit (cycleTowerBase t) x₀ next).grade 0 :=
  (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).map_grade 0 _
    (mem_degreeZeroGrade_zero R (resolutionCoefficientRing R S σ) _)

/-- The map from the polynomial ring to the colimit is injective. -/
theorem cycleTowerCoefficient_injective : Function.Injective (cycleTowerCoefficient t x₀ next) :=
  (cycleTowerInclusion_injective (cycleTowerBase t) x₀ next 0).comp
    (resolutionCoefficientEquiv R S σ).symm.injective

/-- The polynomial ring maps into the image of every stage of the tower. -/
theorem cycleTowerCoefficient_mem_range_cycleTowerInclusion (n : ℕ) (p : MvPolynomial σ R) :
    cycleTowerCoefficient t x₀ next p ∈
      (cycleTowerInclusion (cycleTowerBase t) x₀ next n).hom.range :=
  ⟨(chainMap (cycleTowerAlgebra (cycleTowerBase t) x₀ next)
    (cycleTowerStep (cycleTowerBase t) x₀ next)
      (Nat.zero_le n)).hom ((resolutionCoefficientEquiv R S σ).symm p),
    chainColimitInclusion_chainMap (cycleTowerAlgebra (cycleTowerBase t) x₀ next)
      (cycleTowerStep (cycleTowerBase t) x₀ next) (Nat.zero_le n) _⟩

/-- An element of degree `0` of the colimit comes from the base of the tower. -/
theorem exists_cycleTowerInclusion_zero_eq_of_mem_grade_zero
    {a : (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier}
    (ha : a ∈ (cycleTowerColimit (cycleTowerBase t) x₀ next).grade 0) :
    ∃ q : resolutionCoefficientRing R S σ,
      (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom q = a := by
  obtain ⟨z, -, hz⟩ := exists_cycleTowerInclusion_eq_of_mem_grade (cycleTowerBase t) x₀ next 0 ha
  exact ⟨z, hz⟩

/-- The part of degree `0` of the colimit is the polynomial ring. -/
theorem mem_cycleTowerColimit_grade_zero_iff
    (a : (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier) :
    a ∈ (cycleTowerColimit (cycleTowerBase t) x₀ next).grade 0 ↔
      ∃ p : MvPolynomial σ R, cycleTowerCoefficient t x₀ next p = a := by
  rw [← Set.mem_range, range_cycleTowerCoefficient]
  refine ⟨exists_cycleTowerInclusion_zero_eq_of_mem_grade_zero t x₀ next, fun ⟨p, hp⟩ ↦ ?_⟩
  exact hp ▸ (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).map_grade 0 p
    (mem_degreeZeroGrade_zero R (resolutionCoefficientRing R S σ) p)

/-- Every element of the colimit lies in the subring generated by the polynomial ring, finitely
many variables and their divided powers. -/
theorem exists_mem_finiteVariableStage_cycleTowerCoefficient
    (x : (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier) :
    ∃ T : Finset (Σ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).kill),
      x ∈ finiteVariableStage (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma
        (cycleTowerCoefficient t x₀ next) (cycleTowerVariable (cycleTowerBase t) x₀ next) T := by
  obtain ⟨T, hT⟩ := exists_mem_finiteVariableStage_cycleTowerColimit (cycleTowerBase t) x₀ next x
  refine ⟨T, ?_⟩
  rwa [finiteVariableStage_congr_coefficient (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma
    (cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom
      (cycleTowerVariable (cycleTowerBase t) x₀ next)
    (cycleTowerCoefficient t x₀ next) (range_cycleTowerCoefficient t x₀ next) T]

/-- The colimit is free on the polynomial ring and the variables: an algebra map out of the
polynomial ring into degree `0` and a homogeneous element of degree `n + 1` for each variable of
degree `n + 1` extend to a map of graded divided power algebras. -/
theorem hasVariableMappingProperty_cycleTowerCoefficient :
    HasVariableMappingProperty (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma
      (cycleTowerCoefficient t x₀ next) (cycleTowerVariable (cycleTowerBase t) x₀ next) := by
  intro E f hf g hg
  obtain ⟨F, hF1, hF2⟩ := exists_gradedDPHom_cycleTowerColimit (cycleTowerBase t) x₀ next E
    (degreeZeroDPHom R (resolutionCoefficientRing R S σ) E
      (f.comp (resolutionCoefficientEquiv R S σ).toAlgHom) (fun p ↦ hf _)) g hg
  exact ⟨F.hom.toRingHom,
    fun p ↦ (hF1 _).trans (congrArg f ((resolutionCoefficientEquiv R S σ).apply_symm_apply p)),
    hF2, F.map_grade, F.map_dpow⟩

/-- The polynomial ring lies in degree `0` of the colimit and the variables are homogeneous. -/
instance instIsHomogeneousVariableFamilyCycleTowerCoefficient :
    IsHomogeneousVariableFamily (cycleTowerColimit (cycleTowerBase t) x₀ next).grade
      (cycleTowerCoefficient t x₀ next) (cycleTowerVariable (cycleTowerBase t) x₀ next) where
  coefficient_mem := cycleTowerCoefficient_mem_grade_zero t x₀ next
  variable_homogeneous j := ⟨j.1 + 1, cycleTowerVariable_mem_grade (cycleTowerBase t) x₀ next j⟩

/-- The colimit of the tower is a graded divided power polynomial algebra over the polynomial
ring on the variables adjoined by the tower. -/
noncomputable def cycleTowerPolynomial :
    GradedDividedPowerPolynomial (cycleTowerColimit (cycleTowerBase t) x₀ next).grade
      (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma (cycleTowerCoefficient t x₀ next) :=
  gradedDividedPowerPolynomialOfMappingProperty (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma
    (cycleTowerCoefficient t x₀ next) (cycleTowerVariable (cycleTowerBase t) x₀ next)
    (cycleTowerVariable_mem_grade (cycleTowerBase t) x₀ next)
    (cycleTowerCoefficient_injective t x₀ next)
    (exists_mem_finiteVariableStage_cycleTowerCoefficient t x₀ next)
    (hasVariableMappingProperty_cycleTowerCoefficient t x₀ next)

/-- The variables of degree `n + 1` of the presentation are indexed by the family killed after
the stage `n`. -/
@[simp]
theorem cycleTowerPolynomial_indices (n : ℕ) :
    (cycleTowerPolynomial t x₀ next).indices n =
      (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).kill :=
  congrFun (gradedDividedPowerPolynomialOfMappingProperty_indices _ _ _ _ _ _ _) n

/-- The variables of the presentation are the variables adjoined by the tower. -/
@[simp]
theorem cycleTowerPolynomial_generator :
    (cycleTowerPolynomial t x₀ next).generator = cycleTowerVariable (cycleTowerBase t) x₀ next :=
  gradedDividedPowerPolynomialOfMappingProperty_generator _ _ _ _ _ _ _

end Base

/-! ### The augmentation -/

section Augmentation

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]
  (φ : MvPolynomial σ R →ₐ[R] S) {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ)
  {X : ∀ n : ℕ, TateStageData.{u, max v w} R n → Type z} (x₀ : X 0 (cycleTowerBase t))
  (next : ∀ (n : ℕ) (B : TateStageData.{u, max v w} R n), X n B →
    Σ K : (Σ J : Type (max u v w), J → (tateStepDatum B).cycles (n + 1)), X (n + 1) (B.next K))

/-- There is a map of graded divided power algebras from the colimit to `S` in degree `0`
which is `φ` on the polynomial ring and kills the variables. -/
private theorem exists_cycleTowerAugmentation :
    ∃ F : GradedDPHom (cycleTowerColimit (cycleTowerBase t) x₀ next) (degreeZeroDPAlgebra R S),
      (∀ p : resolutionCoefficientRing R S σ,
          F.hom ((cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom p) =
            resolutionPresentation φ p) ∧
        ∀ j, F.hom (cycleTowerVariable (cycleTowerBase t) x₀ next j) = 0 :=
  exists_gradedDPHom_cycleTowerColimit (cycleTowerBase t) x₀ next (degreeZeroDPAlgebra R S)
    (degreeZeroDPHom R (resolutionCoefficientRing R S σ) (degreeZeroDPAlgebra R S)
      (resolutionPresentation φ : resolutionCoefficientRing R S σ →ₐ[R] S)
      (fun _ ↦ mem_degreeZeroGrade_zero R S _))
    (fun _ ↦ 0) (fun _ ↦ Submodule.zero_mem _)

/-- The augmentation of the colimit of the tower: the map of graded divided power algebras to
`S`, placed in degree `0`, which is `φ` on the polynomial ring and kills the variables. -/
@[no_expose] noncomputable def cycleTowerAugmentation :
    GradedDPHom (cycleTowerColimit (cycleTowerBase t) x₀ next) (degreeZeroDPAlgebra R S) :=
  (exists_cycleTowerAugmentation φ t x₀ next).choose

/-- The augmentation is the presentation on the base of the tower. -/
theorem cycleTowerAugmentation_cycleTowerInclusion_zero (p : resolutionCoefficientRing R S σ) :
    (cycleTowerAugmentation φ t x₀ next).hom
        ((cycleTowerInclusion (cycleTowerBase t) x₀ next 0).hom p) = resolutionPresentation φ p :=
  (exists_cycleTowerAugmentation φ t x₀ next).choose_spec.1 p

/-- The augmentation kills the variables. -/
theorem cycleTowerAugmentation_cycleTowerVariable
    (j : Σ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).kill) :
    (cycleTowerAugmentation φ t x₀ next).hom
      (cycleTowerVariable (cycleTowerBase t) x₀ next j) = 0 :=
  (exists_cycleTowerAugmentation φ t x₀ next).choose_spec.2 j

/-- The augmentation is `φ` on the polynomial ring. -/
theorem cycleTowerAugmentation_cycleTowerCoefficient (p : MvPolynomial σ R) :
    (cycleTowerAugmentation φ t x₀ next).hom (cycleTowerCoefficient t x₀ next p) = φ p :=
  (cycleTowerAugmentation_cycleTowerInclusion_zero φ t x₀ next _).trans
    (congrArg φ ((resolutionCoefficientEquiv R S σ).apply_symm_apply p))

/-- The augmentation kills the elements of positive degree. -/
theorem cycleTowerAugmentation_eq_zero_of_mem_grade {n : ℕ} (hn : n ≠ 0)
    {a : (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier}
    (ha : a ∈ (cycleTowerColimit (cycleTowerBase t) x₀ next).grade n) :
    (cycleTowerAugmentation φ t x₀ next).hom a = 0 :=
  eq_zero_of_mem_degreeZeroDPAlgebra_grade R S hn
    ((cycleTowerAugmentation φ t x₀ next).map_grade n a ha)

variable {t} in
/-- If `φ` kills the family `t`, the augmentation kills the boundary of every variable. -/
theorem cycleTowerAugmentation_cycleTowerDifferential_cycleTowerVariable
    (ht : ∀ j : J, resolutionPresentation φ (t j) = 0)
    (j : Σ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).kill) :
    (cycleTowerAugmentation φ t x₀ next).hom (cycleTowerDifferential (cycleTowerBase t) x₀ next
      (cycleTowerVariable (cycleTowerBase t) x₀ next j)) = 0 := by
  rw [cycleTowerDifferential_cycleTowerVariable]
  obtain ⟨n, j⟩ := j
  cases n with
  | zero => exact (cycleTowerAugmentation_cycleTowerInclusion_zero φ t x₀ next _).trans (ht j)
  | succ m =>
    exact cycleTowerAugmentation_eq_zero_of_mem_grade φ t x₀ next m.succ_ne_zero
      ((cycleTowerInclusion (cycleTowerBase t) x₀ next (m + 1)).map_grade (m + 1) _
        ((cycleTowerStageOfState (cycleTowerBase t) x₀ next (m + 1)).value_mem j))

variable {t} in
/-- If `φ` kills the family `t`, the augmentation kills every boundary. -/
theorem cycleTowerAugmentation_cycleTowerDifferential
    (ht : ∀ j : J, resolutionPresentation φ (t j) = 0)
    (x : (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier) :
    (cycleTowerAugmentation φ t x₀ next).hom (cycleTowerDifferential (cycleTowerBase t) x₀ next x) =
      0 := by
  have := isDifferentialGradedAlgebra_cycleTowerDifferential (cycleTowerBase t) x₀ next
  have := isCompatibleWithDifferential_cycleTowerDifferential (cycleTowerBase t) x₀ next
  obtain ⟨T, hT⟩ := exists_mem_finiteVariableStage_cycleTowerCoefficient t x₀ next x
  exact map_differential_eq_zero_of_mem_finiteVariableStage
    (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma (cycleTowerCoefficient t x₀ next)
    (cycleTowerVariable (cycleTowerBase t) x₀ next) (cycleTowerCoefficient_mem_grade_zero t x₀ next)
    (fun j ↦ j.1 + 1) (cycleTowerVariable_mem_grade (cycleTowerBase t) x₀ next)
    (cycleTowerAugmentation_cycleTowerDifferential_cycleTowerVariable φ x₀ next ht) T hT

end Augmentation

/-! ### The resolution -/

section Resolution

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]
  (φ : MvPolynomial σ R →ₐ[R] S) {J : Type (max u v w)} {t : J → resolutionCoefficientRing R S σ}
  {X : ∀ n : ℕ, TateStageData.{u, max v w} R n → Type z} (x₀ : X 0 (cycleTowerBase t))
  (next : ∀ (n : ℕ) (B : TateStageData.{u, max v w} R n), X n B →
    Σ K : (Σ J : Type (max u v w), J → (tateStepDatum B).cycles (n + 1)), X (n + 1) (B.next K))

/-- If the family `t` generates the kernel of `φ`, an element of degree `0` of the colimit
killed by the augmentation is the boundary of an element of degree `1`. -/
theorem exists_cycleTowerDifferential_eq_of_cycleTowerAugmentation_eq_zero
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    {a : (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier}
    (ha : a ∈ (cycleTowerColimit (cycleTowerBase t) x₀ next).grade 0)
    (haug : (cycleTowerAugmentation φ t x₀ next).hom a = 0) :
    ∃ b ∈ (cycleTowerColimit (cycleTowerBase t) x₀ next).grade 1,
      cycleTowerDifferential (cycleTowerBase t) x₀ next b = a := by
  obtain ⟨q, rfl⟩ := exists_cycleTowerInclusion_zero_eq_of_mem_grade_zero t x₀ next ha
  have hq : q ∈ Ideal.span (Set.range t) := by
    rwa [ht, RingHom.mem_ker, ← cycleTowerAugmentation_cycleTowerInclusion_zero φ t x₀ next]
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hq
  exact exists_cycleTowerDifferential_eq_cycleTowerInclusion_sum (cycleTowerBase t) x₀ next 0
    c.support c (fun _ ↦ mem_degreeZeroGrade_zero R (resolutionCoefficientRing R S σ) _)

/-- The resolution of `S` given by a tower killing prescribed cycles: over a surjection `φ`
from a polynomial ring, the colimit of the tower whose variables of degree `1` kill a family
`t` generating the kernel of `φ` and whose variables of degree `n + 2` kill a family of cycles
of degree `n + 1` whose classes generate the homology in that degree. -/
noncomputable def cycleTowerResolution (hφ : Function.Surjective φ)
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    (hnext : ∀ n : ℕ,
      (cycleTowerStageOfState (cycleTowerBase t) x₀ next (n + 1)).IsHomologyGenerated) :
    Resolution R S σ φ where
  A := (cycleTowerColimit (cycleTowerBase t) x₀ next).carrier
  ring := (cycleTowerColimit (cycleTowerBase t) x₀ next).ring
  algebra := (cycleTowerColimit (cycleTowerBase t) x₀ next).algebra
  grade := (cycleTowerColimit (cycleTowerBase t) x₀ next).grade
  graded := (cycleTowerColimit (cycleTowerBase t) x₀ next).graded
  free n := (cycleTowerPolynomial t x₀ next).free_grade n
  strict := (cycleTowerColimit (cycleTowerBase t) x₀ next).strict
  gamma := (cycleTowerColimit (cycleTowerBase t) x₀ next).gamma
  differential := cycleTowerDifferential (cycleTowerBase t) x₀ next
  dga := isDifferentialGradedAlgebra_cycleTowerDifferential (cycleTowerBase t) x₀ next
  compatible := isCompatibleWithDifferential_cycleTowerDifferential (cycleTowerBase t) x₀ next
  coefficient := cycleTowerCoefficient t x₀ next
  augmentation := (cycleTowerAugmentation φ t x₀ next).hom
  polynomial := cycleTowerPolynomial t x₀ next
  augmentation_surjective s := by
    obtain ⟨p, hp⟩ := hφ s
    exact ⟨cycleTowerCoefficient t x₀ next p,
      (cycleTowerAugmentation_cycleTowerCoefficient φ t x₀ next p).trans hp⟩
  degree_zero := mem_cycleTowerColimit_grade_zero_iff t x₀ next
  augmentation_coefficient := AlgHom.ext (cycleTowerAugmentation_cycleTowerCoefficient φ t x₀ next)
  augmentation_positive _ _ hn ha :=
    cycleTowerAugmentation_eq_zero_of_mem_grade φ t x₀ next hn.ne' ha
  augmentation_differential := cycleTowerAugmentation_cycleTowerDifferential φ x₀ next fun j ↦
    RingHom.mem_ker.1 (ht.le (Ideal.subset_span (Set.mem_range_self j)))
  exact_zero _ ha haug :=
    exists_cycleTowerDifferential_eq_of_cycleTowerAugmentation_eq_zero φ x₀ next ht ha haug
  exact_positive n a hn ha hda := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact exists_cycleTowerDifferential_eq_of_isHomologyGenerated (cycleTowerBase t) x₀ next hnext m
      ha hda

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict

/-- **The resolution of a tower killing irredundant families of cycles is an acyclic closure.**
If the family of cycles killed after each stage of the tower is irredundant modulo boundaries,
then, in the resolution given by the tower, the boundary of no variable of degree `n + 1` lies in
the submodule generated by the boundaries of the elements of degree `n + 1` of the subalgebra on
the variables of degree at most `n` and the combinations, with coefficients of degree `0`, of
the boundaries of the other variables of degree `n + 1` ([Avr98, Construction 6.3.1]). -/
theorem isAcyclicClosure_cycleTowerResolution (hφ : Function.Surjective φ)
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    (hnext : ∀ n : ℕ,
      (cycleTowerStageOfState (cycleTowerBase t) x₀ next (n + 1)).IsHomologyGenerated)
    (hirr : ∀ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).IsIrredundant) :
    (cycleTowerResolution φ x₀ next hφ ht hnext).IsAcyclicClosure := by
  intro n i hi
  have hle := Subalgebra.toSubmodule.le_iff_le.2
    ((cycleTowerResolution φ x₀ next hφ ht hnext).degreeStage_le
      (cycleTowerInclusion (cycleTowerBase t) x₀ next n).hom.range
      (cycleTowerCoefficient_mem_range_cycleTowerInclusion t x₀ next n)
      (fun _ j h ↦ cycleTowerVariable_mem_range_cycleTowerInclusion (cycleTowerBase t) x₀ next
        h j)
      fun _ j k h ↦ dpow_mem_range_cycleTowerInclusion (cycleTowerBase t) x₀ next n k
        (cycleTowerVariable_mem_range_cycleTowerInclusion (cycleTowerBase t) x₀ next h j))
  have hmap := Submodule.map_mono (f := cycleTowerDifferential (cycleTowerBase t) x₀ next)
    (inf_le_inf_right ((cycleTowerColimit (cycleTowerBase t) x₀ next).grade (n + 1)) hle)
  exact cycleTowerDifferential_cycleTowerVariable_notMem_of_isIrredundant (cycleTowerBase t) x₀
    next n (hirr n) i (sup_le_sup_right hmap _ hi)

/-- **The resolution of a tower with prescribed killed cycles, with auxiliary data.**  The
statement of `exists_resolution_cycleTower` for a tower `cycleTowerStageOfState` in which the
choice of the cycles killed after a step depends on an auxiliary datum carried by the stage. -/
theorem exists_resolution_cycleTowerStageOfState (hφ : Function.Surjective φ)
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    (hnext : ∀ n : ℕ,
      (cycleTowerStageOfState (cycleTowerBase t) x₀ next (n + 1)).IsHomologyGenerated) :
    ∃ T : Resolution R S σ φ,
      letI : Ring T.A := T.ring
      letI : Algebra R T.A := T.algebra
      letI : GradedAlgebra T.grade := T.graded
      letI : IsStrictlyGradedComm T.grade := T.strict
      ∃ (e : ∀ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).kill ≃
          T.polynomialIndices n)
        (ι : ∀ n : ℕ,
          (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).datum.algebra.carrier →+* T.A),
      (∀ n, Function.Injective (ι n)) ∧
      (∀ n a, ι (n + 1)
        ((tateStepHom (cycleTowerStageOfState (cycleTowerBase t) x₀ next n)).hom a) = ι n a) ∧
      (∀ n a, T.differential (ι n a) =
        ι n ((cycleTowerStageOfState (cycleTowerBase t) x₀ next n).datum.differential a)) ∧
      (∀ n j, T.polynomial.generator ⟨n, e n j⟩ = ι (n + 1)
        (tateStepGenerator (cycleTowerStageOfState (cycleTowerBase t) x₀ next n) j)) ∧
      ∀ n j, T.differential (T.polynomial.generator ⟨n, e n j⟩) =
        ι n ((cycleTowerStageOfState (cycleTowerBase t) x₀ next n).value j) :=
  ⟨cycleTowerResolution φ x₀ next hφ ht hnext, fun _ ↦ Equiv.refl _,
    fun n ↦ (cycleTowerInclusion (cycleTowerBase t) x₀ next n).hom.toRingHom,
    cycleTowerInclusion_injective (cycleTowerBase t) x₀ next,
    chainColimitInclusion_step _ (cycleTowerStep (cycleTowerBase t) x₀ next),
    cycleTowerDifferential_cycleTowerInclusion (cycleTowerBase t) x₀ next,
    fun n j ↦ cycleTowerVariable_mk (cycleTowerBase t) x₀ next n j,
    fun n j ↦ cycleTowerDifferential_cycleTowerVariable (cycleTowerBase t) x₀ next ⟨n, j⟩⟩

/-- **The resolution of a tower killing irredundant families of cycles, with auxiliary data.**
The statement of `exists_resolution_cycleTower_of_isIrredundant` for a tower
`cycleTowerStageOfState` in which the choice of the cycles killed after a step depends on an
auxiliary datum carried by the stage. -/
theorem exists_isAcyclicClosure_cycleTowerStageOfState (hφ : Function.Surjective φ)
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    (hnext : ∀ n : ℕ,
      (cycleTowerStageOfState (cycleTowerBase t) x₀ next (n + 1)).IsHomologyGenerated)
    (hirr : ∀ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).IsIrredundant) :
    ∃ T : Resolution R S σ φ,
      letI : Ring T.A := T.ring
      letI : Algebra R T.A := T.algebra
      letI : GradedAlgebra T.grade := T.graded
      letI : IsStrictlyGradedComm T.grade := T.strict
      T.IsAcyclicClosure ∧
        ∃ e : ∀ n : ℕ, (cycleTowerStageOfState (cycleTowerBase t) x₀ next n).kill ≃
          T.polynomialIndices n,
          ∀ j : J, T.differential (T.polynomial.generator ⟨0, e 0 j⟩) =
            T.coefficient (resolutionCoefficientEquiv R S σ (t j)) :=
  ⟨cycleTowerResolution φ x₀ next hφ ht hnext,
    isAcyclicClosure_cycleTowerResolution φ x₀ next hφ ht hnext hirr, fun _ ↦ Equiv.refl _,
    fun j ↦ (cycleTowerDifferential_cycleTowerVariable (cycleTowerBase t) x₀ next ⟨0, j⟩).trans
      (congrArg _ ((resolutionCoefficientEquiv R S σ).symm_apply_apply (t j)).symm)⟩

end Resolution

/-! ### Existence for towers without auxiliary data -/

section Existence

variable {R : Type u} {S : Type v} {σ : Type w} [CommRing R] [CommRing S] [Algebra R S]

/-- **The resolution of a tower with prescribed killed cycles.**  Let $\varphi : R[x_i] \to S$ be a
surjection from a polynomial ring, `t` a family generating its kernel, and `next` a choice,
after each step of the tower over $R[x_i]$ and `t`, of the cycles to be killed by the following
step, such that at every stage above the base the classes of the chosen family generate the
homology in the degree of the family.  Then there is a resolution `T` of $S$ over $\varphi$ whose
variables of degree `n + 1` are indexed by the family of the stage `n`, together with injective
ring maps `ι n` from the stages of the tower to `T`, compatible with the steps and the
differentials, such that the variable of index `j` is the image of the variable of index `j` of
the stage `n + 1` and its differential is the image of the cycle of index `j` of the stage `n`.

The steps of the tower are AxiomMath's `exists_tateStep` (Stacks, Tag 09PN). -/
theorem exists_resolution_cycleTower (φ : MvPolynomial σ R →ₐ[R] S) (hφ : Function.Surjective φ)
    {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ)
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    (next : ∀ (n : ℕ) (B : TateStageData.{u, max v w} R n),
      Σ J : Type (max u v w), J → (tateStepDatum B).cycles (n + 1))
    (hnext : ∀ n : ℕ, (cycleTowerStage (cycleTowerBase t) next (n + 1)).IsHomologyGenerated) :
    ∃ T : Resolution R S σ φ,
      letI : Ring T.A := T.ring
      letI : Algebra R T.A := T.algebra
      letI : GradedAlgebra T.grade := T.graded
      letI : IsStrictlyGradedComm T.grade := T.strict
      ∃ (e : ∀ n : ℕ, (cycleTowerStage (cycleTowerBase t) next n).kill ≃ T.polynomialIndices n)
        (ι : ∀ n : ℕ, (cycleTowerStage (cycleTowerBase t) next n).datum.algebra.carrier →+* T.A),
      (∀ n, Function.Injective (ι n)) ∧
      (∀ n a, ι (n + 1) ((tateStepHom (cycleTowerStage (cycleTowerBase t) next n)).hom a) =
        ι n a) ∧
      (∀ n a, T.differential (ι n a) =
        ι n ((cycleTowerStage (cycleTowerBase t) next n).datum.differential a)) ∧
      (∀ n j, T.polynomial.generator ⟨n, e n j⟩ =
        ι (n + 1) (tateStepGenerator (cycleTowerStage (cycleTowerBase t) next n) j)) ∧
      ∀ n j, T.differential (T.polynomial.generator ⟨n, e n j⟩) =
        ι n ((cycleTowerStage (cycleTowerBase t) next n).value j) :=
  exists_resolution_cycleTowerStageOfState (X := fun _ _ ↦ PUnit.{1}) φ PUnit.unit
    (fun n B _ ↦ ⟨next n B, PUnit.unit⟩) hφ ht hnext

/-- **The resolution of a tower killing irredundant families of cycles.**  In the situation of
`exists_resolution_cycleTower`, suppose that the family of cycles killed after each stage is
irredundant modulo boundaries.  Then there is an acyclic closure `T` of `S` over `φ` whose
variables of degree `n + 1` are indexed by the family of the stage `n`, such that the
differential of the variable of degree `1` of index `j` is `t j`. -/
theorem exists_resolution_cycleTower_of_isIrredundant (φ : MvPolynomial σ R →ₐ[R] S)
    (hφ : Function.Surjective φ) {J : Type (max u v w)} (t : J → resolutionCoefficientRing R S σ)
    (ht : Ideal.span (Set.range t) = RingHom.ker (resolutionPresentation φ))
    (next : ∀ (n : ℕ) (B : TateStageData.{u, max v w} R n),
      Σ J : Type (max u v w), J → (tateStepDatum B).cycles (n + 1))
    (hnext : ∀ n : ℕ, (cycleTowerStage (cycleTowerBase t) next (n + 1)).IsHomologyGenerated)
    (hirr : ∀ n : ℕ, (cycleTowerStage (cycleTowerBase t) next n).IsIrredundant) :
    ∃ T : Resolution R S σ φ,
      letI : Ring T.A := T.ring
      letI : Algebra R T.A := T.algebra
      letI : GradedAlgebra T.grade := T.graded
      letI : IsStrictlyGradedComm T.grade := T.strict
      T.IsAcyclicClosure ∧
        ∃ e : ∀ n : ℕ, (cycleTowerStage (cycleTowerBase t) next n).kill ≃ T.polynomialIndices n,
          ∀ j : J, T.differential (T.polynomial.generator ⟨0, e 0 j⟩) =
            T.coefficient (resolutionCoefficientEquiv R S σ (t j)) :=
  exists_isAcyclicClosure_cycleTowerStageOfState (X := fun _ _ ↦ PUnit.{1}) φ PUnit.unit
    (fun n B _ ↦ ⟨next n B, PUnit.unit⟩) hφ ht hnext hirr

end Existence

end DividedPowers.TateResolution

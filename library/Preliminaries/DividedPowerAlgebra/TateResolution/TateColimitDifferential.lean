/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TateColimitDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdditiveDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateTower

/-!
# The differential on the colimit

For a sequence of injective homomorphisms of graded algebras with divided powers, compatible
differentials on the algebras define a differential on the colimit. For Tate's sequence the colimit
is acyclic in positive degrees.

## Main definitions

* `DividedPowers.TateResolution.tateColimitDifferential`: the differential on the colimit of Tate's
  sequence.

## Main results

* `DividedPowers.TateResolution.exists_chainColimitDifferential`: the differential on the colimit of
  a sequence.
* `DividedPowers.TateResolution.exists_tateColimitDifferential_boundary_of_cycle`: the colimit of
  Tate's sequence is acyclic in positive degrees.

## References

* [Stacks Project, Tag 09PK](https://stacks.math.columbia.edu/tag/09PK)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

section Chain

variable {R : Type u} [CommRing R] (B : ℕ → GradedDPAlgebra.{u, v} R)
  (step : ∀ n : ℕ, GradedDPHom (B n) (B (n + 1)))

/-- Two homogeneous elements of the colimit come from homogeneous elements of one of the
algebras. -/
theorem chainColimit_exists_stage_pair_mem_grade (i k : ℕ)
    {x y : (chainColimit B step).carrier}
    (hx : x ∈ (chainColimit B step).grade i) (hy : y ∈ (chainColimit B step).grade k) :
    ∃ (N : ℕ) (u v : (B N).carrier), u ∈ (B N).grade i ∧ v ∈ (B N).grade k ∧
      (chainColimitInclusion B step N).hom u = x ∧
        (chainColimitInclusion B step N).hom v = y := by
  obtain ⟨n₁, u, hu, hux⟩ := (chainColimit_mem_grade_iff B step i x).1 hx
  obtain ⟨n₂, v, hv, hvy⟩ := (chainColimit_mem_grade_iff B step k y).1 hy
  refine ⟨max n₁ n₂, (chainMap B step (le_max_left n₁ n₂)).hom u,
    (chainMap B step (le_max_right n₁ n₂)).hom v,
    (chainMap B step (le_max_left n₁ n₂)).map_grade i u hu,
    (chainMap B step (le_max_right n₁ n₂)).map_grade k v hv, ?_, ?_⟩
  · exact (chainColimitInclusion_chainMap B step (le_max_left n₁ n₂) u).trans hux
  · exact (chainColimitInclusion_chainMap B step (le_max_right n₁ n₂) v).trans hvy

variable {B step} {d : ∀ n : ℕ, (B n).carrier →ₗ[R] (B n).carrier}
  (hdga : ∀ n : ℕ, IsDifferentialGradedAlgebra (B n).grade (d n))

include hdga in
/-- An additive map on the colimit that extends the differentials vanishes in degree $0$. -/
private theorem chainColimit_addHom_eq_zero
    (G : (chainColimit B step).carrier →+ (chainColimit B step).carrier)
    (hG : ∀ (n : ℕ) (x : (B n).carrier), G ((chainColimitInclusion B step n).hom x) =
      (chainColimitInclusion B step n).hom (d n x))
    (x : (chainColimit B step).carrier) (hx : x ∈ (chainColimit B step).grade 0) : G x = 0 := by
  obtain ⟨n, u, hu, rfl⟩ := (chainColimit_mem_grade_iff B step 0 x).1 hx
  rw [hG n u, (hdga n).d_grade_zero hu, map_zero]

include hdga in
/-- An additive map on the colimit that extends the differentials satisfies the Leibniz rule. -/
private theorem chainColimit_addHom_leibniz
    (G : (chainColimit B step).carrier →+ (chainColimit B step).carrier)
    (hG : ∀ (n : ℕ) (x : (B n).carrier), G ((chainColimitInclusion B step n).hom x) =
      (chainColimitInclusion B step n).hom (d n x))
    (i k : ℕ) (x y : (chainColimit B step).carrier) (hx : x ∈ (chainColimit B step).grade i)
    (hy : y ∈ (chainColimit B step).grade k) :
    G (x * y) = G x * y + (-1 : R) ^ i • (x * G y) := by
  obtain ⟨N, u, v, hu, hv, rfl, rfl⟩ := chainColimit_exists_stage_pair_mem_grade B step i k hx hy
  rw [← map_mul (chainColimitInclusion B step N).hom u v, hG N (u * v), hG N u, hG N v,
    (hdga N).leibniz hu hv, map_add, map_mul, map_smul, map_mul]

include hdga in
/-- A linear map on the colimit that extends the differentials is a differential. -/
theorem isDifferentialGradedAlgebra_chainColimit
    (D : (chainColimit B step).carrier →ₗ[R] (chainColimit B step).carrier)
    (hD : ∀ (n : ℕ) (x : (B n).carrier), D ((chainColimitInclusion B step n).hom x) =
      (chainColimitInclusion B step n).hom (d n x)) :
    IsDifferentialGradedAlgebra (chainColimit B step).grade D where
  d_grade_zero hx := chainColimit_addHom_eq_zero hdga D.toAddMonoidHom hD _ hx
  d_mem {m x} hx := by
    obtain ⟨n, u, hu, rfl⟩ := (chainColimit_mem_grade_iff B step (m + 1) x).1 hx
    exact hD n u ▸ (chainColimitInclusion B step n).map_grade m _ ((hdga n).d_mem hu)
  d_sq_zero x := by
    obtain ⟨n, u, rfl⟩ := chainColimit_exists_stage B step x
    rw [hD n u, hD n (d n u), (hdga n).d_sq_zero u, map_zero]
  leibniz hx hy := chainColimit_addHom_leibniz hdga D.toAddMonoidHom hD _ _ _ _ hx hy

/-- If the homomorphisms of the sequence are injective and the differentials are compatible with the
divided powers, then so is a linear map on the colimit that extends them. -/
theorem isCompatibleWithDifferential_chainColimit
    (hcompat : ∀ n : ℕ, IsCompatibleWithDifferential (B n).gamma (d n))
    (hinj : ∀ n : ℕ, Function.Injective (step n).hom)
    (D : (chainColimit B step).carrier →ₗ[R] (chainColimit B step).carrier)
    (hD : ∀ (n : ℕ) (x : (B n).carrier), D ((chainColimitInclusion B step n).hom x) =
      (chainColimitInclusion B step n).hom (d n x)) :
    IsCompatibleWithDifferential (chainColimit B step).gamma D where
  d_dpow {m b} hm hb := by
    obtain ⟨n, u, rfl⟩ := chainColimit_exists_stage B step b
    have hu : u ∈ positiveEvenPart (B n).grade :=
      mem_positiveEvenPart_of_map_mem_positiveEvenPart (B n).grade (chainColimit B step).grade
        (chainColimitInclusion B step n).hom (chainColimitInclusion B step n).map_grade
        (chainColimitInclusion_injective B step hinj n) hb
    rw [(chainColimitInclusion B step n).map_dpow m u hu,
      (chainColimitInclusion B step n).map_dpow (m - 1) u hu, hD n _, hD n u,
      (hcompat n).d_dpow hm hu, map_mul]

variable (B step)

/-- Compatible differentials on the algebras of a sequence of injective homomorphisms extend to a
differential on the colimit that is compatible with the divided powers. -/
theorem exists_chainColimitDifferential
    (d : ∀ n : ℕ, (B n).carrier →ₗ[R] (B n).carrier)
    (hdga : ∀ n : ℕ, IsDifferentialGradedAlgebra (B n).grade (d n))
    (hcompat : ∀ n : ℕ, IsCompatibleWithDifferential (B n).gamma (d n))
    (hstep : ∀ (n : ℕ) (x : (B n).carrier),
      d (n + 1) ((step n).hom x) = (step n).hom (d n x))
    (hinj : ∀ n : ℕ, Function.Injective (step n).hom) :
    ∃ D : (chainColimit B step).carrier →ₗ[R] (chainColimit B step).carrier,
      (∀ (n : ℕ) (x : (B n).carrier),
          D ((chainColimitInclusion B step n).hom x) =
            (chainColimitInclusion B step n).hom (d n x)) ∧
        IsDifferentialGradedAlgebra (chainColimit B step).grade D ∧
          IsCompatibleWithDifferential (chainColimit B step).gamma D := by
  obtain ⟨G, hG, -⟩ := chainColimit_existsUnique_addHom B step
    (fun n ↦ (chainColimitInclusion B step n).hom.toAddMonoidHom.comp (d n).toAddMonoidHom)
    fun n x ↦ (congrArg (chainColimitInclusion B step (n + 1)).hom (hstep n x)).trans
      (chainColimitInclusion_step B step n (d n x))
  let D := gradedDerivationToLinearMap (chainColimit B step).grade G
    (chainColimit_addHom_eq_zero hdga G hG) (chainColimit_addHom_leibniz hdga G hG)
  exact ⟨D, hG, isDifferentialGradedAlgebra_chainColimit hdga D hG,
    isCompatibleWithDifferential_chainColimit hcompat hinj D hG⟩

end Chain

variable {R : Type u} [CommRing R] (A₀ : TateStageData.{u, v} R 0)

/-- The differentials of Tate's sequence extend to a differential on the colimit that is compatible
with the divided powers. -/
theorem exists_tateColimitDifferential :
    ∃ D : (tateColimit A₀).carrier →ₗ[R] (tateColimit A₀).carrier,
      (∀ (n : ℕ) (x : (tateAlgebra A₀ n).carrier),
          D ((tateInclusion A₀ n).hom x) =
            (tateInclusion A₀ n).hom (tateDifferential A₀ n x)) ∧
        IsDifferentialGradedAlgebra (tateColimit A₀).grade D ∧
          IsCompatibleWithDifferential (tateColimit A₀).gamma D :=
  exists_chainColimitDifferential (tateAlgebra A₀) (tateStep A₀) (tateDifferential A₀)
    (tateDga A₀) (tateCompatible A₀) (tateStep_differential A₀) (tateStep_injective A₀)

/-- The differential on the colimit of Tate's sequence. -/
noncomputable def tateColimitDifferential :
    (tateColimit A₀).carrier →ₗ[R] (tateColimit A₀).carrier :=
  (exists_tateColimitDifferential A₀).choose

/-- It extends the differentials of the sequence. -/
theorem tateColimitDifferential_inclusion (n : ℕ) (x : (tateAlgebra A₀ n).carrier) :
    tateColimitDifferential A₀ ((tateInclusion A₀ n).hom x) =
      (tateInclusion A₀ n).hom (tateDifferential A₀ n x) :=
  (exists_tateColimitDifferential A₀).choose_spec.1 n x

/-- The colimit is a differential graded algebra. -/
theorem tateColimitDga :
    IsDifferentialGradedAlgebra (tateColimit A₀).grade (tateColimitDifferential A₀) :=
  (exists_tateColimitDifferential A₀).choose_spec.2.1

/-- The divided powers of the colimit are compatible with the differential. -/
theorem tateColimitCompatible :
    IsCompatibleWithDifferential (tateColimit A₀).gamma (tateColimitDifferential A₀) :=
  (exists_tateColimitDifferential A₀).choose_spec.2.2

/-- The boundary of a variable is the cycle that it kills. -/
theorem tateColimitDifferential_variable (n : ℕ) (j : tateIndex A₀ n) :
    tateColimitDifferential A₀ (tateVariable A₀ n j) =
      (tateInclusion A₀ n).hom (tateCycle A₀ n j) := by
  rw [tateVariable, tateColimitDifferential_inclusion A₀ (n + 1) (tateGenerator A₀ n j),
    tateGenerator_differential A₀ n j,
    chainColimitInclusion_step (tateAlgebra A₀) (tateStep A₀) n (tateCycle A₀ n j)]

/-- Every cycle of degree $n + 1$ of the colimit is the boundary of an element of degree $n + 2$. -/
theorem exists_tateColimitDifferential_boundary_of_cycle (n : ℕ)
    {a : (tateColimit A₀).carrier} (ha : a ∈ (tateColimit A₀).grade (n + 1))
    (hda : tateColimitDifferential A₀ a = 0) :
    ∃ b : (tateColimit A₀).carrier, b ∈ (tateColimit A₀).grade (n + 2) ∧
      tateColimitDifferential A₀ b = a :=
  exists_tateColimit_boundary_of_cycle A₀ (tateColimitDifferential A₀)
    (tateColimitDifferential_inclusion A₀) n ha hda

/-- The cycles of the base to be killed are boundaries of elements of degree $1$. -/
theorem exists_tateColimitDifferential_boundary_of_base (j : tateIndex A₀ 0) :
    ∃ b : (tateColimit A₀).carrier, b ∈ (tateColimit A₀).grade 1 ∧
      tateColimitDifferential A₀ b = (tateCoefficient A₀).hom (tateCycle A₀ 0 j) :=
  exists_tateColimit_boundary_of_base A₀ (tateColimitDifferential A₀)
    (tateColimitDifferential_inclusion A₀) j

end DividedPowers.TateResolution

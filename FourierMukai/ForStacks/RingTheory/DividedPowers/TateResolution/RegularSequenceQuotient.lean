/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureExistence
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinEvenVariablesMap
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.BaseChangeResolution
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.EvenVariablesComparison
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.KoszulAlgebra
public import FourierMukai.Tags.Attribute
public import StacksFrontier.RingTheory.Koszul.Regular

/-!
# The Tate resolution of a quotient by a regular sequence over a complete intersection

Let $s_1, \dots, s_e$ and $f_1, \dots, f_r$ be regular sequences of a ring $Q$ with
$f_j = \sum_i a_{ij} s_i$, and let $R = Q/(f)$ and $S = Q/(s)$.  By [Avr98, Corollary 6.1.9], the
algebra $S$ is resolved over $R$ by
$R\langle x_1, \dots, x_{e+r} \mid \partial x_i = \bar s_i,\ \partial x_{e+j} =
\sum_i \bar a_{ij} x_i\rangle$, with $e$ variables of degree $1$ and $r$ variables of degree $2$.

The resolution is the colimit of the tower `cycleTowerStageOfState` over $R$ which kills the
$\bar s_i$ in the first step, the cycles $z_j = \sum_i \bar a_{ij} x_i$ in the second step and
nothing afterwards.  Its stage $1$ is $\bar B = R \otimes_Q B$ for the Koszul algebra $B$ of $s$
over $Q$, which resolves $S$, and its stage $2$ is
$\bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = z_j\rangle$, which resolves $S$ over
$R$ by [Avr98, Theorem 6.1.8].

## Main definitions

* `DividedPowers.TateResolution.koszulRelationBase`: the base of the tower.
* `DividedPowers.TateResolution.koszulRelationNext`: the cycles killed after each step.
* `DividedPowers.TateResolution.KoszulRelationState`: the auxiliary datum of the stages, on
  which the choice of these cycles depends.

## Main results

* `DividedPowers.TateResolution.exists_algHom_exterior_tateStepDatum_koszulRelationBase`: the
  stage $1$ of the tower is the Koszul algebra of $\bar s$ over $R$, as a differential graded
  algebra.
* `DividedPowers.TateResolution.exists_algHom_baseChange_koszulAlgebra_tateStepDatum`: stage $1$
  of the tower is $\bar B$.
* `DividedPowers.TateResolution.cycles_adjoinEvenVariables_koszulRelationBase_le_boundaries`: the
  algebra $\bar B\langle x_{e+1}, \dots, x_{e+r}\rangle$ has no homology in positive degrees.
* `DividedPowers.TateResolution.cycles_cycleTowerStage_koszulRelationNext_add_two_le_boundaries`:
  the stages from
  the second on have no homology in positive degrees.
* `DividedPowers.TateResolution.exists_resolution_of_isRegular`: [Avr98, Corollary 6.1.9].

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 6.1.7, Theorem 6.1.8 and
  Corollary 6.1.9.
* [Stacks] The Stacks Project, Tags 062F, 09PN, 0F4I and 0GZ4.

## Tags

Tate resolution, complete intersection, regular sequence, Koszul complex
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

attribute [local instance] TateDatum.dga TateDatum.compatible

/-! ### Families of cycles generating the homology -/

section General

variable {R : Type u} [CommRing R]

/-- If the classes of finitely many cycles killed after a stage generate the homology in the
degree of the family over the homology in degree `0`, then they generate it in the sense of
`TateStageData.IsHomologyGenerated`: an element of degree `0` commutes with every homogeneous
element. -/
theorem TateStageData.isHomologyGenerated_of_isHomologyGeneratedFrom {n : ℕ}
    (B : TateStageData.{u, v} R n) {r : ℕ} (ε : Fin r ≃ B.kill)
    (h : IsHomologyGeneratedFrom B.datum.algebra.grade B.datum.differential n
      fun i ↦ B.value (ε i)) : B.IsHomologyGenerated := by
  intro x hx
  obtain ⟨a', c', ha', -, hc', rfl⟩ := h 0 x hx.1 hx.2
  refine ⟨Finset.univ.map ε.toEmbedding, fun j ↦ a' (ε.symm j), c', fun j ↦ ha' _, hc', ?_⟩
  rw [Finset.sum_map]
  refine congrArg (· + B.datum.differential c') (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rw [IsStrictlyGradedComm.graded_comm (𝒜 := B.datum.algebra.grade) (B.value_mem (ε i)) (ha' i),
    mul_zero, pow_zero, one_smul]

end General

variable {R S : Type u} [CommRing R] {e r : ℕ} (c : Fin e → R)
  (a : Fin e → Fin r → R)

/-! ### Stage $1$ of the tower -/

section StageOne

variable (S) in
/-- The base of the tower resolving a quotient $S = R/(c_1, \dots, c_e)$ of $R$: the ring $R$, as
the polynomial ring in no variables, with the family $c_1, \dots, c_e$ to be killed by the
variables of degree `1`.  It is an abbreviation so that the statements about `cycleTowerBase`
apply to it as they stand. -/
noncomputable abbrev koszulRelationBase : TateStageData.{u, u} R 0 :=
  cycleTowerBase (S := S) (σ := PEmpty.{u + 1}) fun i : ULift.{u} (Fin e) ↦
    algebraMap R (resolutionCoefficientRing R S PEmpty.{u + 1}) (c i.down)

/-- The mapping property of the first step of the tower gives a map of $R$-algebras from stage
$1$ to the exterior algebra of $R^e$ that sends the variables to the generators and
preserves the degrees and the divided powers (AxiomMath's
`IsSetVariableExtension.existsUnique_ringHom`; Stacks, Tag 0F4I). -/
private theorem exists_algHom_tateStepDatum_koszulRelationBase_exterior :
    ∃ G : (tateStepDatum (koszulRelationBase S c)).algebra.carrier →ₐ[R]
        ExteriorAlgebra R (Fin e → R),
      (∀ i, G (tateStepGenerator (koszulRelationBase S c) ⟨i⟩) = exteriorGen R e i) ∧
      (∀ (m : ℕ), ∀ x ∈ (tateStepDatum (koszulRelationBase S c)).algebra.grade m,
        G x ∈ exteriorGrade R (Fin e → R) m) ∧
      ∀ (n : ℕ), ∀ x ∈ positiveEvenPart (tateStepDatum (koszulRelationBase S c)).algebra.grade,
        (exteriorDividedPowerStructure R e).dpow n (G x) =
          G ((tateStepDatum (koszulRelationBase S c)).algebra.gamma.dpow n x) := by
  let f : resolutionCoefficientRing R S PEmpty.{u + 1} →ₐ[R] ExteriorAlgebra R (Fin e → R) :=
    (Algebra.ofId R _).comp ((MvPolynomial.isEmptyAlgEquiv R PEmpty).toAlgHom.comp
      (resolutionCoefficientEquiv R S PEmpty).toAlgHom)
  let g := degreeZeroDPHom R (resolutionCoefficientRing R S PEmpty.{u + 1})
    (koszulGradedDPAlgebra R e) f fun p ↦ SetLike.algebraMap_mem_graded _ _
  obtain ⟨G, ⟨hG1, hG2, hG3, hG4⟩, -⟩ :=
    (tateStepHom_isSetVariableExtension (koszulRelationBase S c)).existsUnique_ringHom
      (exteriorGrade R (Fin e → R)) (exteriorDividedPowerStructure R e) g.hom.toRingHom
      (fun j ↦ exteriorGen R e j.down) g.map_grade g.map_dpow fun j ↦ exteriorGen_mem R e j.down
  refine ⟨{ G with commutes' := fun x ↦ ?_ }, fun i ↦ hG2 ⟨i⟩, hG3, hG4⟩
  rw [← (tateStepHom (koszulRelationBase S c)).hom.commutes x]
  exact (hG1 _).trans (g.hom.commutes x)

/-- A map of $R$-algebras $G$ from $R\langle x_1, \dots, x_e\rangle$ to the exterior algebra
of $R^e$ and a map of $R$-algebras $F$ back that exchange the variables and the generators, with
$G$ preserving the degrees and both compatible with the divided powers, satisfy
$F \circ G = 1$. -/
private theorem leftInverse_exterior_tateStepDatum_koszulRelationBase
    (G : (tateStepDatum (koszulRelationBase S c)).algebra.carrier →ₐ[R]
      ExteriorAlgebra R (Fin e → R))
    (F : ExteriorAlgebra R (Fin e → R) →ₐ[R]
      (tateStepDatum (koszulRelationBase S c)).algebra.carrier)
    (hG1 : ∀ i, G (tateStepGenerator (koszulRelationBase S c) ⟨i⟩) = exteriorGen R e i)
    (hG2 : ∀ (m : ℕ), ∀ x ∈ (tateStepDatum (koszulRelationBase S c)).algebra.grade m,
      G x ∈ exteriorGrade R (Fin e → R) m)
    (hG3 : ∀ (n : ℕ), ∀ x ∈ positiveEvenPart (tateStepDatum (koszulRelationBase S c)).algebra.grade,
      (exteriorDividedPowerStructure R e).dpow n (G x) =
        G ((tateStepDatum (koszulRelationBase S c)).algebra.gamma.dpow n x))
    (hF1 : ∀ i, F (exteriorGen R e i) = tateStepGenerator (koszulRelationBase S c) ⟨i⟩)
    (hF4 : ∀ (n : ℕ), ∀ x ∈ positiveEvenPart (exteriorGrade R (Fin e → R)),
      F ((exteriorDividedPowerStructure R e).dpow n x) =
        (tateStepDatum (koszulRelationBase S c)).algebra.gamma.dpow n (F x)) :
    Function.LeftInverse F G := by
  intro y
  have hgen (j : ULift.{u} (Fin e)) : F (G (tateStepGenerator (koszulRelationBase S c) j)) =
      tateStepGenerator (koszulRelationBase S c) j :=
    (congrArg F (hG1 j.down)).trans (hF1 j.down)
  refine DFunLike.congr_fun ((tateStepHom_isSetVariableExtension
    (koszulRelationBase S c)).ringHom_ext (φ := F.toRingHom.comp G.toRingHom)
    (ψ := RingHom.id _) (fun x ↦ ?_) hgen fun j n ↦ ?_) y
  · obtain ⟨z, rfl⟩ :=
      (algebraMap_resolutionCoefficientRing_bijective (S := S) (σ := PEmpty.{u + 1})).2 x
    have hz := (tateStepHom (koszulRelationBase S c)).hom.commutes z
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
    exact (congrArg (fun t ↦ F (G t)) hz).trans
      (((congrArg F (G.commutes z)).trans (F.commutes z)).trans hz.symm)
  · by_cases hp : tateStepGenerator (koszulRelationBase S c) j ∈
        positiveEvenPart (tateStepDatum (koszulRelationBase S c)).algebra.grade
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      have hG : G (tateStepGenerator (koszulRelationBase S c) j) ∈
          positiveEvenPart (exteriorGrade R (Fin e → R)) :=
        ringHom_mem_positiveEvenPart _ _ G.toRingHom hG2 hp
      rw [← hG3 n _ hp, hF4 n _ hG]
      exact congrArg _ (hgen j)
    · rw [(tateStepDatum (koszulRelationBase S c)).algebra.gamma.dpow_null hp, map_zero, map_zero]

/-- **Stage $1$ of the tower is the Koszul algebra.**  The algebra
$R\langle x_1, \dots, x_e \mid \partial x_i = c_i\rangle$ obtained from $R$ by adjoining variables
of degree $1$ killing $c_1, \dots, c_e$ is the exterior algebra of $R^e$ with the Koszul
differential of $c$: there is a bijective map of $R$-algebras from the exterior algebra that
preserves and reflects the degrees, commutes with the differentials and sends the generators to
the variables.  Rests on AxiomMath's `exists_algHom_exterior_of_mem_grade_one` (Stacks,
Tag 0GZ4). -/
theorem exists_algHom_exterior_tateStepDatum_koszulRelationBase :
    ∃ F : ExteriorAlgebra R (Fin e → R) →ₐ[R]
        (tateStepDatum (koszulRelationBase S c)).algebra.carrier,
      Function.Bijective F ∧
      (∀ (m : ℕ) (x : ExteriorAlgebra R (Fin e → R)),
        F x ∈ (tateStepDatum (koszulRelationBase S c)).algebra.grade m ↔
          x ∈ exteriorGrade R (Fin e → R) m) ∧
      (∀ x, F (Koszul.contraction (Koszul.seqDual c) x) =
        (tateStepDatum (koszulRelationBase S c)).differential (F x)) ∧
      ∀ i, F (exteriorGen R e i) = tateStepGenerator (koszulRelationBase S c) ⟨i⟩ := by
  have hC := tateStepHom_isSetVariableExtension (koszulRelationBase S c)
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_algHom_tateStepDatum_koszulRelationBase_exterior (S := S) c
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_algHom_exterior_of_mem_grade_one R e
    (tateStepDatum (koszulRelationBase S c)).algebra.grade
    (tateStepDatum (koszulRelationBase S c)).algebra.gamma
    (tateStepDatum (koszulRelationBase S c)).differential
    (tateStepDatum (koszulRelationBase S c)).dga c
    (fun i ↦ tateStepGenerator (koszulRelationBase S c) ⟨i⟩) (fun i ↦ hC.generator_mem ⟨i⟩)
    fun i ↦ (tateStepGenerator_differential (koszulRelationBase S c) ⟨i⟩).trans
      ((tateStepHom (koszulRelationBase S c)).hom.commutes (c i))
  have hGF : G.comp F = AlgHom.id R _ := ExteriorAlgebra.hom_ext <| LinearMap.ext fun p ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      AlgHom.id_apply, ι_eq_sum_exteriorGen, map_sum, map_mul, AlgHom.commutes]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ ((congrArg G (hF1 i)).trans (hG1 i))
  have hGF' (x : ExteriorAlgebra R (Fin e → R)) : G (F x) = x := DFunLike.congr_fun hGF x
  have hFG := leftInverse_exterior_tateStepDatum_koszulRelationBase c G F hG1 hG2 hG3
    (fun i ↦ hF1 i) hF4
  refine ⟨F, ⟨fun x y h ↦ ?_, fun y ↦ ⟨G y, hFG y⟩⟩, fun m x ↦ ⟨fun h ↦ ?_, hF2 m x⟩, hF3, hF1⟩
  · exact ((hGF' x).symm.trans (congrArg G h)).trans (hGF' y)
  · rw [← hGF' x]
    exact hG2 m _ h

/-- If $\sum_i a_{ij} c_i = 0$, then $\sum_i a_{ij} x_i$ is a cycle of degree $1$ of
$R\langle x_1, \dots, x_e \mid \partial x_i = c_i\rangle$. -/
theorem sum_smul_tateStepGenerator_mem_cycles (hca : ∀ j, ∑ i, a i j * c i = 0) (j : Fin r) :
    ∑ i, a i j • tateStepGenerator (koszulRelationBase S c) ⟨i⟩ ∈
      (tateStepDatum (koszulRelationBase S c)).cycles 1 := by
  refine TateDatum.mem_cycles_iff.2 ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    ((tateStepHom_isSetVariableExtension (koszulRelationBase S c)).generator_mem ⟨i⟩), ?_⟩
  have h (i : Fin e) : (tateStepDatum (koszulRelationBase S c)).differential
      (a i j • tateStepGenerator (koszulRelationBase S c) ⟨i⟩) = algebraMap R _ (a i j * c i) := by
    rw [map_smul, map_mul, Algebra.smul_def]
    exact congrArg _ ((tateStepGenerator_differential (koszulRelationBase S c) ⟨i⟩).trans
      ((tateStepHom (koszulRelationBase S c)).hom.commutes (c i)))
  rw [map_sum, Finset.sum_congr rfl fun i _ ↦ h i, ← map_sum, hca, map_zero]

/-- **Stage $1$ of the tower is $\bar B$.**  For $s_1, \dots, s_e$ in a ring $Q$ over which $R$
is an algebra, let $B = Q\langle x_1, \dots, x_e \mid \partial x_i = s_i\rangle$ be the Koszul
algebra.  Then $\bar B = R \otimes_Q B$ is isomorphic, as a differential graded algebra, to
$R\langle x_1, \dots, x_e \mid \partial x_i = \bar s_i\rangle$, with $\bar x_i$ corresponding to
$x_i$. -/
theorem exists_algHom_baseChange_koszulAlgebra_tateStepDatum {Q : Type u} [CommRing Q]
    [Algebra Q R] (s : Fin e → Q) :
    ∃ G : ((StrictCommDGAlgebra.koszulAlgebra s).baseChange R).carrier →ₐ[R]
        (tateStepDatum (koszulRelationBase S fun i ↦ algebraMap Q R (s i))).algebra.carrier,
      Function.Bijective G ∧
      (∀ m y, G y ∈ (tateStepDatum (koszulRelationBase S
          fun i ↦ algebraMap Q R (s i))).algebra.grade m ↔
        y ∈ ((StrictCommDGAlgebra.koszulAlgebra s).baseChange R).grade m) ∧
      (∀ y, G (((StrictCommDGAlgebra.koszulAlgebra s).baseChange R).differential y) =
        (tateStepDatum (koszulRelationBase S
          fun i ↦ algebraMap Q R (s i))).differential (G y)) ∧
      ∀ (a : Fin e → Fin r → Q) (j : Fin r),
        G ((StrictCommDGAlgebra.koszulAlgebra s).baseChangeRelation R a (exteriorGen Q e) j) =
          ∑ i, algebraMap Q R (a i j) •
            tateStepGenerator (koszulRelationBase S fun i ↦ algebraMap Q R (s i)) ⟨i⟩ := by
  obtain ⟨F, hF, hFg, hFd, hFx⟩ := exists_algHom_exterior_tateStepDatum_koszulRelationBase (S := S)
    fun i ↦ algebraMap Q R (s i)
  refine ⟨F.comp (StrictCommDGAlgebra.koszulBaseChange Q e R),
    hF.comp (StrictCommDGAlgebra.koszulBaseChange_bijective R), fun m y ↦ (hFg m _).trans
      (StrictCommDGAlgebra.koszulBaseChange_mem_grade_iff s R m y), fun y ↦ (congrArg F
        (StrictCommDGAlgebra.koszulBaseChange_differential s R y)).trans (hFd _), fun a j ↦ ?_⟩
  refine (congrArg _ (StrictCommDGAlgebra.baseChangeRelation_eq_sum _ j)).trans
    ((map_sum (F.comp (StrictCommDGAlgebra.koszulBaseChange Q e R)) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).trans (congrArg _ ?_)))
  exact (congrArg F (StrictCommDGAlgebra.koszulBaseChange_one_tmul_exteriorGen R i)).trans (hFx i)

section Regular

variable {Q : Type u} [CommRing Q] [Algebra Q R] [CommRing S] [Algebra Q S] [Algebra R S]
  [IsScalarTower Q R S] (s : Fin e → Q) (f : Fin r → Q) (a : Fin e → Fin r → Q)
  (hs : Koszul.IsKoszulRegular s) (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f))
  (hfa : ∀ j, f j = ∑ i, a i j * s i)
  (hR : Function.Surjective (algebraMap Q R))
  (hRker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f))
  (hS : Function.Surjective (algebraMap Q S))
  (hSker : RingHom.ker (algebraMap Q S) = Ideal.span (Set.range s))
include hs hf hfa hR hRker hS hSker

omit [Algebra R S] [IsScalarTower Q R S] in
/-- The classes of the cycles $z_j = \sum_i \bar a_{ij} x_i$ generate the homology of
$R\langle x_1, \dots, x_e \mid \partial x_i = \bar s_i\rangle$ in positive degrees, because its
homology is the exterior algebra on them
(`StrictCommDGAlgebra.isHomologyGeneratedFrom_baseChangeRelation`). -/
theorem isHomologyGeneratedFrom_tateStepDatum_koszulRelationBase :
    IsHomologyGeneratedFrom
      (tateStepDatum (koszulRelationBase S fun i ↦ algebraMap Q R (s i))).algebra.grade
      (tateStepDatum (koszulRelationBase S fun i ↦ algebraMap Q R (s i))).differential 1
      fun j ↦ ∑ i, algebraMap Q R (a i j) •
        tateStepGenerator (koszulRelationBase S fun i ↦ algebraMap Q R (s i)) ⟨i⟩ := by
  obtain ⟨G, hG, hGg, hGd, hGz⟩ :=
    exists_algHom_baseChange_koszulAlgebra_tateStepDatum (R := R) (S := S) (r := r) s
  have hβ := StrictCommDGAlgebra.isQuasiIso_koszulAugmentation s S hs hS hSker
  have hx := fun i ↦ exteriorGen_mem Q e i
  have hdx := StrictCommDGAlgebra.differential_koszulAlgebra_exteriorGen s
  have hB := (StrictCommDGAlgebra.projective_carrier_iff _).1
    (StrictCommDGAlgebra.projective_koszulAlgebra s)
  have hfR (j : Fin r) : algebraMap Q R (f j) = 0 :=
    RingHom.mem_ker.1 (hRker ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hz := fun j ↦ StrictCommDGAlgebra.mem_cycles_iff.1
    (StrictCommDGAlgebra.baseChangeRelation_mem_cycles _ hx hdx hfa hfR j)
  have h := ((IsQuasiIso.of_bijective (θ := G.toRingHom) hG hGg hGd).isHomologyGeneratedFrom_iff _
    (fun j ↦ (hz j).1) fun j ↦ (hz j).2).1
    (StrictCommDGAlgebra.isHomologyGeneratedFrom_baseChangeRelation _ hβ hx hdx hfa hB hf hR
      hRker)
  exact (funext (hGz a)) ▸ h

/-- Let $z_j = \sum_i \bar a_{ij} x_i$ in
$\bar B = R\langle x_1, \dots, x_e \mid \partial x_i = \bar s_i\rangle$.  The algebra
$\bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = z_j\rangle$ has no homology in
positive degrees, because it resolves $S$ by [Avr98, Theorem 6.1.8] for the Koszul algebra $B$ of
$s$ (`StrictCommDGAlgebra.exists_isQuasiIso_adjoinEvenVariables_baseChange`). -/
theorem cycles_adjoinEvenVariables_koszulRelationBase_le_boundaries
    (z : Fin r → (tateStepDatum (koszulRelationBase S fun i ↦ algebraMap Q R (s i))).cycles 1)
    (hz : ∀ j, (z j : (tateStepDatum (koszulRelationBase S
      fun i ↦ algebraMap Q R (s i))).algebra.carrier) = ∑ i, algebraMap Q R (a i j) •
        tateStepGenerator (koszulRelationBase S fun i ↦ algebraMap Q R (s i)) ⟨i⟩)
    (m : ℕ) (hm : 0 < m) :
    (StrictCommDGAlgebra.adjoinEvenVariables 1 odd_one r (tateStepDatum (koszulRelationBase S
        fun i ↦ algebraMap Q R (s i))).toStrictCommDGAlgebra z).cycles m ≤
      (StrictCommDGAlgebra.adjoinEvenVariables 1 odd_one r (tateStepDatum (koszulRelationBase S
        fun i ↦ algebraMap Q R (s i))).toStrictCommDGAlgebra z).boundaries m := by
  obtain ⟨G, hG, hGg, hGd, hGz⟩ :=
    exists_algHom_baseChange_koszulAlgebra_tateStepDatum (R := R) (S := S) (r := r) s
  have hx := fun i ↦ exteriorGen_mem Q e i
  have hdx := StrictCommDGAlgebra.differential_koszulAlgebra_exteriorGen s
  have hfR (j : Fin r) : algebraMap Q R (f j) = 0 :=
    RingHom.mem_ker.1 (hRker ▸ Ideal.subset_span ⟨j, rfl⟩)
  let z₀ : Fin r → ((StrictCommDGAlgebra.koszulAlgebra s).baseChange R).cycles 1 := fun j ↦
    ⟨_, StrictCommDGAlgebra.baseChangeRelation_mem_cycles (a := a) _ hx hdx hfa hfR j⟩
  obtain ⟨-, γ, hγ, -⟩ := StrictCommDGAlgebra.exists_isQuasiIso_adjoinEvenVariables_baseChange
    (S := S) _ (StrictCommDGAlgebra.isQuasiIso_koszulAugmentation s S hs hS hSker) hx hdx hfa
    ((StrictCommDGAlgebra.projective_carrier_iff _).1
      (StrictCommDGAlgebra.projective_koszulAlgebra s)) hf hR hRker z₀
    fun j ↦ StrictCommDGAlgebra.baseChangeRelation_eq_sum _ j
  obtain ⟨H, hH, hHg, hHd, -⟩ := StrictCommDGAlgebra.exists_algHom_adjoinEvenVariables 1 odd_one r
    (B' := (tateStepDatum _).toStrictCommDGAlgebra) hG hGg hGd (z := z₀) (z' := z)
    fun j ↦ (hz j).trans (hGz a j).symm
  have h₀ := (hγ.forall_exists_differential_eq_iff m).2 fun b hb _ ↦
    ⟨0, zero_mem _, (eq_zero_of_mem_degreeZeroGrade S S hm.ne' hb).symm⟩
  intro y hy
  obtain ⟨y, rfl⟩ := hH.2 y
  obtain ⟨w, hw, hdw⟩ := h₀ y ((hHg m y).1 hy.1)
    (hH.1 ((hHd y).trans ((StrictCommDGAlgebra.mem_cycles_iff.1 hy).2.trans (map_zero H).symm)))
  exact StrictCommDGAlgebra.mem_boundaries_iff.2
    ⟨H w, (hHg _ w).2 hw, (hHd w).symm.trans (congrArg H hdw)⟩

end Regular

end StageOne

/-! ### The tower -/

section Tower

/-- The auxiliary datum carried by the stages of the tower of [Avr98, Corollary 6.1.9]: for a
stage of level $0$, an indexing $x_1, \dots, x_e$ of variables of degree $1$ of the next stage
for which the elements $\sum_i a_{ij} x_i$ are cycles; for the other stages, nothing. -/
def KoszulRelationState : (n : ℕ) → TateStageData.{u, u} R n → Type u
  | 0, B => {k : Fin e → B.kill //
      ∀ j : Fin r, ∑ i, a i j • tateStepGenerator B (k i) ∈ (tateStepDatum B).cycles 1}
  | _ + 1, _ => PUnit

/-- The family of cycles killed after each step of the tower of [Avr98, Corollary 6.1.9].  After
the first step, whose variables of degree $1$ are $x_1, \dots, x_e$, it is the family
$\sum_i a_{ij} x_i$ for $j = 1, \dots, r$; after every other step it is empty. -/
noncomputable def koszulRelationNext : (n : ℕ) → (B : TateStageData.{u, u} R n) →
    KoszulRelationState a n B →
      Σ K : (Σ J : Type u, J → (tateStepDatum B).cycles (n + 1)),
        KoszulRelationState a (n + 1) (B.next K)
  | 0, B, k => ⟨⟨ULift.{u} (Fin r), fun j ↦
      ⟨∑ i, a i j.down • tateStepGenerator B (k.1 i), k.2 j.down⟩⟩, PUnit.unit⟩
  | _ + 1, _, _ => ⟨⟨PEmpty, PEmpty.elim⟩, PUnit.unit⟩

variable (hca : ∀ j, ∑ i, a i j * c i = 0)

variable (S) in
/-- The auxiliary datum of the base of the tower of [Avr98, Corollary 6.1.9]: the variables
$x_1, \dots, x_e$ of degree $1$ killing $c_1, \dots, c_e$, for which the elements
$\sum_i a_{ij} x_i$ are cycles since $\sum_i a_{ij} c_i = 0$. -/
def koszulRelationState : KoszulRelationState a 0 (koszulRelationBase S c) :=
  ⟨fun i ↦ ⟨i⟩, sum_smul_tateStepGenerator_mem_cycles c a hca⟩

include hca in
/-- In the tower of [Avr98, Corollary 6.1.9], the cycles killed after stage $1$ are
$z_j = \sum_i a_{ij} x_i$ for $j = 1, \dots, r$. -/
theorem exists_equiv_kill_cycleTowerStage_koszulRelationNext_one :
    ∃ ε : Fin r ≃ (cycleTowerStageOfState (koszulRelationBase S c) (koszulRelationState S c a hca)
      (koszulRelationNext a) 1).kill,
      ∀ j, (cycleTowerStageOfState (koszulRelationBase S c) (koszulRelationState S c a hca)
        (koszulRelationNext a) 1).value (ε j) =
        ∑ i, a i j • tateStepGenerator (koszulRelationBase S c) ⟨i⟩ :=
  ⟨Equiv.ulift.symm, fun _ ↦ rfl⟩

/-- In the tower of [Avr98, Corollary 6.1.9], no cycle is killed after the stages from the
second on. -/
theorem isEmpty_kill_cycleTowerStage_koszulRelationNext_add_two (n : ℕ) :
    IsEmpty (cycleTowerStageOfState (koszulRelationBase S c) (koszulRelationState S c a hca)
      (koszulRelationNext a) (n + 2)).kill :=
  inferInstanceAs (IsEmpty PEmpty)

/-- In the colimit of the tower of [Avr98, Corollary 6.1.9], the differential of the variable
$x_i$ of degree $1$ is $c_i$. -/
theorem cycleTowerDifferential_cycleTowerVariable_koszulRelationNext_zero (i : Fin e) :
    cycleTowerDifferential (koszulRelationBase S c) (koszulRelationState S c a hca)
        (koszulRelationNext a)
        (cycleTowerVariable (koszulRelationBase S c) (koszulRelationState S c a hca)
          (koszulRelationNext a) ⟨0, ⟨i⟩⟩) =
      algebraMap R _ (c i) :=
  (cycleTowerDifferential_cycleTowerVariable (koszulRelationBase S c)
    (koszulRelationState S c a hca) (koszulRelationNext a) ⟨0, ⟨i⟩⟩).trans
    ((cycleTowerInclusion (koszulRelationBase S c) (koszulRelationState S c a hca)
      (koszulRelationNext a) 0).hom.commutes (c i))

/-- In the colimit of the tower of [Avr98, Corollary 6.1.9], the differential of a variable of
degree $2$ killing the cycle $\sum_i a_{ij} x_i$ of stage $1$ is $\sum_i a_{ij} x_i$. -/
theorem cycleTowerDifferential_cycleTowerVariable_koszulRelationNext_one
    (k : (cycleTowerStageOfState (koszulRelationBase S c) (koszulRelationState S c a hca)
      (koszulRelationNext a) 1).kill) (j : Fin r)
    (hk : (cycleTowerStageOfState (koszulRelationBase S c) (koszulRelationState S c a hca)
      (koszulRelationNext a) 1).value k =
      ∑ i, a i j • tateStepGenerator (koszulRelationBase S c) ⟨i⟩) :
    cycleTowerDifferential (koszulRelationBase S c) (koszulRelationState S c a hca)
        (koszulRelationNext a)
        (cycleTowerVariable (koszulRelationBase S c) (koszulRelationState S c a hca)
          (koszulRelationNext a) ⟨1, k⟩) =
      ∑ i, a i j • cycleTowerVariable (koszulRelationBase S c) (koszulRelationState S c a hca)
        (koszulRelationNext a) ⟨0, ⟨i⟩⟩ := by
  refine (cycleTowerDifferential_cycleTowerVariable _ _ _ ⟨1, k⟩).trans ((congrArg _ hk).trans
    ((map_sum (cycleTowerInclusion (koszulRelationBase S c) (koszulRelationState S c a hca)
      (koszulRelationNext a) 1).hom _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)))
  exact map_smul (cycleTowerInclusion (koszulRelationBase S c) (koszulRelationState S c a hca)
    (koszulRelationNext a) 1).hom (a i j) _

end Tower

/-! ### The homology of the stages -/

section RegularTower

variable {Q : Type u} [CommRing Q] [Algebra Q R] [CommRing S] [Algebra Q S] [Algebra R S]
  [IsScalarTower Q R S] (s : Fin e → Q) (f : Fin r → Q) (a : Fin e → Fin r → Q)
  (hs : Koszul.IsKoszulRegular s) (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f))
  (hfa : ∀ j, f j = ∑ i, a i j * s i)
  (hR : Function.Surjective (algebraMap Q R))
  (hRker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f))
  (hS : Function.Surjective (algebraMap Q S))
  (hSker : RingHom.ker (algebraMap Q S) = Ideal.span (Set.range s))
  (hca : ∀ j, ∑ i, algebraMap Q R (a i j) * algebraMap Q R (s i) = 0)
include hs hf hfa hR hRker hS hSker

/-- In the tower of [Avr98, Corollary 6.1.9], the stages from the second on have no homology in
positive degrees: stage $2$ is the algebra
$\bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = z_j\rangle$ of
[Avr98, Theorem 6.1.8] (`cycles_adjoinEvenVariables_koszulRelationBase_le_boundaries`), and the
later stages adjoin no variable. -/
theorem cycles_cycleTowerStage_koszulRelationNext_add_two_le_boundaries (n m : ℕ) (hm : 0 < m) :
    (cycleTowerStageOfState (koszulRelationBase S fun i ↦ algebraMap Q R (s i))
      (koszulRelationState S _ _ hca)
      (koszulRelationNext fun i j ↦ algebraMap Q R (a i j)) (n + 2)).datum.cycles m ≤
      (cycleTowerStageOfState (koszulRelationBase S fun i ↦ algebraMap Q R (s i))
      (koszulRelationState S _ _ hca)
      (koszulRelationNext fun i j ↦ algebraMap Q R (a i j)) (n + 2)).datum.boundaries m := by
  induction n with
  | zero =>
    obtain ⟨ε, hε⟩ := exists_equiv_kill_cycleTowerStage_koszulRelationNext_one (S := S)
      (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca
    exact TateStageData.cycles_tateStepDatum_le_boundaries_of_adjoinEvenVariables
      (cycleTowerStageOfState (koszulRelationBase S fun i ↦ algebraMap Q R (s i))
      (koszulRelationState S _ _ hca) (koszulRelationNext fun i j ↦ algebraMap Q R (a i j)) 1)
      odd_one ε (z := fun j ↦ ⟨_, sum_smul_tateStepGenerator_mem_cycles _ _ hca j⟩)
      (fun j ↦ (hε j).symm) (cycles_adjoinEvenVariables_koszulRelationBase_le_boundaries s f a hs hf
        hfa hR hRker hS hSker _ (fun _ ↦ rfl) m hm)
  | succ n ih =>
    have := isEmpty_kill_cycleTowerStage_koszulRelationNext_add_two (S := S)
      (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca n
    exact TateStageData.cycles_tateStepDatum_le_boundaries_of_isEmpty
      (cycleTowerStageOfState (koszulRelationBase S fun i ↦ algebraMap Q R (s i))
      (koszulRelationState S _ _ hca)
      (koszulRelationNext fun i j ↦ algebraMap Q R (a i j)) (n + 2)) m ih

/-- In the tower of [Avr98, Corollary 6.1.9], the classes of the cycles killed after each stage
above the base generate the homology in the degree of the family: after stage $1$ by
`isHomologyGeneratedFrom_tateStepDatum_koszulRelationBase`, and after the later stages because they
have no homology in positive degrees. -/
theorem isHomologyGenerated_cycleTowerStage_koszulRelationNext_succ (n : ℕ) :
    (cycleTowerStageOfState (koszulRelationBase S fun i ↦ algebraMap Q R (s i))
      (koszulRelationState S _ _ hca)
      (koszulRelationNext fun i j ↦ algebraMap Q R (a i j)) (n + 1)).IsHomologyGenerated := by
  cases n with
  | zero =>
    obtain ⟨ε, hε⟩ := exists_equiv_kill_cycleTowerStage_koszulRelationNext_one (S := S)
      (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca
    refine TateStageData.isHomologyGenerated_of_isHomologyGeneratedFrom _ ε ?_
    rw [funext hε]
    exact isHomologyGeneratedFrom_tateStepDatum_koszulRelationBase s f a hs hf hfa hR hRker hS hSker
  | succ n =>
    exact TateStageData.isHomologyGenerated_of_cycles_le _
      ((cycles_cycleTowerStage_koszulRelationNext_add_two_le_boundaries s f a hs hf hfa hR hRker hS
        hSker hca n (n + 2) (n + 1).succ_pos).trans le_sup_left)

end RegularTower

/-! ### The resolution -/

section Corollary

/-- **Corollary 6.1.9** ([Avr98]): the Tate resolution of a quotient by a regular sequence over
a complete intersection.  Let $s_1, \dots, s_e$ and $f_1, \dots, f_r$ be regular sequences of a
ring $Q$ with $f_j = \sum_i a_{ij} s_i$, and let $R = Q/(f)$ and $S = Q/(s)$.  Then $S$ has a
Tate resolution over $R$ with $e$ variables $x_1, \dots, x_e$ of degree $1$, $r$ variables
$x_{e+1}, \dots, x_{e+r}$ of degree $2$ and no variable of higher degree, in which
$\partial x_i = \bar s_i$ and $\partial x_{e+j} = \sum_i \bar a_{ij} x_i$.

Source statement: "If both $f$ and $s$ are $Q$-regular sequences, then the DG algebra
$$C = R\langle x_1, \dots, x_{e+r} \mid \partial(x_i) = t_i \text{ for } i = 1, \dots, e;\
  \partial(x_{e+j}) = z_j \text{ for } j = 1, \dots, r\rangle$$
resolves $S$ over $R$."

The notation is that of [Avr98, Theorem 6.1.8]: $S = Q/(s)$, $f_j = \sum_i a_{ij} s_i$,
$R = Q/(f)$, and $t_i$ and $z_j = \sum_i \bar a_{ij} x_i$ are the images of $s_i$ and of
$\sum_i a_{ij} x_i$.  The quotients $R$ and $S$ are given as $Q$-algebras with surjective
structure maps whose kernels are $(f)$ and $(s)$, and "$C$ resolves $S$ over $R$" is expressed
by an AxiomMath Tate resolution `T` of $S$ over $R$, as the polynomial ring in no variables,
whose variables of degree $1$ are indexed by $1, \dots, e$, those of degree $2$ by
$1, \dots, r$, with no variable of degree at least $3$, and with the boundaries above.

The resolution is the colimit of the tower adjoining these variables (AxiomMath's
`exists_tateStep`, Stacks, Tag 09PN).  Stage $2$ is the algebra $C$ of
[Avr98, Theorem 6.1.8] (`StrictCommDGAlgebra.exists_isQuasiIso_adjoinEvenVariables_baseChange`) for
the Koszul algebra $B = Q\langle x_1, \dots, x_e \mid \partial x_i = s_i\rangle$, which resolves $S$
over $Q$ (`StrictCommDGAlgebra.isQuasiIso_koszulAugmentation`, which rests on Stacks, Tag 062F). -/
@[paper Avr98 "6.1.9"]
theorem exists_resolution_of_isRegular {Q R S : Type u} [CommRing Q] [CommRing R] [CommRing S]
    [Algebra Q R] [Algebra Q S] [Algebra R S] [IsScalarTower Q R S] {e r : ℕ}
    (s : Fin e → Q) (f : Fin r → Q) (a : Fin e → Fin r → Q)
    (hs : RingTheory.Sequence.IsRegular Q (List.ofFn s))
    (hf : RingTheory.Sequence.IsRegular Q (List.ofFn f))
    (hfa : ∀ j, f j = ∑ i, a i j * s i)
    (hR : Function.Surjective (algebraMap Q R))
    (hRker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f))
    (hS : Function.Surjective (algebraMap Q S))
    (hSker : RingHom.ker (algebraMap Q S) = Ideal.span (Set.range s)) :
    ∃ (φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] S) (T : Resolution R S PEmpty.{u + 1} φ)
      (e₀ : Fin e ≃ T.polynomialIndices 0) (e₁ : Fin r ≃ T.polynomialIndices 1),
      letI : Ring T.A := T.ring
      letI : Algebra R T.A := T.algebra
      (∀ n : ℕ, 2 ≤ n → IsEmpty (T.polynomialIndices n)) ∧
      (∀ i, T.differential (T.generator 0 (e₀ i)) = algebraMap R T.A (algebraMap Q R (s i))) ∧
      ∀ j, T.differential (T.generator 1 (e₁ j)) =
        ∑ i, algebraMap Q R (a i j) • T.generator 0 (e₀ i) := by
  have hca (j : Fin r) : ∑ i, algebraMap Q R (a i j) * algebraMap Q R (s i) = 0 := by
    simp only [← map_mul, ← map_sum, ← hfa]
    exact RingHom.mem_ker.1 (hRker ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hS' : Function.Surjective (algebraMap R S) :=
    Function.Surjective.of_comp (g := algebraMap Q R) (by
      rwa [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq])
  have hker : Ideal.span (Set.range fun i ↦ algebraMap Q R ((s ∘ ULift.down.{u}) i)) =
      RingHom.ker (algebraMap R S) :=
    Ideal.span_range_algebraMap_eq_ker_algebraMap hR (by rwa [ULift.down_surjective.range_comp])
  have hs' := (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular (M := Q)).2.2 hs
  obtain ⟨ε, hε⟩ := exists_equiv_kill_cycleTowerStage_koszulRelationNext_one (S := S)
    (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca
  refine ⟨emptyPresentation R S, cycleTowerResolution (emptyPresentation R S)
    (koszulRelationState S _ _ hca) (koszulRelationNext fun i j ↦ algebraMap Q R (a i j))
    (emptyPresentation_surjective hS')
    (span_range_algebraMap_eq_ker_emptyPresentation hker)
    (isHomologyGenerated_cycleTowerStage_koszulRelationNext_succ s f a hs' hf.1 hfa hR hRker hS
      hSker hca),
    Equiv.ulift.symm, ε, fun n hn ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact isEmpty_kill_cycleTowerStage_koszulRelationNext_add_two (S := S)
      (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca k
  · exact cycleTowerDifferential_cycleTowerVariable_koszulRelationNext_zero (S := S)
      (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca i
  · exact cycleTowerDifferential_cycleTowerVariable_koszulRelationNext_one (S := S)
      (fun i ↦ algebraMap Q R (s i)) (fun i j ↦ algebraMap Q R (a i j)) hca (ε j) j (hε j)

end Corollary

end DividedPowers.TateResolution

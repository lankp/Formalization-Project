/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/StagePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainPresentation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation

/-!
# The stages of a sequence of set-variable extensions

Let $B_0$ be concentrated in degree $0$ and let the step $B_n \to B_{n + 1}$ of a sequence adjoin
variables of degree $n + 1$. Then $B_N$ is the graded divided power polynomial algebra over $B_0$ on
the variables of degrees $1, \dots, N$.

## Main definitions

* `DividedPowers.TateResolution.chainStagePresentation`: this presentation.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

variable {R : Type u} [CommRing R] (B : ℕ → GradedDPAlgebra.{u, v} R)
  (step : ∀ n : ℕ, GradedDPHom (B n) (B (n + 1))) (Jdx : ℕ → Type v)
  (gen : (n : ℕ) → Jdx n → (B (n + 1)).carrier)
  (hext : ∀ n : ℕ, IsSetVariableExtension (B n).grade (B n).gamma (B (n + 1)).grade
    (B (n + 1)).gamma (step n).hom (gen n) (n + 1) n.succ_pos)

/-- The variables of degree $i + 1$ of $B_N$: those of the sequence if $i < N$, and none otherwise.
It is an abbreviation so that finiteness of the variables is inherited. -/
abbrev chainStageIndices (N i : ℕ) : Type v := {_j : Jdx i // i < N}

/-- The variables as elements of $B_N$. -/
noncomputable def chainStageGenerator (N : ℕ) (j : Σ i : ℕ, chainStageIndices Jdx N i) :
    (B N).carrier :=
  (chainMap B step j.2.2).hom (gen j.1 j.2.1)

/-- The homomorphism $B_0 \to B_N$, an abbreviation for the homomorphism of the sequence. -/
noncomputable abbrev chainStageCoefficient (N : ℕ) :
    (B 0).carrier →ₐ[R] (B N).carrier :=
  (chainMap B step (Nat.zero_le N)).hom

include hext in
/-- The variables have their degrees. -/
theorem chainStageGenerator_mem (N : ℕ) (j : Σ i : ℕ, chainStageIndices Jdx N i) :
    chainStageGenerator B step Jdx gen N j ∈ (B N).grade (j.1 + 1) :=
  (chainMap B step j.2.2).map_grade (j.1 + 1) _ ((hext j.1).generator_mem j.2.1)

include hext in
/-- For $n \le N$ the image of $B_n$ in $B_N$ lies in the union of the finite stages of the
variables. -/
theorem chainStage_mem_variableStageUnion (N : ℕ) :
    ∀ (n : ℕ) (h : n ≤ N) (b : (B n).carrier),
      (chainMap B step h).hom b ∈
        variableStageUnion (B N).gamma (chainStageCoefficient B step N)
          (chainStageGenerator B step Jdx gen N) := by
  intro n
  induction n with
  | zero =>
      intro h b
      exact coefficient_mem_variableStageUnion (B N).gamma (chainStageCoefficient B step N)
        (chainStageGenerator B step Jdx gen N) b
  | succ n ih =>
      intro h b
      refine setVariableExtension_map_mem_subring (B (n + 1)).gamma (gen n) (hext n)
        (B N).grade (B N).gamma
        (variableStageUnion (B N).gamma (chainStageCoefficient B step N)
          (chainStageGenerator B step Jdx gen N)) (chainMap B step h).hom
        (chainMap B step h).map_dpow (fun a ↦ ?_) (fun j ↦ ?_) (fun j m ↦ ?_) b
      · rw [← chainMap_hom_le_succ B step n a, chainMap_hom_trans]
        exact ih _ a
      · exact generator_mem_variableStageUnion (B N).gamma (chainStageCoefficient B step N)
          (chainStageGenerator B step Jdx gen N) ⟨n, ⟨j, h⟩⟩
      · exact dpow_generator_mem_variableStageUnion (B N).gamma (chainStageCoefficient B step N)
          (chainStageGenerator B step Jdx gen N) ⟨n, ⟨j, h⟩⟩ m

include hext in
/-- Every element of $B_N$ lies in a finite stage of the variables. -/
theorem chainStage_finite_support (N : ℕ) (x : (B N).carrier) :
    ∃ S : Finset (Σ i : ℕ, chainStageIndices Jdx N i),
      x ∈ finiteVariableStage (B N).gamma (chainStageCoefficient B step N)
        (chainStageGenerator B step Jdx gen N) S := by
  have h := chainStage_mem_variableStageUnion B step Jdx gen hext N N (Nat.le_refl N) x
  rwa [chainMap_hom_self] at h

include hext in
/-- If homomorphisms out of $B_0$ exist for every homomorphism of algebras to a part of degree $0$,
then $B_N$ has the mapping property for $B_0$ and the variables. -/
theorem chainStage_hasVariableMappingProperty
    (hbase : ∀ (E : GradedDPAlgebra.{u, v} R) (f : (B 0).carrier →ₐ[R] E.carrier),
      (∀ p : (B 0).carrier, f p ∈ E.grade 0) →
        ∃ F : GradedDPHom (B 0) E, ∀ p : (B 0).carrier, F.hom p = f p)
    (N : ℕ) :
    HasVariableMappingProperty (B N).gamma (chainStageCoefficient B step N)
      (chainStageGenerator B step Jdx gen N) := by
  intro E f hf t ht
  obtain ⟨g, hg⟩ := hbase E f hf
  let s (k : ℕ) (j : Jdx k) : E.carrier := if h : k < N then t ⟨k, ⟨j, h⟩⟩ else 0
  have hs (k : ℕ) (j : Jdx k) : s k j ∈ E.grade (k + 1) := by
    unfold s
    split_ifs with h
    exacts [ht ⟨k, ⟨j, h⟩⟩, Submodule.zero_mem _]
  obtain ⟨G, rfl, hG, hgen⟩ := exists_gradedDPHom_family B step Jdx gen (· + 1) Nat.succ_pos hext
    E g s hs
  have h {m : ℕ} (hm : m ≤ N) (x : (B m).carrier) :=
    comp_chainMap_eq B step (fun n ↦ (G n).hom) hG hm x
  refine ⟨(G N).hom.toRingHom, fun p ↦ (h _ p).trans (hg p), fun j ↦ ?_, (G N).map_grade,
    (G N).map_dpow⟩
  exact (h j.2.2 _).trans ((hgen j.1 j.2.1).trans (dite_eq_left j.2.2))

include hext in
/-- $B_N$ is the graded divided power polynomial algebra over $B_0$ on the variables of degrees
$1, \dots, N$. -/
@[stacks 09PN "each finite stage is a graded divided power polynomial algebra"]
noncomputable def chainStagePresentation
    (hbase0 : ∀ p : (B 0).carrier, p ∈ (B 0).grade 0)
    (hbase : ∀ (E : GradedDPAlgebra.{u, v} R) (f : (B 0).carrier →ₐ[R] E.carrier),
      (∀ p : (B 0).carrier, f p ∈ E.grade 0) →
        ∃ F : GradedDPHom (B 0) E, ∀ p : (B 0).carrier, F.hom p = f p)
    (N : ℕ) :
    GradedDividedPowerPolynomial (B N).grade (B N).gamma (chainStageCoefficient B step N) :=
  letI : IsHomogeneousVariableFamily (B N).grade (chainStageCoefficient B step N)
      (chainStageGenerator B step Jdx gen N) :=
    { coefficient_mem := fun p ↦
        (chainMap B step (Nat.zero_le N)).map_grade 0 p (hbase0 p)
      variable_homogeneous := fun j ↦ ⟨j.1 + 1, chainStageGenerator_mem B step Jdx gen hext N j⟩ }
  gradedDividedPowerPolynomialOfMappingProperty (B N).gamma (chainStageCoefficient B step N)
    (chainStageGenerator B step Jdx gen N) (chainStageGenerator_mem B step Jdx gen hext N)
    (chainMap_injective B step (fun n ↦ (hext n).coefficient_injective) (Nat.zero_le N))
    (chainStage_finite_support B step Jdx gen hext N)
    (chainStage_hasVariableMappingProperty B step Jdx gen hext hbase N)

/-- If the sequence adjoins finitely many variables in each step, then the presentation of $B_N$ has
finitely many variables in each degree. -/
theorem finite_chainStagePresentation_indices [∀ i : ℕ, Finite (Jdx i)]
    (hbase0 : ∀ p : (B 0).carrier, p ∈ (B 0).grade 0)
    (hbase : ∀ (E : GradedDPAlgebra.{u, v} R) (f : (B 0).carrier →ₐ[R] E.carrier),
      (∀ p : (B 0).carrier, f p ∈ E.grade 0) →
        ∃ F : GradedDPHom (B 0) E, ∀ p : (B 0).carrier, F.hom p = f p)
    (N i : ℕ) :
    Finite ((chainStagePresentation B step Jdx gen hext hbase0 hbase N).indices i) :=
  inferInstanceAs (Finite (chainStageIndices Jdx N i))

end DividedPowers.TateResolution

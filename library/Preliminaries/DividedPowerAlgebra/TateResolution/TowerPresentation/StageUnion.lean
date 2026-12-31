/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TowerPresentation/MappingProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the union of the stages;
new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Basic

/-!
# The union of the finite stages

The union of the stages of the finite sets of variables, and criteria for the image of a stage to
lie in a subring.

## Main definitions

* `DividedPowers.TateResolution.variableStageUnion`: the union of the finite stages.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w y z

variable {R : Type u} {P : Type v} {C : Type z} {J : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring C] [Algebra R C]
  {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ) (ι : P →ₐ[R] C) (T : J → C)

/-- The union of the finite stages. -/
def variableStageUnion : Subring C where
  carrier := {y | ∃ S : Finset J, y ∈ finiteVariableStage δ ι T S}
  zero_mem' := ⟨∅, Subring.zero_mem _⟩
  one_mem' := ⟨∅, Subring.one_mem _⟩
  add_mem' := by
    classical
    rintro a b ⟨S, hS⟩ ⟨U, hU⟩
    exact ⟨S ∪ U, Subring.add_mem _
      (finiteVariableStage_le_of_subset δ ι T Finset.subset_union_left hS)
      (finiteVariableStage_le_of_subset δ ι T Finset.subset_union_right hU)⟩
  neg_mem' := by
    rintro a ⟨S, hS⟩
    exact ⟨S, Subring.neg_mem _ hS⟩
  mul_mem' := by
    classical
    rintro a b ⟨S, hS⟩ ⟨U, hU⟩
    exact ⟨S ∪ U, Subring.mul_mem _
      (finiteVariableStage_le_of_subset δ ι T Finset.subset_union_left hS)
      (finiteVariableStage_le_of_subset δ ι T Finset.subset_union_right hU)⟩

/-- A finite stage depends only on the image of the coefficients. -/
theorem finiteVariableStage_congr_coefficient {P' : Type*} [Ring P'] [Algebra R P']
    (ι' : P' →ₐ[R] C) (hrange : Set.range ι' = Set.range ι) (S : Finset J) :
    finiteVariableStage δ ι' T S = finiteVariableStage δ ι T S := by
  unfold finiteVariableStage
  rw [hrange]

/-- The coefficients lie in the union of the stages. -/
theorem coefficient_mem_variableStageUnion (p : P) :
    ι p ∈ variableStageUnion δ ι T :=
  ⟨∅, mem_finiteVariableStage_coefficient δ ι T ∅ p⟩

/-- The variables lie in the union of the stages. -/
theorem generator_mem_variableStageUnion (j : J) :
    T j ∈ variableStageUnion δ ι T :=
  ⟨{j}, mem_finiteVariableStage_generator δ ι T (Finset.mem_singleton_self j)⟩

/-- The divided powers of the variables lie in the union of the stages. -/
theorem dpow_generator_mem_variableStageUnion (j : J) (n : ℕ) :
    δ.dpow n (T j) ∈ variableStageUnion δ ι T :=
  ⟨{j}, mem_finiteVariableStage_dpow_generator δ ι T (Finset.mem_singleton_self j) n⟩

/-- A homomorphism maps a finite stage into a subring $W$ if it maps the coefficients, the variables
of the stage and their divided powers into $W$. -/
theorem finiteVariableStage_map_mem_subring {D : Type y} [Ring D] [Algebra R D]
    (S : Finset J) (f : C →ₐ[R] D) (W : Subring D) (hcoeff : ∀ p : P, f (ι p) ∈ W)
    (hgen : ∀ j ∈ S, f (T j) ∈ W) (hdpow : ∀ j ∈ S, ∀ n : ℕ, f (δ.dpow n (T j)) ∈ W)
    {x : C} (hx : x ∈ finiteVariableStage δ ι T S) : f x ∈ W := by
  refine (Subring.closure_le.2 ?_ : finiteVariableStage δ ι T S ≤ W.comap f.toRingHom) hx
  rintro z (⟨p, rfl⟩ | ⟨j, hj, rfl | ⟨n, rfl⟩⟩)
  · exact hcoeff p
  · exact hgen j hj
  · exact hdpow j hj n

/-- A homomorphism of graded algebras with divided powers maps the extension of $A$ by the variables
$T_j$ into a subring $W$ if it maps the coefficients, the variables and their divided powers into
$W$. -/
theorem setVariableExtension_map_mem_subring {A : Type v} {D : Type y}
    [Ring A] [Algebra R A] [Ring D] [Algebra R D]
    {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    {γ : DividedPowerStructure Aᵢ} {ι' : A →ₐ[R] C} {d : ℕ} {hd : 0 < d}
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι' T d hd)
    (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
    (ε : DividedPowerStructure Dᵢ) (W : Subring D) (g : C →ₐ[R] D)
    (hgdpow : ∀ (n : ℕ) (a : C), a ∈ positiveEvenPart Cᵢ → ε.dpow n (g a) = g (δ.dpow n a))
    (hcoeff : ∀ a : A, g (ι' a) ∈ W) (hgen : ∀ j : J, g (T j) ∈ W)
    (hdpowgen : ∀ (j : J) (n : ℕ), ε.dpow n (g (T j)) ∈ W) (y : C) : g y ∈ W := by
  refine hC.mem_of_generators_mem (W.comap g.toRingHom) hcoeff hgen (fun j n ↦ ?_) y
  change g (δ.dpow n (T j)) ∈ W
  by_cases hp : T j ∈ positiveEvenPart Cᵢ
  · exact hgdpow n _ hp ▸ hdpowgen j n
  · rw [δ.dpow_null hp, map_zero]
    exact W.zero_mem

end DividedPowers.TateResolution

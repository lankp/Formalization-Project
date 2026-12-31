/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TowerPresentation/MixedStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ComponentSubring
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroCore
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.MappingProperty

/-!
# The finite stages as graded algebras with divided powers

Let $C$ be a graded algebra with divided powers, $P \to C_0$ a homomorphism and $T_j$ homogeneous
elements of $C$. The stage of a finite set of the $T_j$ is a graded subalgebra that is stable under
divided powers.

## Main definitions

* `DividedPowers.TateResolution.IsHomogeneousVariableFamily`: the condition on $P$ and the $T_j$.
* `DividedPowers.TateResolution.stageGrade`, `DividedPowers.TateResolution.stageDividedPowers`: the
  grading and the divided powers of a stage.
* `DividedPowers.TateResolution.stageDPAlgebra`, `oddVariableDPAlgebra`,
  `DividedPowers.TateResolution.evenVariableDPAlgebra`: a stage and the extensions by one variable
  as graded algebras with divided powers.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

section OneVariableBundles

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (γ : DividedPowerStructure Aᵢ)

/-- The extension by one odd variable as a graded algebra with divided powers. -/
noncomputable def oddVariableDPAlgebra (d : ℕ) (hd : 0 < d) (hodd : Odd d) :
    GradedDPAlgebra.{u, v} R where
  carrier := OddVariableExtension Aᵢ d
  ring := inferInstance
  algebra := inferInstance
  grade := OddVariableExtension.grade Aᵢ d
  graded := inferInstance
  strict := inferInstance
  gamma := oddVariableDividedPowerStructure Aᵢ γ d hd hodd

/-- The extension by one even variable as a graded algebra with divided powers. -/
noncomputable def evenVariableDPAlgebra (d : ℕ) (hd : 0 < d) [Fact (Even d)] :
    GradedDPAlgebra.{u, v} R where
  carrier := EvenVariableAlgebra A
  ring := inferInstance
  algebra := inferInstance
  grade := EvenVariableAlgebra.grade Aᵢ d
  graded := inferInstance
  strict := inferInstance
  gamma := evenVariableDividedPowerStructure d hd γ

end OneVariableBundles

/-- The coefficients have degree $0$ and the elements $T_j$ are homogeneous. -/
class IsHomogeneousVariableFamily {R : Type u} {P : Type v} {C : Type z} {J : Type w}
    [CommRing R] [Ring P] [Algebra R P] [Ring C] [Algebra R C]
    (Cᵢ : ℕ → Submodule R C) (ι : P →ₐ[R] C) (T : J → C) : Prop where
  /-- The coefficients have degree $0$. -/
  coefficient_mem : ∀ p : P, ι p ∈ Cᵢ 0
  /-- The elements $T_j$ are homogeneous. -/
  variable_homogeneous : ∀ j : J, ∃ m : ℕ, T j ∈ Cᵢ m

variable {R : Type u} {P : Type v} {C : Type z} {J : Type w}
  [CommRing R] [Ring P] [Algebra R P] [Ring C] [Algebra R C]
  {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ) (ι : P →ₐ[R] C) (T : J → C)

/-- The divided powers of a homogeneous element are homogeneous. -/
theorem exists_mem_grade_dpow_of_mem_grade {e : ℕ} {x : C} (hx : x ∈ Cᵢ e) (n : ℕ) :
    ∃ m : ℕ, δ.dpow n x ∈ Cᵢ m := by
  by_cases hpos : x ∈ positiveEvenPart Cᵢ
  · rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨0, δ.dpow_zero hpos ▸ SetLike.one_mem_graded Cᵢ⟩
    · rcases positiveEven_homogeneous_eq_zero_or_grade Cᵢ hx hpos with rfl | ⟨k, rfl⟩
      · exact ⟨0, by simp [dpow_zero_eq_zero δ hn]⟩
      · exact ⟨2 * n * (k + 1), δ.dpow_mem_grade hn hpos hx⟩
  · exact ⟨0, δ.dpow_null hpos ▸ Submodule.zero_mem _⟩

attribute [instance] stageAlgebra

/-- The inclusion of a stage. -/
def stageInclusion (S : Finset J) : finiteVariableStage δ ι T S →ₐ[R] C :=
  { (finiteVariableStage δ ι T S).subtype with commutes' := fun _ ↦ rfl }

/-- The part of degree $m$ of a stage. -/
def stageGrade (S : Finset J) (m : ℕ) : Submodule R (finiteVariableStage δ ι T S) :=
  (Cᵢ m).comap (stageInclusion δ ι T S).toLinearMap

/-- An element of a stage has degree $m$ if and only if it has degree $m$ in $C$. -/
@[simp]
theorem mem_stageGrade (S : Finset J) (m : ℕ) (x : finiteVariableStage δ ι T S) :
    x ∈ stageGrade δ ι T S m ↔ (x : C) ∈ Cᵢ m := Iff.rfl

/-- The grading of a stage is compatible with the multiplication. -/
instance stageGradedMonoid (S : Finset J) : SetLike.GradedMonoid (stageGrade δ ι T S) where
  one_mem := SetLike.one_mem_graded Cᵢ
  mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := Cᵢ) hx hy

/-- The homogeneous components of an element of a stage lie in the stage. -/
theorem gradedPart_mem_finiteVariableStage_of_homogeneous [h : IsHomogeneousVariableFamily Cᵢ ι T]
    (S : Finset J) {x : C} (hx : x ∈ finiteVariableStage δ ι T S) (m : ℕ) :
    gradedPart Cᵢ x m ∈ finiteVariableStage δ ι T S := by
  let W := componentSubring Cᵢ (fun _ ↦ LinearMap.range (stageInclusion δ ι T S).toLinearMap)
    ⟨1, rfl⟩ fun i j x _ y _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, ha ▸ hb ▸ rfl⟩
  have hW {y : C} {k : ℕ} (hk : y ∈ Cᵢ k) (hy : y ∈ finiteVariableStage δ ι T S) : y ∈ W :=
    mem_componentSubring_of_mem_grade hk ⟨⟨y, hy⟩, rfl⟩
  have hle : finiteVariableStage δ ι T S ≤ W := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨p, rfl⟩ | ⟨j, hj, rfl | ⟨n, rfl⟩⟩)
    · exact hW (h.coefficient_mem p) (mem_finiteVariableStage_coefficient δ ι T S p)
    · obtain ⟨k, hk⟩ := h.variable_homogeneous j
      exact hW hk (mem_finiteVariableStage_generator δ ι T hj)
    · obtain ⟨k, hk⟩ := h.variable_homogeneous j
      obtain ⟨l, hl⟩ := exists_mem_grade_dpow_of_mem_grade δ hk n
      exact hW hl (mem_finiteVariableStage_dpow_generator δ ι T hj n)
  obtain ⟨a, ha⟩ := mem_componentSubring_iff.1 (hle hx) m
  exact ha ▸ a.2

private theorem gradedPart_coeAddMonoidHom_stageGrade (S : Finset J)
    (v : DirectSum ℕ fun m ↦ stageGrade δ ι T S m) (m : ℕ) :
    gradedPart Cᵢ (DirectSum.coeAddMonoidHom (stageGrade δ ι T S) v : C) m = (v m : C) := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of i y =>
    rw [DirectSum.coeAddMonoidHom_of]
    rcases eq_or_ne i m with rfl | h
    · rw [gradedPart_of_mem_same Cᵢ ((mem_stageGrade δ ι T S i _).1 y.2), DirectSum.of_eq_same]
    · rw [gradedPart_of_mem_ne Cᵢ ((mem_stageGrade δ ι T S i _).1 y.2) h,
        DirectSum.of_eq_of_ne _ _ _ h.symm, Submodule.coe_zero, Subring.coe_zero]
  | add v w hv hw =>
    rw [map_add, Subring.coe_add, gradedPart_add, hv, hw, DirectSum.add_apply, Submodule.coe_add,
      Subring.coe_add]

/-- A stage is the direct sum of its homogeneous parts. -/
theorem stageGrade_isInternal [IsHomogeneousVariableFamily Cᵢ ι T] (S : Finset J) :
    DirectSum.IsInternal (stageGrade δ ι T S) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦
    DFinsupp.ext fun m ↦ Subtype.ext (Subtype.ext ?_), fun y ↦ ?_⟩
  · refine (gradedPart_coeAddMonoidHom_stageGrade δ ι T S v m).symm.trans ?_
    rw [hv]
    exact gradedPart_zero Cᵢ m
  · obtain ⟨s, hs⟩ := exists_gradedPart_decomposition Cᵢ (y : C)
    refine ⟨∑ m ∈ s, DirectSum.of (fun m ↦ stageGrade δ ι T S m) m
      ⟨⟨gradedPart Cᵢ y m, gradedPart_mem_finiteVariableStage_of_homogeneous δ ι T S y.2 m⟩,
        gradedPart_mem Cᵢ (y : C) m⟩, Subtype.ext ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum]
    exact hs.symm

/-- The decomposition of a stage into its homogeneous parts. -/
@[instance_reducible]
noncomputable instance stageDecomposition [IsHomogeneousVariableFamily Cᵢ ι T]
    (S : Finset J) : DirectSum.Decomposition (stageGrade δ ι T S) :=
  (stageGrade_isInternal δ ι T S).chooseDecomposition

/-- A stage is a graded algebra. -/
@[instance_reducible]
noncomputable instance stageGradedAlgebra [IsHomogeneousVariableFamily Cᵢ ι T]
    (S : Finset J) : GradedAlgebra (stageGrade δ ι T S) :=
  { stageDecomposition δ ι T S, stageGradedMonoid δ ι T S with }

/-- A stage is strictly graded-commutative. -/
instance stageStrictlyGradedComm (S : Finset J) : IsStrictlyGradedComm (stageGrade δ ι T S) where
  graded_comm {i j x y} hx hy :=
    Subtype.ext ((IsStrictlyGradedComm.graded_comm (𝒜 := Cᵢ) hx hy).trans
      (map_smul (stageInclusion δ ι T S) ((-1 : R) ^ (i * j)) (y * x)).symm)
  odd_sq_zero hx := Subtype.ext (IsStrictlyGradedComm.odd_sq_zero (𝒜 := Cᵢ) hx)

/-- An element of a stage lies in the positive even part if and only if it does so in $C$. -/
theorem mem_positiveEvenPart_stageGrade_iff [IsHomogeneousVariableFamily Cᵢ ι T]
    (S : Finset J) (x : finiteVariableStage δ ι T S) :
    x ∈ positiveEvenPart (stageGrade δ ι T S) ↔ (x : C) ∈ positiveEvenPart Cᵢ :=
  ⟨ringHom_mem_positiveEvenPart (stageGrade δ ι T S) Cᵢ (stageInclusion δ ι T S) fun _ _ h ↦ h,
    mem_positiveEvenPart_of_map_mem_positiveEvenPart (stageGrade δ ι T S) Cᵢ
      (stageInclusion δ ι T S) (fun _ _ h ↦ h) Subtype.val_injective⟩

/-- An element of the even part of a stage lies in the even part of $C$. -/
theorem mem_evenPart_of_mem_evenPart_stageGrade (S : Finset J)
    {x : finiteVariableStage δ ι T S} (hx : x ∈ evenPart (stageGrade δ ι T S)) :
    (x : C) ∈ evenPart Cᵢ :=
  map_mem_iSup_grade (stageGrade δ ι T S) Cᵢ (fun d ↦ 2 * d) (stageInclusion δ ι T S)
    (fun _ _ h ↦ h) hx

/-- A stage is stable under divided powers. -/
theorem finiteVariableStage_dpow_mem_of_homogeneous
    [IsHomogeneousVariableFamily Cᵢ ι T] (deg : J → ℕ) (hdeg : ∀ j : J, T j ∈ Cᵢ (deg j))
    (S : Finset J) (n : ℕ) {x : C} (hx : x ∈ finiteVariableStage δ ι T S)
    (hpos : x ∈ positiveEvenPart Cᵢ) :
    δ.dpow n x ∈ finiteVariableStage δ ι T S := by
  refine finiteVariableStage_dpow_mem (degreeZeroGrade R P) Cᵢ δ ι T S deg
    (map_mem_of_mem_degreeZeroGrade R P ι
      (IsHomogeneousVariableFamily.coefficient_mem (T := T))) hdeg (fun n p hp ↦ ?_) n x hx hpos
  rw [positiveEvenPart_inter_grade_zero_eq_zero Cᵢ _ hp
    (IsHomogeneousVariableFamily.coefficient_mem (T := T) p)]
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, (map_one ι).trans (δ.dpow_zero (Submodule.zero_mem _)).symm⟩
  · exact ⟨0, (map_zero ι).trans (dpow_zero_eq_zero δ hn).symm⟩

private theorem stage_dpow_mem [IsHomogeneousVariableFamily Cᵢ ι T] (deg : J → ℕ)
    (hdeg : ∀ j : J, T j ∈ Cᵢ (deg j)) (S : Finset J) (n : ℕ)
    (x : finiteVariableStage δ ι T S) : δ.dpow n (x : C) ∈ finiteVariableStage δ ι T S := by
  by_cases hx : (x : C) ∈ positiveEvenPart Cᵢ
  · exact finiteVariableStage_dpow_mem_of_homogeneous δ ι T deg hdeg S n x.2 hx
  · exact δ.dpow_null hx ▸ Subring.zero_mem _

/-- The divided powers of a stage. -/
noncomputable def stageDividedPowers [IsHomogeneousVariableFamily Cᵢ ι T] (deg : J → ℕ)
    (hdeg : ∀ j : J, T j ∈ Cᵢ (deg j)) (S : Finset J) :
    DividedPowerStructure (stageGrade δ ι T S) where
  dpow n x := ⟨δ.dpow n (x : C), by exact stage_dpow_mem δ ι T deg hdeg S n x⟩
  dpow_null {n x} hx :=
    Subtype.ext (δ.dpow_null fun h ↦ hx ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).2 h))
  dpow_zero {x} hx :=
    Subtype.ext (δ.dpow_zero ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx))
  dpow_one {x} hx :=
    Subtype.ext (δ.dpow_one ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx))
  dpow_mem {n x} hn hx :=
    (mem_positiveEvenPart_stageGrade_iff δ ι T S _).2
      (δ.dpow_mem hn ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx))
  dpow_mem_grade {n e x} hn hx hxe :=
    δ.dpow_mem_grade hn ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx) hxe
  dpow_mul {m n x} hx := by
    refine Subtype.ext ?_
    push_cast
    exact δ.dpow_mul ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx)
  dpow_mul_even {n x y} hn hx hy := by
    refine Subtype.ext ?_
    push_cast
    exact δ.dpow_mul_even hn (mem_evenPart_of_mem_evenPart_stageGrade δ ι T S hx)
      ((mem_positiveEvenPart_stageGrade_iff δ ι T S y).1 hy)
  dpow_mul_odd {n e e' x y} hn hx hy := by
    refine Subtype.ext ?_
    push_cast
    exact δ.dpow_mul_odd hn hx hy
  dpow_add {n x y} hx hy := by
    refine Subtype.ext ?_
    push_cast
    exact δ.dpow_add ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx)
      ((mem_positiveEvenPart_stageGrade_iff δ ι T S y).1 hy)
  dpow_dpow {m n x} hm hn hx := by
    refine Subtype.ext ?_
    push_cast
    exact δ.dpow_dpow hm hn ((mem_positiveEvenPart_stageGrade_iff δ ι T S x).1 hx)

/-- The divided powers of a stage are those of $C$. -/
@[simp]
theorem stageDividedPowers_dpow [IsHomogeneousVariableFamily Cᵢ ι T] (deg : J → ℕ)
    (hdeg : ∀ j : J, T j ∈ Cᵢ (deg j)) (S : Finset J) (n : ℕ)
    (x : finiteVariableStage δ ι T S) :
    ((stageDividedPowers δ ι T deg hdeg S).dpow n x : C) = δ.dpow n (x : C) := rfl

/-- A stage as a graded algebra with divided powers. -/
noncomputable def stageDPAlgebra [IsHomogeneousVariableFamily Cᵢ ι T] (deg : J → ℕ)
    (hdeg : ∀ j : J, T j ∈ Cᵢ (deg j)) (S : Finset J) : GradedDPAlgebra.{u, z} R where
  carrier := finiteVariableStage δ ι T S
  ring := inferInstance
  algebra := stageAlgebra δ ι T S
  grade := stageGrade δ ι T S
  graded := stageGradedAlgebra δ ι T S
  strict := stageStrictlyGradedComm δ ι T S
  gamma := stageDividedPowers δ ι T deg hdeg S

end DividedPowers.TateResolution

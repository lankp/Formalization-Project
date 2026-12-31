/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/OffDiagonalClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Graphs of proper morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isProper_pullbackLift_of_isProper`: the graph of a proper morphism is
  proper
* `AlgebraicGeometry.Space.isClosed_range_pointsMap_of_isProper`: the image of a proper morphism is
  closed
* `notMem_of_mem_closure_of_mem_closure`: a lemma on closures in a space with two maps to another

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
* [Stacks Project, Tag 04NX](https://stacks.math.columbia.edu/tag/04NX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- Let `pr₁, pr₂ : P → X` be maps of topological spaces, `V, T ⊆ X` with `closure T ∩ V ⊆ T`, and
`O, K, Δ ⊆ P` such that

* each point of `closure O` with one of its images in `V` lies in `K`,
* both images of each point of `K` lie in `V`,
* each point of `K` with both images in `T` lies in `Δ`,
* `Δ` does not meet `closure O`.

Then both images of a point of `closure O` lie outside `V` if they lie in `closure T`. -/
theorem notMem_of_mem_closure_of_mem_closure {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] (pr₁ pr₂ : P → X) {V T : Set X} (hTV : closure T ∩ V ⊆ T)
    {O K Δ : Set P} (hK₁ : closure O ∩ pr₁ ⁻¹' V ⊆ K) (hK₂ : closure O ∩ pr₂ ⁻¹' V ⊆ K)
    (hKV : K ⊆ pr₁ ⁻¹' V ∩ pr₂ ⁻¹' V) (hKΔ : ∀ w ∈ K, pr₁ w ∈ T → pr₂ w ∈ T → w ∈ Δ)
    (hΔ : Disjoint (closure O) Δ) {w : P} (hw : w ∈ closure O) (h₁ : pr₁ w ∈ closure T)
    (h₂ : pr₂ w ∈ closure T) : pr₁ w ∉ V ∧ pr₂ w ∉ V := by
  have key : w ∉ K := fun hwK ↦
    Set.disjoint_left.1 hΔ hw (hKΔ w hwK (hTV ⟨h₁, (hKV hwK).1⟩) (hTV ⟨h₂, (hKV hwK).2⟩))
  exact ⟨fun hv ↦ key (hK₁ ⟨hw, hv⟩), fun hv ↦ key (hK₂ ⟨hw, hv⟩)⟩

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `π : X ⟶ Y` be separated and `ψ : V ⟶ U` proper, with `q : U ⟶ Y` and `ι : V ⟶ X` such that
`ψ ≫ q = ι ≫ π`.  Then `(ψ, ι) : V ⟶ U ×_Y X` is proper. -/
theorem isProper_pullbackLift_of_isProper {V U X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : IsAlgebraicSpace B S hS V) (hU : IsAlgebraicSpace B S hS U)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    {ψ : V ⟶ U} {ι : V ⟶ X} {q : U ⟶ Y} {π : X ⟶ Y} (hψ : IsProper B S hS ψ)
    (hπ : IsSeparated B S hS π) (h : ψ ≫ q = ι ≫ π) :
    IsProper B S hS (pullback.lift ψ ι h) := by
  have hfst : IsSeparated B S hS (pullback.fst q π) :=
    isSeparated_pullback_fst_of_snd B S hS π q (isSeparated_pullback B S hS π q hπ)
  refine isProper_of_comp_of_isSeparated B S hS hV
    (isAlgebraicSpace_pullback B S hS q π hU hX hY) hU _ _ ?_ hfst
  rw [pullback.lift_fst]
  exact hψ

/-- The image of a proper morphism of algebraic spaces is closed. -/
theorem isClosed_range_pointsMap_of_isProper {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G} (hf : IsProper B S hS f) :
    @IsClosed _ (pointTopology B S hS G) (Set.range (pointsMap B S hS F f)) := by
  let := pointTopology B S hS F
  let := pointTopology B S hS G
  have := isClosedMap_pointsMap_of_pullback_fst_id B S hS f (hf.2.2 G hG (𝟙 G))
  simpa using this _ isClosed_univ

end AlgebraicGeometry.Space

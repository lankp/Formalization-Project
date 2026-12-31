/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoveringComparisonTopologies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Syntomic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.Zariski
public import Preliminaries.ModulesOnSites.OverFunctorExact

/-!
# Comparison of the coverings of algebraic spaces in the six topologies

A Zariski covering is étale, an étale covering is smooth, a smooth covering is syntomic, a syntomic
covering is an fppf covering, and an fppf covering is an fpqc covering.

## Main results

* `AlgebraicGeometry.Space.isSmoothCovering_of_isEtaleCovering`,
  `AlgebraicGeometry.Space.isSyntomicCovering_of_isSmoothCovering`,
  `AlgebraicGeometry.Space.isFppfCovering_of_isSyntomicCovering`, and their composites.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0DFA, 0DFB, 0DFC, 0DFQ
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0DFA.** An étale covering of an algebraic space is a smooth covering. -/
@[stacks 0DFA "étale coverings"]
theorem isSmoothCovering_of_isEtaleCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsEtaleCovering B S hS X f) :
    IsSmoothCovering B S hS X f :=
  ⟨hf.target_isAlgebraicSpace, hf.source_isAlgebraicSpace,
    fun i ↦ isSmooth_of_isEtale B S hS hf.target_isAlgebraicSpace (hf.etale i),
    hf.jointly_surjective⟩

/-- **Stacks 0DFB.** A smooth covering of an algebraic space is a syntomic covering. -/
@[stacks 0DFB "smooth coverings"]
theorem isSyntomicCovering_of_isSmoothCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsSmoothCovering B S hS X f) :
    IsSyntomicCovering B S hS X f :=
  ⟨hf.target_isAlgebraicSpace, hf.source_isAlgebraicSpace,
    fun i ↦ isSyntomic_of_isSmooth B S hS _ (hf.smooth i), hf.jointly_surjective⟩

/-- **Stacks 0DFB.** An étale covering of an algebraic space is a syntomic covering. -/
@[stacks 0DFB "étale coverings"]
theorem isSyntomicCovering_of_isEtaleCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsEtaleCovering B S hS X f) :
    IsSyntomicCovering B S hS X f :=
  isSyntomicCovering_of_isSmoothCovering B S hS
    (isSmoothCovering_of_isEtaleCovering B S hS hf)

/-- **Stacks 0DFC.** A syntomic covering of an algebraic space is an fppf covering. -/
@[stacks 0DFC "syntomic coverings"]
theorem isFppfCovering_of_isSyntomicCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsSyntomicCovering B S hS X f) :
    IsFppfCovering B S hS X f :=
  ⟨hf.target_isAlgebraicSpace, hf.source_isAlgebraicSpace,
    fun i ↦ isFlat_of_isSyntomic B S hS (hf.syntomic i),
    fun i ↦ isLocallyOfFinitePresentation_of_isSyntomic B S hS (hf.syntomic i),
    hf.jointly_surjective⟩

/-- **Stacks 0DFC.** An étale covering of an algebraic space is an fppf covering. -/
@[stacks 0DFC "étale coverings"]
theorem isFppfCovering_of_isEtaleCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsEtaleCovering B S hS X f) :
    IsFppfCovering B S hS X f :=
  isFppfCovering_of_isSyntomicCovering B S hS
    (isSyntomicCovering_of_isEtaleCovering B S hS hf)

/-- **Stacks 0DFQ.** An étale covering of an algebraic space is an fpqc covering. -/
@[stacks 0DFQ "étale coverings"]
theorem isFpqcCovering_of_isEtaleCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F)
    (hf : IsEtaleCovering B S hS X f) :
    IsFpqcCovering B S hS f :=
  isFpqcCovering_of_isFppfCovering B S hS X f
    (isFppfCovering_of_isEtaleCovering B S hS hf)

/-- **Stacks 0DFA.** A Zariski covering of an algebraic space is a smooth covering. -/
@[stacks 0DFA "Zariski coverings"]
theorem isSmoothCovering_of_isZariskiCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hF : IsAlgebraicSpace B S hS F) (hX : ∀ i, IsAlgebraicSpace B S hS (X i))
    (hf : IsZariskiCovering B S hS I X f) :
    IsSmoothCovering B S hS X f :=
  isSmoothCovering_of_isEtaleCovering B S hS
    (isEtaleCovering_of_isZariskiCovering B S hS hF hX hf)

/-- **Stacks 0DFB.** A Zariski covering of an algebraic space is a syntomic covering. -/
@[stacks 0DFB "Zariski coverings"]
theorem isSyntomicCovering_of_isZariskiCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hF : IsAlgebraicSpace B S hS F) (hX : ∀ i, IsAlgebraicSpace B S hS (X i))
    (hf : IsZariskiCovering B S hS I X f) :
    IsSyntomicCovering B S hS X f :=
  isSyntomicCovering_of_isSmoothCovering B S hS
    (isSmoothCovering_of_isZariskiCovering B S hS hF hX hf)

/-- **Stacks 0DFC.** A Zariski covering of an algebraic space is an fppf covering. -/
@[stacks 0DFC "Zariski coverings"]
theorem isFppfCovering_of_isZariskiCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hF : IsAlgebraicSpace B S hS F) (hX : ∀ i, IsAlgebraicSpace B S hS (X i))
    (hf : IsZariskiCovering B S hS I X f) :
    IsFppfCovering B S hS X f :=
  isFppfCovering_of_isSyntomicCovering B S hS
    (isSyntomicCovering_of_isZariskiCovering B S hS hF hX hf)

end AlgebraicGeometry.Space

end

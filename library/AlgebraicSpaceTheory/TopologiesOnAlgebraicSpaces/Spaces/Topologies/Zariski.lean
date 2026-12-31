/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/Zariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FormallySmooth.EtaleCovering

/-!
# Zariski coverings of algebraic spaces

A Zariski covering is a jointly surjective family of open immersions.

## Main definitions

* `AlgebraicGeometry.Space.IsZariskiCovering`: a family of open immersions whose images cover the
  points of the target.

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_of_isZariskiCovering`: a Zariski covering is an étale
  covering.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 041G, 0DF1
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.Space

/-- **Stacks 041G.** A family of morphisms with common target is a *Zariski covering* if its members
are open immersions and their images cover the points of the target. -/
@[stacks 041G]
abbrev IsZariskiCovering (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (I : Type v) (Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (f : ∀ i, Xᵢ i ⟶ X) : Prop :=
  (∀ i, IsOpenImmersion B S hS (f i)) ∧
    (∀ x : points B S hS X,
      ∃ i : I, ∃ y : points B S hS (Xᵢ i),
        pointsMap B S hS (Xᵢ i) (f i) y = x)

/-- **Stacks 0DF1.** A Zariski covering of an algebraic space is an étale covering. -/
@[stacks 0DF1]
lemma isEtaleCovering_of_isZariskiCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {I : Type v} {Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, Xᵢ i ⟶ X}
    (hX : IsAlgebraicSpace B S hS X)
    (hXᵢ : ∀ i, IsAlgebraicSpace B S hS (Xᵢ i))
    (h : IsZariskiCovering B S hS I Xᵢ f) :
    IsEtaleCovering B S hS Xᵢ f := by
  exact ⟨hX, hXᵢ, fun i ↦ isEtale_of_isOpenImmersion B S hS (h.1 i),
    (isJointlySurjective_iff B S hS _ _).2 h.2⟩

end AlgebraicGeometry.Space

end

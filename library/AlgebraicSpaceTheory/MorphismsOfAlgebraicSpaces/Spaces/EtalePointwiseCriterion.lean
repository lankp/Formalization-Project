/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtalePointwiseCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms that are étale at every point

## Main results

* `AlgebraicGeometry.Space.isEtale_of_forall_isEtaleAt`: a morphism that is étale at every point is
  étale.

## References

* [Stacks Project, Tag 03XT](https://stacks.math.columbia.edu/tag/03XT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces that is étale at every point of its source is étale [Stacks
Project, Tag 03XT]. -/
theorem isEtale_of_forall_isEtaleAt (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (h : ∀ x : points B S hS X, IsEtaleAt B S hS f x) :
    IsEtale B S hS f := by
  classical
  choose U hU x' hx' hUf using h
  let XS : AlgebraicSpaces B S hS := ⟨X, hX⟩
  let YS : AlgebraicSpaces B S hS := ⟨Y, hY⟩
  let US : points B S hS X → AlgebraicSpaces B S hS := fun x ↦ ⟨(U x).toFunctor, (hU x).1⟩
  let ιS : ∀ x, US x ⟶ XS := fun x ↦ ObjectProperty.homMk (U x).ι
  have hcov : IsEtaleCovering B S hS (fun x ↦ (US x).obj) (fun x ↦ (ιS x).hom) :=
    ⟨hX, fun x ↦ (hU x).1, fun x ↦ isEtale_ι_of_isOpenSubspace (hU x),
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, ⟨x' x, hx' x⟩⟩⟩
  let Q : MorphismProperty (AlgebraicSpaces B S hS) :=
    fun ⦃_ _ : AlgebraicSpaces B S hS⦄ k ↦ IsEtale B S hS k.hom
  let _ : Q.IsLocalAtSource (Topology.precoverage.{u, u + 1} .etale B S hS) :=
    isEtale_isLocalAtSource_etale.{u, u + 1} B S hS
  have hR : Presieve.ofArrows US ιS ∈ Topology.precoverage.{u, u + 1} .etale B S hS XS :=
    ⟨points B S hS X, US, ιS, rfl, hX, fun x ↦ (hU x).1, hcov⟩
  change Q (ObjectProperty.homMk f : XS ⟶ YS)
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := Q) hR ?_
  rintro _ _ ⟨x⟩
  exact hUf x

end AlgebraicGeometry.Space

end

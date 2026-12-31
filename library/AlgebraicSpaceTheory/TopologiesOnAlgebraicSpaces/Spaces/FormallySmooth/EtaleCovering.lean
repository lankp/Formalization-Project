/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FormallySmooth/EtaleCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent

/-!
# Composition and base change of étale coverings of algebraic spaces

Étale coverings of algebraic spaces are stable under composition and base change.

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_comp`
* `AlgebraicGeometry.Space.isEtaleCovering_pullback`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 041F
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

/-- **Stacks 041F.** Étale coverings of the members of an étale covering compose to an étale
covering. -/
@[stacks 041F "etale_covering_comp"]
theorem isEtaleCovering_comp
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} (J : I → Type w)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (f : ∀ i, Xᵢ i ⟶ X)
    (Xᵢⱼ : ∀ i, J i → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (g : ∀ i j, Xᵢⱼ i j ⟶ Xᵢ i)
    (hf : IsEtaleCovering B S hS Xᵢ f)
    (hg : ∀ i, IsEtaleCovering B S hS (Xᵢⱼ i) (g i)) :
    IsEtaleCovering B S hS
      (fun ij : (i : I) × J i ↦ Xᵢⱼ ij.1 ij.2)
      (fun ij ↦ g ij.1 ij.2 ≫ f ij.1) := by
  refine ⟨hf.target_isAlgebraicSpace,
    (fun ij ↦ (hg ij.1).source_isAlgebraicSpace ij.2),
    (fun ij ↦ isEtale_comp B S hS ((hg ij.1).etale ij.2) (hf.etale ij.1)), ?_⟩
  refine (isJointlySurjective_iff B S hS _ _).2 fun p ↦ ?_
  obtain ⟨i, q, rfl⟩ := (isJointlySurjective_iff B S hS _ _).1 hf.jointly_surjective p
  obtain ⟨j, r, rfl⟩ := (isJointlySurjective_iff B S hS _ _).1 (hg i).jointly_surjective q
  exact ⟨⟨i, j⟩, r, by rw [pointsMap_comp, Function.comp_apply]⟩

/-- **Stacks 041F.** The base change of an étale covering of an algebraic space along a morphism of
algebraic spaces is an étale covering. -/
@[stacks 041F "etale_covering_base_change"]
theorem isEtaleCovering_pullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : X' ⟶ X) (hX' : IsAlgebraicSpace B S hS X')
    (Y : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, Y i ⟶ X)
    (h : IsEtaleCovering B S hS Y f) :
    IsEtaleCovering B S hS (fun i ↦ CategoryTheory.Limits.pullback g (f i))
      (fun i ↦ CategoryTheory.Limits.pullback.fst g (f i)) := by
  let X₁ : AlgebraicSpaces B S hS := ⟨X, h.target_isAlgebraicSpace⟩
  let X₁' : AlgebraicSpaces B S hS := ⟨X', hX'⟩
  let Y₁ (i : I) : AlgebraicSpaces B S hS := ⟨Y i, h.source_isAlgebraicSpace i⟩
  have hsq (i : I) := AlgebraicSpaces.isPullback_fiberProduct B S hS (F := X₁') (G := Y₁ i)
    (H := X₁) (ObjectProperty.homMk g) (ObjectProperty.homMk (f i))
  refine ⟨hX', fun i ↦ (AlgebraicSpaces.fiberProduct B S hS (F := X₁') (G := Y₁ i)
    (H := X₁) (ObjectProperty.homMk g) (ObjectProperty.homMk (f i))).property,
    fun i ↦ isEtale_of_isPullback B S hS _ _ _ _ (hsq i).flip (h.etale i),
    (isJointlySurjective_iff B S hS _ _).2 fun x' ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := (isJointlySurjective_iff B S hS _ _).1 h.jointly_surjective
    (pointsMap B S hS X' g x')
  obtain ⟨w, hw, -⟩ := exists_point_of_isPullback B S hS (hsq i) x' y hy.symm
  exact ⟨i, w, hw⟩

end AlgebraicGeometry.Space

end

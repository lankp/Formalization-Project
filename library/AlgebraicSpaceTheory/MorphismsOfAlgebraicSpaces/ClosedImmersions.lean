/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ClosedImmersions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme

/-!
# Closed immersions of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isClosedImmersion`: a closed immersion is affine.
* `AlgebraicGeometry.Space.isFinite_of_isClosedImmersion`: a closed immersion is finite.
* `CategoryTheory.Subfunctor.isPullback_inf`: the intersection of two subfunctors is their fibre
  product.
* `AlgebraicGeometry.Space.isClosedImmersion_homOfLe`: a closed subspace is a closed subspace of
  every subfunctor that contains it.
* `AlgebraicGeometry.Space.le_schemeTheoreticUnion_left`,
  `AlgebraicGeometry.Space.le_schemeTheoreticUnion_right`: two closed subspaces are contained in
  their scheme-theoretic union.

## References

* [Stacks Project, Tag 07U2](https://stacks.math.columbia.edu/tag/07U2)
* [Stacks Project, Tag 081Y](https://stacks.math.columbia.edu/tag/081Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Space

/-- The base change of a closed immersion to an affine scheme is an affine closed subscheme. -/
private theorem isAffine_and_isClosedImmersion_pullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} (hf : IsClosedImmersion B S hS f)
    {U : BigFppfOver B S hS} (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (ξ : yoneda.obj U ⟶ Y) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj (hf.rep.pullback ξ)) ∧
      AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (hf.rep.snd ξ)) := by
  have h : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (hf.rep.snd ξ)) :=
    hf.property ξ (hf.rep.fst ξ) _ (hf.rep.isPullback ξ)
  exact ⟨AlgebraicGeometry.isAffine_of_isAffineHom
    ((BigFppfOver.toScheme B S hS).map (hf.rep.snd ξ)), h⟩

/-- A closed immersion of algebraic spaces is affine. -/
@[stacks 07U2, ega "II 1.2.2"]
theorem isAffineHom_of_isClosedImmersion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hf : IsClosedImmersion B S hS f) :
    IsAffineHom B S hS f := by
  intro Z g
  exact ⟨⟨hf.rep.pullback g, (isAffine_and_isClosedImmersion_pullback B S hS hf
    (BigAffineFppf.isAffine_toScheme_obj B S hS Z) g).1⟩, hf.rep.fst g, hf.rep.snd g,
    hf.rep.isPullback g⟩

/-- A closed immersion of algebraic spaces is finite. -/
@[stacks 081Y "finite", ega "II 6.1.5" "(i) finite"]
theorem isFinite_of_isClosedImmersion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f) :
    IsFinite B S hS f := by
  intro U hU ξ
  obtain ⟨hA, _⟩ := isAffine_and_isClosedImmersion_pullback B S hS hf hU ξ
  exact ⟨hf.rep.pullback ξ, hf.rep.snd ξ, hf.rep.fst ξ, hA, inferInstance, hf.rep.isPullback ξ⟩

end AlgebraicGeometry.Space

namespace CategoryTheory.Subfunctor

/-- The intersection of two subfunctors is their fibre product. -/
theorem isPullback_inf {C : Type u} [Category.{v} C] {F : C ⥤ Type w} (G G' : Subfunctor F) :
    IsPullback (Subfunctor.homOfLe (inf_le_right : G ⊓ G' ≤ G'))
      (Subfunctor.homOfLe (inf_le_left : G ⊓ G' ≤ G)) G'.ι G.ι := by
  have hc : Subfunctor.homOfLe (inf_le_right : G ⊓ G' ≤ G') ≫ G'.ι =
      Subfunctor.homOfLe (inf_le_left : G ⊓ G' ≤ G) ≫ G.ι := by ext A x; rfl
  refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ hc)
    (Limits.PullbackCone.IsLimit.mk hc (fun s ↦ Subfunctor.lift (s.snd ≫ G.ι) ?_) ?_ ?_ ?_)
  · intro A x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(s.snd.app A y).property, ?_⟩
    have hv : (s.fst.app A y).val = (s.snd.app A y).val := by
      simpa using congrArg (fun g ↦ g y) (congr_app s.condition A)
    change (s.snd.app A y).val ∈ G'.obj A
    rw [← hv]
    exact (s.fst.app A y).property
  · intro s
    refine (cancel_mono G'.ι).mp ?_
    simp only [Category.assoc, Subfunctor.homOfLe_ι]
    exact s.condition.symm
  · intro s
    refine (cancel_mono G.ι).mp ?_
    simpa only [Category.assoc, Subfunctor.homOfLe_ι] using Subfunctor.lift_ι _ _
  · intro s m hm₁ hm₂
    refine (cancel_mono (G ⊓ G').ι).mp ?_
    calc m ≫ (G ⊓ G').ι
        = (m ≫ Subfunctor.homOfLe (inf_le_left : G ⊓ G' ≤ G)) ≫ G.ι := by
          simp [Category.assoc]
      _ = s.snd ≫ G.ι := by rw [hm₂]
      _ = Subfunctor.lift (s.snd ≫ G.ι) _ ≫ (G ⊓ G').ι := (Subfunctor.lift_ι _ _).symm

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Intersections and unions of closed subspaces -/

/-- A closed subspace of an algebraic space is a closed subspace of every subfunctor that contains
it. -/
theorem isClosedImmersion_homOfLe (Z : ClosedSubspaces B S hS F) {U : Subfunctor F}
    (h : Z.1 ≤ U) :
    IsClosedImmersion B S hS (Subfunctor.homOfLe h) :=
  (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 Z.1.toFunctor) (snd := Subfunctor.homOfLe h)
      (f := Z.1.ι) (g := U.ι) ⟨by simp⟩) Z.2.2

/-- The first of two closed subspaces is contained in their scheme-theoretic union. -/
theorem le_schemeTheoreticUnion_left (hF : IsAlgebraicSpace B S hS F)
    (Y Z : ClosedSubspaces B S hS F) :
    Y.1 ≤ (schemeTheoreticUnion B S hS F hF Y Z).1 :=
  le_sInf fun _ hW ↦ hW.2.1

/-- The second of two closed subspaces is contained in their scheme-theoretic union. -/
theorem le_schemeTheoreticUnion_right (hF : IsAlgebraicSpace B S hS F)
    (Y Z : ClosedSubspaces B S hS F) :
    Z.1 ≤ (schemeTheoreticUnion B S hS F hF Y Z).1 :=
  le_sInf fun _ hW ↦ hW.2.2

end AlgebraicGeometry.Space

end

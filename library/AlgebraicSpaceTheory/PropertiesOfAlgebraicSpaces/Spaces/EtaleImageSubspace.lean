/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleImageSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits

/-!
# The image of an étale morphism from a scheme to an algebraic space

Let `f : yoneda.obj U ⟶ X` be an étale morphism to an algebraic space over `S` and `X'` the open
subspace of `X` whose points are the image of the points of `U`.

## Main definitions

* `AlgebraicGeometry.Space.factorThroughEtaleImage`: the morphism from `U` to `X'` induced by `f`.

## Main results

* `AlgebraicGeometry.Space.surjective_factor_through_etaleImage`,
  `AlgebraicGeometry.Space.etale_factor_through_etaleImage`: it is a surjective étale atlas of `X'`.

## References

* [Stacks Project, Tag 06NF](https://stacks.math.columbia.edu/tag/06NF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

add_to_stacks 06NF "kernel pair" CategoryTheory.Limits.PullbackCone.isLimitOfFactors

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
variable (hX : IsAlgebraicSpace B S hS X)
variable (U : BigFppfOver B S hS)
variable (f : yoneda.obj U ⟶ X)
variable (hf : (MorphismProperty.presheaf (MorphismProperty.inverseImage
  (@Etale.{u} : MorphismProperty Scheme.{u})
  (BigFppfOver.toScheme B S hS))) f)
variable (X' : Subfunctor X) (hX' : IsOpenSubspace B S hS X')
variable (hX'image : Set.range (pointsMap B S hS X'.toFunctor X'.ι) =
  Set.range (pointsMap B S hS (yoneda.obj U) f))

/-- A cartesian square whose legs factor through a monomorphism stays cartesian after factoring. -/
private theorem isPullback_of_factors_comp_mono {C : Type*} [Category C] {A P Q Y Z : C}
    (ι : Z ⟶ Y) [Mono ι] {f : P ⟶ Y} {g : Q ⟶ Y} {a : A ⟶ P} {b : A ⟶ Q}
    {f' : P ⟶ Z} {g' : Q ⟶ Z} (hf : f' ≫ ι = f) (hg : g' ≫ ι = g)
    (h : IsPullback a b f g) : IsPullback a b f' g' :=
  IsPullback.of_isLimit (PullbackCone.isLimitOfFactors f g ι f' g' hf hg
    (PullbackCone.mk a b h.w) h.isLimit)

include hX' hX'image

/-- The morphism from a scheme to the open subspace which is the image of an étale morphism. -/
@[stacks 06NF "induced morphism"]
noncomputable def factorThroughEtaleImage :
    yoneda.obj U ⟶ X'.toFunctor :=
  Classical.choose ((factorsThrough_openSubspace_iff_points B S hS
    hX (isAlgebraicSpace_yoneda B S hS U) X' hX' f).2 (by
      rw [hX'image]))

/-- The induced morphism composed with the inclusion is the given étale morphism. -/
@[stacks 06NF "factorization"]
theorem factorThroughEtaleImage_comp :
    factorThroughEtaleImage B S hS hX U f X' hX' hX'image ≫ X'.ι = f :=
  Classical.choose_spec ((factorsThrough_openSubspace_iff_points B S hS
    hX (isAlgebraicSpace_yoneda B S hS U) X' hX' f).2 (by
      rw [hX'image]))

/-- The induced morphism to the image is surjective. -/
@[stacks 06NF "surjective"]
theorem surjective_factor_through_etaleImage
    (f' : yoneda.obj U ⟶ X'.toFunctor) (hfactor : f' ≫ X'.ι = f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f' := by
  apply (presheafSurjective_iff_isSurjective_yoneda B S hS X'.toFunctor hX'.1 U f').2
  intro p'
  obtain ⟨p, hp⟩ : pointsMap B S hS X'.toFunctor X'.ι p' ∈
      Set.range (pointsMap B S hS (yoneda.obj U) f) := hX'image.le ⟨p', rfl⟩
  refine ⟨p, pointsMap_injective_of_mono B S hS X'.ι ?_⟩
  rw [← pointsMap_comp_apply, hfactor, hp]

omit hX'image
include hX' hf

/-- The induced morphism to the image is étale. -/
@[stacks 06NF "étale"]
theorem etale_factor_through_etaleImage
    (f' : yoneda.obj U ⟶ X'.toFunctor) (hfactor : f' ≫ X'.ι = f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f' := by
  have _ := hX'
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : P.RespectsIso := MorphismProperty.RespectsIso.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  apply MorphismProperty.relative.of_exists (F := yoneda) (P := P)
  intro T g
  have hpb := hf.rep.isPullback (g ≫ X'.ι)
  exact ⟨hf.rep.pullback (g ≫ X'.ι), hf.rep.fst (g ≫ X'.ι),
    hf.rep.snd (g ≫ X'.ι), isPullback_of_factors_comp_mono X'.ι hfactor rfl hpb,
    hf.property (g ≫ X'.ι) (hf.rep.fst (g ≫ X'.ι))
      (hf.rep.snd (g ≫ X'.ι)) hpb⟩

end AlgebraicGeometry.Space

end

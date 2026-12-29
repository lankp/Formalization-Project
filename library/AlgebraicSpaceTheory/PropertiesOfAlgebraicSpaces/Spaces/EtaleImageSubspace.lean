/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleImageSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.Tags.StacksAttribute

/-!
# The image of an étale morphism from a scheme to an algebraic space (Stacks 06NF)

An étale morphism `f : yoneda.obj U ⟶ X` from a represented presheaf to an algebraic space over
`S` factors through the open subspace of `X` whose points are the image of the points of `U`.
The induced morphism is a surjective étale atlas of that open subspace, its kernel pair is the
same as the kernel pair of `f`, that kernel pair is an étale equivalence relation, and the open
subspace is the fppf sheaf quotient of `U` by it.

## Main definitions

* `AlgebraicGeometry.Space.factorThroughEtaleImage` is the induced morphism to the image open
  subspace.

## Main results

* `AlgebraicGeometry.Space.factorThroughEtaleImage_comp`: the factorization equation.
* `AlgebraicGeometry.Space.surjective_factor_through_etaleImage` and
  `AlgebraicGeometry.Space.etale_factor_through_etaleImage`: the induced morphism is a
  surjective étale atlas.

## Implementation notes

The image open subspace is specified by its set of points, as in the correspondence of
Tag 03BZ, and the factorization comes from the pointwise criterion of Tag 03IE, so
`factorThroughEtaleImage` is a `Classical.choose` whose defining property is
`factorThroughEtaleImage_comp`; the three results about the induced morphism are therefore
stated for an arbitrary morphism satisfying the factorization equation.

Surjectivity is Tag 03H5 together with injectivity of the inclusion on points (Tag 06RV).
Étaleness, the kernel-pair invariance, and the quotient property all rest on the same general
fact, that a pullback square is unchanged when both its legs factor through a monomorphism:
`CategoryTheory.Limits.PullbackCone.isLimitOfFactors`. The equivalence relation and the
quotient are then Tag 0262, parts (1) and (3), applied to the induced atlas. Together these
make the data a presentation in the sense of `AlgebraicGeometry.Space.Presentation` (Tag 0263).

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

/-- A pullback square whose legs factor through a monomorphism is a pullback after factoring. -/
private theorem isPullback_of_factors_comp_mono {C : Type*} [Category C] {A P Q Y Z : C}
    (ι : Z ⟶ Y) [Mono ι] {f : P ⟶ Y} {g : Q ⟶ Y} {a : A ⟶ P} {b : A ⟶ Q}
    {f' : P ⟶ Z} {g' : Q ⟶ Z} (hf : f' ≫ ι = f) (hg : g' ≫ ι = g)
    (h : IsPullback a b f g) : IsPullback a b f' g' :=
  IsPullback.of_isLimit (PullbackCone.isLimitOfFactors f g ι f' g' hf hg
    (PullbackCone.mk a b h.w) h.isLimit)

include hX' hX'image

/-- The morphism from a scheme to the open subspace corresponding to the image
of its étale map. -/
@[stacks 06NF "induced morphism"]
noncomputable def factorThroughEtaleImage :
    yoneda.obj U ⟶ X'.toFunctor :=
  Classical.choose ((factorsThrough_openSubspace_iff_points B S hS
    hX (isAlgebraicSpace_yoneda B S hS U) X' hX' f).2 (by
      rw [hX'image]))

/-- The induced morphism composes with the inclusion to give the original
étale map. -/
@[stacks 06NF "factorization"]
theorem factorThroughEtaleImage_comp :
    factorThroughEtaleImage B S hS hX U f X' hX' hX'image ≫ X'.ι = f :=
  Classical.choose_spec ((factorsThrough_openSubspace_iff_points B S hS
    hX (isAlgebraicSpace_yoneda B S hS U) X' hX' f).2 (by
      rw [hX'image]))

/-- The induced map to the image open subspace is surjective. -/
@[stacks 06NF "surjective"]
theorem surjective_factor_through_etaleImage
    (f' : yoneda.obj U ⟶ X'.toFunctor) (hfactor : f' ≫ X'.ι = f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f' := by
  apply (surjective_iff_surjective_pointsMap B S hS X'.toFunctor hX'.1 U f').2
  intro p'
  obtain ⟨p, hp⟩ : pointsMap B S hS X'.toFunctor X'.ι p' ∈
      Set.range (pointsMap B S hS (yoneda.obj U) f) := by
    rw [← hX'image]
    exact ⟨p', rfl⟩
  refine ⟨p, (pointsMap_injective_of_mono B S hS X'.ι) ?_⟩
  calc
    pointsMap B S hS X'.toFunctor X'.ι
        (pointsMap B S hS (yoneda.obj U) f' p) =
      pointsMap B S hS (yoneda.obj U) (f' ≫ X'.ι) p :=
        (congrFun (pointsMap_comp B S hS _ f' X'.ι) p).symm
    _ = pointsMap B S hS (yoneda.obj U) f p := by rw [hfactor]
    _ = pointsMap B S hS X'.toFunctor X'.ι p' := hp

omit hX'image
include hX' hf

/-- The induced map to the image open subspace is étale. -/
@[stacks 06NF "étale"]
theorem etale_factor_through_etaleImage
    (f' : yoneda.obj U ⟶ X'.toFunctor) (hfactor : f' ≫ X'.ι = f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f' := by
  -- `hX'` is not needed for étaleness, but it is part of this statement's signature and the
  -- statements above this one pass it by name, so it is kept and discharged here.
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

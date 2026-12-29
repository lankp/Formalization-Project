/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Blowup.QuasiProjective

/-!
# Chow's lemma for algebraic spaces: the statement

Chow's lemma for algebraic spaces says that an algebraic space `X` over `Spec A` whose structure
morphism is separated and of finite type is the target of a proper surjective morphism `X' ⟶ X`
whose source is a *scheme*, H-quasi-projective over `Spec A`. This file states that conclusion and
the lemma itself as propositions, and proves closure properties of the conclusion.

## Main definitions

* `AlgebraicGeometry.Space.HasChowSchemeCover`: the existence, for a single algebraic space, of a
  scheme in the site, proper and surjective over the space, whose structure morphism to the base
  is H-quasi-projective.

## Main results

* `AlgebraicGeometry.Space.isProper_of_isIso`: an isomorphism of algebraic spaces over `S` is
  proper.
* `AlgebraicGeometry.Space.exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact`: an
  algebraic space quasi-compact over a compact base admits a surjective étale chart whose source
  is an affine scheme.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- There is an object `X'` of the big fppf site over `S` — that is, a scheme over `S` inside the
site — and a morphism from the presheaf it represents to `X` which is proper and surjective, such
that the structure morphism of `X'` to `S` is H-quasi-projective. -/
def HasChowSchemeCover (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (X' : BigFppfOver B S hS) (p : yoneda.obj X' ⟶ X),
    IsProper B S hS p ∧ IsSurjective B S hS p ∧
      IsHQuasiProjective (B.inclusion.map X'.hom)

/-- An isomorphism of algebraic spaces over `S` is proper. -/
theorem isProper_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e] :
    IsProper B S hS e :=
  ⟨isSeparated_of_isIso B S hS e,
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS e (isEtale_of_isIso B S hS e),
      isQuasiCompact_of_isIso B S hS e⟩,
    universallyClosed_of_isIso B S hS e⟩

/-! ### The affine surjective étale chart of the source -/

/-- An algebraic space quasi-compact over a compact base is quasi-compact. -/
theorem isQuasiCompactSpace_of_isQuasiCompact_toBase [CompactSpace S]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS))))
    (hf : IsQuasiCompact B S hS f) : IsQuasiCompactSpace B S hS X := by
  have hTc : CompactSpace ((BigFppfOver.toScheme B S hS).obj (Over.mk (𝟙 (B.obj hS)))) :=
    inferInstanceAs (CompactSpace S)
  have h := hf (yoneda.obj (Over.mk (𝟙 (B.obj hS))))
    (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS))))
    (isQuasiCompactSpace_yoneda_obj B S hS hTc) (𝟙 _)
  have : IsIso (pullback.snd (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj hS))))) f) :=
    (IsPullback.of_hasPullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj hS))))) f).flip.isIso_fst_of_isIso
  exact IsQuasiCompactSpace.of_iso B S hS h
    (asIso (pullback.snd (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj hS))))) f))

/-- An algebraic space over a compact base `S` whose structure morphism is quasi-compact admits a
surjective étale chart whose source is an affine scheme. -/
theorem exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact [CompactSpace S]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) (hf : IsQuasiCompact B S hS f) :
    ∃ (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
        (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf c ∧
        IsEtale B S hS c :=
  (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X hX).1
    (isQuasiCompactSpace_of_isQuasiCompact_toBase B S hS f hf)

end AlgebraicGeometry.Space

end

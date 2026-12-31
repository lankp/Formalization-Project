/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic

/-!
# Chow covers by schemes

## Main definitions

* `AlgebraicGeometry.Space.HasChowSchemeCover`: a presheaf over `S` has a proper surjective morphism
  from a scheme that is H-quasi-projective over `S`.

## Main results

* `AlgebraicGeometry.Space.exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact`: an
  algebraic space that is quasi-compact over a compact base has an affine étale atlas.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of the site is a morphism over `S`. -/
theorem toScheme_map_comp_hom {A D : BigFppfOver B S hS} (k : A ⟶ D) :
    (BigFppfOver.toScheme B S hS).map k ≫ B.inclusion.map D.hom = B.inclusion.map A.hom := by
  rw [show (BigFppfOver.toScheme B S hS).map k = B.inclusion.map k.left from rfl,
    ← Functor.map_comp, Over.w]

/-- The structure morphism of an object of the site is its morphism to the final object. -/
theorem toScheme_map_from_mkIdTerminal (W : BigFppfOver B S hS) :
    (BigFppfOver.toScheme B S hS).map (Over.mkIdTerminal.from W) =
      B.inclusion.map W.hom :=
  congrArg B.inclusion.map
    (show (Over.mkIdTerminal.from W : W ⟶ Over.mk (𝟙 (B.obj hS))).left = W.hom by simp)

/-- There are a scheme `X'` of the site that is H-quasi-projective over `S` and a proper surjective
morphism `X' ⟶ X`. -/
def HasChowSchemeCover (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (X' : BigFppfOver B S hS) (p : yoneda.obj X' ⟶ X),
    IsProper B S hS p ∧ IsSurjective B S hS p ∧
      IsHQuasiProjective (B.inclusion.map X'.hom)

/-- An isomorphism is proper. -/
theorem isProper_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e] :
    IsProper B S hS e :=
  ⟨isSeparated_of_isIso B S hS e,
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS e (isEtale_of_isIso B S hS e),
      isQuasiCompact_of_isIso B S hS e⟩,
    universallyClosed_of_isIso B S hS e⟩

/-- An algebraic space that is quasi-compact over a compact base is quasi-compact. -/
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

/-- An algebraic space that is quasi-compact over a compact base has a surjective étale chart by an
affine scheme. -/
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

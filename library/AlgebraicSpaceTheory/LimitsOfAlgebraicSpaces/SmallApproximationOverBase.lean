/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SmallApproximationOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.SubterminalRestriction
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductQuasiCompact
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactZariskiLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Comma.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import SchemeTheory.TopologiesOnSchemes.BigFppfOverTypeSheafification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldExtensionDescent.StructureMorphismBaseChange

/-!
# A small approximation by spaces of finite presentation over a base of finite presentation

Let `S` be a quasi-separated locally Noetherian scheme of a big fppf site, locally of finite
presentation over `Spec ℤ` (for instance the spectrum of a finite field). An algebraic space `X`
over `S` whose view over `Spec ℤ` has a Noetherian approximation indexed by a set small for the
site — the conclusion of Stacks 07SU with its index set bounded — is the limit of an inverse system
of algebraic spaces of finite presentation over `S` with affine transition morphisms, indexed by a
set small for the site. This is the case `Y = S` of Stacks 09NS, with the size of the index set
retained, which is what Stacks 07SR consumes.

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isAffineHom_relocalizeMap`: affineness of a morphism of
  presheaves descends along the lower-shriek extension of Stacks 03I5 (2).

## Implementation notes

The structure morphism `X_ℤ ⟶ S` is defined over a stage `a₀` of the given system, by Stacks 0CP4
(`AlgebraicGeometry.Space.exists_stage_map_of_relativelyLimitPreserving`), since `S` is locally of
finite presentation over `Spec ℤ`. The stages above `a₀` compute the same limit and are algebraic
spaces over `S`, that is, objects of the slice over the representable presheaf of `S`; the
equivalence of Stacks 04SG (`AlgebraicGeometry.smallerBasePresheafEquivalence`) returns them to the
big fppf site of `S`. Finite presentation over `S` and affineness are read off over `Spec ℤ`, where
they hold because the stages are of finite type over `Spec ℤ` and `S` is Noetherian and
quasi-separated.

## References

* [Stacks Project, Tag 07SU](https://stacks.math.columbia.edu/tag/07SU)
* [Stacks Project, Tag 09NS](https://stacks.math.columbia.edu/tag/09NS)
* [Stacks Project, Tag 0CP4](https://stacks.math.columbia.edu/tag/0CP4)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- **Affineness of a morphism of presheaves descends along the lower-shriek extension of
Stacks 03I5 (2).** A test of affineness of `f` over `W` extends to a test of `Λ_h f` over `S`;
the affine object representing the base change upstairs has its structure morphism to `S`
factoring through `W` by the base change square itself, so it is the image of an affine object
over `W`, and the extension reflects Cartesian squares. -/
theorem Space.isAffineHom_of_isAffineHom_relocalizeMap {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G)
    (hf : Space.IsAffineHom B S hS ((OverShriek.relocalizePresheafFunctor h).map f)) :
    Space.IsAffineHom B W hW f := by
  intro Z g
  let L := OverShriek.relocalizePresheafFunctor h
  let Zi := (BigAffineFppf.inclusion B W hW).obj Z
  obtain ⟨W', p', q', hpb⟩ := hf ⟨(Over.map h).obj Zi, Z.property⟩
    (relocalizeChart B W S hW hS h g)
  obtain ⟨ψ, hψ, σ, hσ⟩ := exists_relocalizeChart B W S hW hS h _ p'
  have key : yoneda.map (relocalizeBaseHom B W S hW hS h hψ ≫
        relocalizeOverHom B W S hW hS h (Over.mk ψ)) =
      yoneda.map (q' ≫ relocalizeOverHom B W S hW hS h Zi) := by
    calc yoneda.map (relocalizeBaseHom B W S hW hS h hψ ≫
          relocalizeOverHom B W S hW hS h (Over.mk ψ))
        = p' ≫ OverShriek.relocalizeToYoneda h F := by
          rw [hσ, Category.assoc, relocalizeChart_comp_relocalizeToYoneda, yoneda.map_comp]
      _ = p' ≫ L.map f ≫ OverShriek.relocalizeToYoneda h G := by
          rw [relocalizeToYoneda_naturality]
      _ = yoneda.map q' ≫ relocalizeChart B W S hW hS h g ≫
            OverShriek.relocalizeToYoneda h G := by
          rw [← Category.assoc, hpb.w, Category.assoc]
      _ = yoneda.map (q' ≫ relocalizeOverHom B W S hW hS h Zi) := by
          rw [relocalizeChart_comp_relocalizeToYoneda, yoneda.map_comp]
  have hψ' : ψ = q'.left ≫ Zi.hom := by
    have := congrArg Over.Hom.left (yoneda.map_injective key)
    simpa [relocalizeBaseHom, relocalizeOverHom] using this
  subst hψ'
  let V : BigFppfOver B W hW := Over.mk (q'.left ≫ Zi.hom)
  let qV : V ⟶ Zi := Over.homMk q'.left rfl
  let ι := relocalizeBaseHom B W S hW hS h hψ
  have h2 : ι ≫ (Over.map h).map qV = q' := Over.OverMorphism.ext (Category.id_comp q'.left)
  have _ : ReflectsLimitsOfShape WalkingCospan L := relocalizePresheaf_reflectsPullbacks h
  have _ := relocalizePresheaf_faithful h
  let ρV := relocalizedYonedaIso B (B.obj hW) (B.obj hS) h V
  let ρZ := relocalizedYonedaIso B (B.obj hW) (B.obj hS) h Zi
  have hnat : ρV.inv ≫ L.map (yoneda.map qV) = yoneda.map ((Over.map h).map qV) ≫ ρZ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h qV
  have hL : IsPullback (L.map σ) (L.map (yoneda.map qV)) (L.map f) (L.map g) := by
    refine hpb.of_iso (yoneda.mapIso (asIso ι) ≪≫ ρV.symm) (Iso.refl _) ρZ.symm (Iso.refl _)
      ?_ ?_ ?_ ?_
    · change p' ≫ 𝟙 _ = (yoneda.map ι ≫ ρV.inv) ≫ L.map σ
      rw [Category.comp_id, hσ, Category.assoc]
      rfl
    · change yoneda.map q' ≫ ρZ.inv = (yoneda.map ι ≫ ρV.inv) ≫ L.map (yoneda.map qV)
      rw [Category.assoc, hnat, ← Category.assoc, ← yoneda.map_comp, h2]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
    · change relocalizeChart B W S hW hS h g ≫ 𝟙 _ = ρZ.inv ≫ L.map g
      rw [Category.comp_id]
      rfl
  refine ⟨⟨V, W'.property⟩, σ, qV, IsPullback.of_map L (L.map_injective ?_) hL⟩
  rw [L.map_comp, L.map_comp]
  exact hL.w

end AlgebraicGeometry

end

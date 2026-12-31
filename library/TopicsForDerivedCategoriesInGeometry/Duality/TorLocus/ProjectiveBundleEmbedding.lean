/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.ProjectiveCompletion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SymmetricAlgebraEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpace
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.PerfectSource
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOverABase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectColimit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.KFlatTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.EssentiallyFiniteType
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.Tags.Attribute

/-!
# A quasi-affine scheme over an algebraic space embeds into a projective bundle

A morphism of finite type `α : V ⟶ X` from a quasi-affine scheme to a quasi-compact and
quasi-separated algebraic space factors through an immersion into the projective bundle `𝐏(ℰ)` of a
quasi-coherent module `ℰ` of finite presentation.

## Main results

* `DCAG.Duality.exists_isImmersion_projectiveBundle`: the factorization.

## References

* [Nee23, Lemma 6.9]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 6.9.**  Let `α : V ⟶ X` be a morphism of finite type from a quasi-affine scheme of the
site to a quasi-compact and quasi-separated algebraic space.  Then `α` factors as an immersion
`V ⟶ 𝐏(ℰ)` followed by the projection `𝐏(ℰ) ⟶ X`, for a quasi-coherent module `ℰ` of finite
presentation.

Source statement: Let `α : V ⟶ X` be a finite-type morphism of quasi-compact, quasi-separated
stacks.  Assume `V` is a quasi-affine scheme and `X` has quasi-affine diagonal.  Then the map
`α : V ⟶ X` factors as $V \xrightarrow{\beta} \mathbf{P}(S) \xrightarrow{\gamma} X$, with `β` a
locally closed immersion and `S` a finitely presented quasicoherent sheaf on `X`.

Here `X` is an algebraic space, whose diagonal is quasi-affine when `X` is quasi-separated.  The
bundle `𝐏(ℰ)` is AxiomMath's relative Proj of `Sym(ℰ)`, and `hb` is the condition of size under
which it is a space over the site; it holds for every module of finite presentation. -/
@[paper Nee23 "6.9"]
theorem exists_isImmersion_projectiveBundle
    {X : AlgebraicSpaces B S hS} (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) (T : BigFppfOver B S hS)
    [Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj T)] (α : representedSpace T ⟶ X)
    (hα : IsFiniteType B S hS α.hom) :
    ∃ (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hE : E.IsQuasicoherentOnSite)
      (_ : SheafOfModules.IsFinitePresentationOnSite E) (hb : SymmetricAlgebraBounded X E)
      (β : representedSpace T ⟶ relativeProjSymmetricAlgebra X E hE hb),
      IsImmersion B S hS β.hom ∧ β ≫ projectiveBundleπ X E hE hb = α := by
  have hqa : IsQuasiAffineHom B S hS α.hom :=
    isQuasiAffineHom_of_isQuasiAffine_source X.2 hqc hqs inferInstance α.hom
  -- `V` embeds into `𝐀(𝒢)` for a module `𝒢` of finite presentation, which is open in `𝐏(𝒢 ⊕ 𝒪)`
  obtain ⟨G, hG, hfp, g, hg⟩ := exists_isImmersion_symmetricSpec α hqa hα hqc hqs
  have hE := isFinitePresentationOnSite_addUnit X G hfp
  have hEq : (addUnit X.2 G).IsQuasicoherentOnSite := hE.isQuasicoherentOnSite
  have hb := symmetricAlgebraBounded_of_isFinitePresentationOnSite X (addUnit X.2 G) hEq hE
  have hA := sectionsBelowCutoff_symmetricAlgebraSheaf B S hS X G hG hfp
  refine ⟨addUnit X.2 G, hEq, hE, hb, g.left ≫ toCompletion G hG hA hEq hb, ?_, ?_⟩
  · exact isImmersion_comp B S hS _ _ hg
      (isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_toCompletion G hG hA hEq hb))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (g.left ≫ ·) (toCompletion_comp G hG hA hEq hb)).trans (Over.w g))

end DCAG.Duality

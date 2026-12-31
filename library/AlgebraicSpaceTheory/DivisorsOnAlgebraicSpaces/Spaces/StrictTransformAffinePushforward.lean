/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformAffinePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPushforwardAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformExceptionalPreimage
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceEtaleRestriction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsPushforwardIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineChartDiagramSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffinePushforwardQuasicoherentExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeChartIdentification
public import Preliminaries.ModulesOnSites.LocallyBijectiveCovering
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# Strict transforms and direct images along an affine morphism

Let `b : A' ⟶ A` be the blowup of an algebraic space in a closed subspace and `g : X ⟶ Y` an affine
morphism over `A` with base change `g'`.  The direct image under `g'` of the strict transform of a
quasi-coherent module `F` is the strict transform of `g_*F` (Stacks 0866).

## Main results

* `AlgebraicGeometry.Space.exists_modulePushforward_strictTransformSheaf_iso`: the isomorphism,
  compatible with the quotient maps.

## References

* [Stacks Project, Tag 0866](https://stacks.math.columbia.edu/tag/0866)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
* [Stacks Project, Tag 085B](https://stacks.math.columbia.edu/tag/085B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A X Y A' : AlgebraicSpaces B S hS} (g : X ⟶ Y) (f : Y ⟶ A) (b : A' ⟶ A)

/-- **Stacks 0866.**  Let `b : A' ⟶ A` be the blowup of `A` in `Z`, let `g : X ⟶ Y` be an affine
morphism over `A` with base change `g'`, and let `F` be a quasi-coherent module on `X`.  Then `g'_*`
of the strict transform of `F` is the strict transform of `g_*F`, compatibly with the quotient maps
and the base change isomorphism. -/
@[stacks 0866]
theorem exists_modulePushforward_strictTransformSheaf_iso
    (Z : ClosedSubspaces B S hS A.1)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (hb : IsBlowupAlong B S hS Z b) (hg : IsAffineHom B S hS g.hom) :
    ∃ (α : (modulePushforward B S hS (strictTransformPullbackMap B S hS g f b)).obj
              ((modulePullback B S hS
                (strictTransformPullbackToSource B S hS (g ≫ f) b)).obj F) ≅
            (modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj
              ((modulePushforward B S hS g).obj F))
        (e : (modulePushforward B S hS (strictTransformPullbackMap B S hS g f b)).obj
              (strictTransformSheaf B S hS (g ≫ f) b (Z.1.preimage b.hom) F) ≅
            strictTransformSheaf B S hS f b (Z.1.preimage b.hom)
              ((modulePushforward B S hS g).obj F)),
      (modulePushforward B S hS (strictTransformPullbackMap B S hS g f b)).map
            (strictTransformSheafQuotient B S hS (g ≫ f) b (Z.1.preimage b.hom) F) ≫ e.hom =
        α.hom ≫ strictTransformSheafQuotient B S hS f b (Z.1.preimage b.hom)
          ((modulePushforward B S hS g).obj F) := by
  have hg' : IsAffineHom B S hS (strictTransformPullbackMap B S hS g f b).hom :=
    IsAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS
        (isPullback_strictTransformPullbackMap B S hS g f b)) hg
  obtain ⟨α⟩ := nonempty_iso_modulePushforward_modulePullback_of_isAffineHom
    (isPullback_strictTransformPullbackMap B S hS g f b) hg F hF
  have hE : IsClosedSubspace B S hS (Z.1.preimage b.hom) :=
    isClosedSubspace_preimage B S hS b.hom Z.1 A.2 A'.2 Z.2
  obtain ⟨β, hβ⟩ := exists_iso_modulePushforward_supportedSectionsSubmodule_of_eq_preimage B S hS
    (strictTransformPullbackMap B S hS g f b)
    (exceptionalPreimageSet B S hS f b (Z.1.preimage b.hom))
    (isClosed_exceptionalPreimageSet B S hS f b (Z.1.preimage b.hom) hE)
    (exceptionalPreimageSet B S hS (g ≫ f) b (Z.1.preimage b.hom))
    (exceptionalPreimageSet_comp_eq_preimage B S hS g f b (Z.1.preimage b.hom)) _ _ α
  have hP := isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
    (strictTransformPullbackToSource B S hS (g ≫ f) b) F hF
  have hlp := isLocallyPrincipal_definingIdealSheaf_of_isEffectiveCartierDivisor B S hS A' _
    hb.isPullbackDefined
  have hK := isQuasicoherentOnSite_supportedSections_exceptionalPreimage B S hS (g ≫ f) b
    (Z.1.preimage b.hom) _ hlp _ hP
  have := preservesCokernel_submoduleι_modulePushforward_of_isAffineHom B S hS
    (strictTransformPullbackMap B S hS g f b) hg' _ hP _ hK
  refine ⟨α, PreservesCokernel.iso _ _ ≪≫ cokernel.mapIso _ _ β α hβ, ?_⟩
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t ↦ t ≫ (cokernel.mapIso _ _ β α hβ).hom)
    (PreservesCokernel.π_iso_hom _ _)) ?_
  exact cokernel.π_desc _ _ _

end AlgebraicGeometry.Space

end

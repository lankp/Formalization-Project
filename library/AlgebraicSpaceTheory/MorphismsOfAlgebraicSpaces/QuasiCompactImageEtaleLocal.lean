/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactImageEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealEtaleLocal
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.Tags.StacksAttribute

/-!
# The scheme-theoretic image is étale local on the target

Forming the scheme-theoretic image of a quasi-compact morphism of algebraic spaces commutes with
étale base change of the target.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section EtaleLocal

variable {X Y V : AlgebraicSpaces B S hS}

/-- Let `g : V ⟶ Y` be étale and `Z` a closed subspace of `Y`. The ideal of `g⁻¹(Z)` on an étale
chart `W` of `V` is the ideal of `Z` on the chart `W ⟶ V ⟶ Y` of `Y`. -/
theorem definingIdealAt_preimage_eq_definingIdealAt_smallEtalePostcomp
    (g : V ⟶ Y) (hg : IsEtale B S hS g.hom) (Z : ClosedSubspaces B S hS Y.1)
    (W : SmallEtale B S hS V.1) :
    definingIdealAt B S hS Y Z (op ((smallEtalePostcomp B S hS g hg).obj W)) =
      definingIdealAt B S hS V (⟨Z.1.preimage g.hom,
        isClosedSubspace_preimage B S hS g.hom Z.1 Y.2 V.2 Z.2⟩ :
        ClosedSubspaces B S hS V.1) (op W) :=
  (definingIdealAt_eq_ker B S hS Y Z ((smallEtalePostcomp B S hS g hg).obj W)).trans
    (definingIdealAt_preimage B S hS g Z W).symm

/-- The scheme-theoretic image of a *quasi-compact* morphism
`f : X ⟶ Y` of algebraic spaces over `S` commutes with étale base change of the target: for
`g : V ⟶ Y` étale, the scheme-theoretic image of `X ×_Y V ⟶ V` is the inverse image along `g` of
the scheme-theoretic image of `f`. -/
@[stacks 082Z "part (3): compatibility with étale localization of the target"]
theorem schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact
    (f : X ⟶ Y) (g : V ⟶ Y) (hf : IsQuasiCompact B S hS f.hom)
    (hg : IsEtale B S hS g.hom) :
    schemeTheoreticImageSubfunctor B S hS (pullback.snd f.hom g.hom) =
      (schemeTheoreticImageSubfunctor B S hS f.hom).preimage g.hom := by
  have hf' : IsQuasiCompact B S hS (pullback.snd f.hom g.hom) :=
    isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback f.hom g.hom) hf
  have hpt : ∀ W : (SmallEtale B S hS V.1)ᵒᵖ,
      definingIdealAt B S hS V (⟨schemeTheoreticImageSubfunctor B S hS
            (pullback.snd f.hom g.hom),
          isClosedSubspace_schemeTheoreticImageSubfunctor B S hS
            (pullback.snd f.hom g.hom) V.2⟩ : ClosedSubspaces B S hS V.1) W =
        definingIdealAt B S hS V (⟨(schemeTheoreticImageSubfunctor B S hS f.hom).preimage g.hom,
          isClosedSubspace_preimage B S hS g.hom _ Y.2 V.2
            (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f.hom Y.2)⟩ :
          ClosedSubspaces B S hS V.1) W := fun W ↦
    (congrArg (fun N : (SheafOfModules.unit (structureRingSheaf B S hS V)).Submodule ↦ N.obj W)
          (definingIdealSheaf_schemeTheoreticImage_eq_kernelIdealSheaf B S hS
            (ObjectProperty.homMk (pullback.snd f.hom g.hom) :
              AlgebraicSpaces.fiberProduct B S hS f g ⟶ V) hf')).trans
      ((kernelIdealSheaf_fibreProduct_obj B S hS f g hg W.unop).trans
        ((congrArg (fun N : (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule ↦
              N.obj (op ((smallEtalePostcomp B S hS g hg).obj W.unop)))
            (definingIdealSheaf_schemeTheoreticImage_eq_kernelIdealSheaf B S hS f hf).symm).trans
          (definingIdealAt_preimage_eq_definingIdealAt_smallEtalePostcomp B S hS g hg
            (schemeTheoreticImage B S hS f.hom Y.2) W.unop)))
  exact congrArg Subtype.val (definingIdealSheaf_injective B S hS V
    (le_antisymm (fun W ↦ (hpt W).le) fun W ↦ (hpt W).ge))

/-- For morphisms of presheaves on the big fppf category over `S`
carrying algebraicity hypotheses: the scheme-theoretic image of a quasi-compact morphism
commutes with étale base change of the target. -/
theorem schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact'
    {X Y V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : V ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hV : IsAlgebraicSpace B S hS V) (hf : IsQuasiCompact B S hS f)
    (hg : IsEtale B S hS g) :
    schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) =
      (schemeTheoreticImageSubfunctor B S hS f).preimage g :=
  schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact B S hS
    (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
    (ObjectProperty.homMk g : (⟨V, hV⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) hf hg

end EtaleLocal

end AlgebraicGeometry.Space

end

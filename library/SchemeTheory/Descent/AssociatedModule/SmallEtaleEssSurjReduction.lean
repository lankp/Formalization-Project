/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleEssSurjReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssentialImage
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFullyFaithful

/-!
# Essential surjectivity of `𝓕 ↦ 𝓕^a` on the small étale site, over its globalization step

This file reduces essential surjectivity of `𝓕 ↦ 𝓕^a` on the small étale site of a scheme `S`,
`AlgebraicGeometry.SmallEtale.QuasicoherentIsEssImageAssociatedModule`, to the *globalization*
step of the proof of Stacks 03DX (2) at `τ = étale`: a module on `S_étale` which has a global
presentation on each member of **some** covering family of the final object is an `𝓕^a`. The two
are equivalent, `AlgebraicGeometry.SmallEtale.essImageAssociatedModuleGlue_iff`.

Essential surjectivity itself is proved with no hypothesis, from the counit of the
associated-module adjunction, as
`AlgebraicGeometry.SmallEtale.quasicoherentIsEssImageAssociatedModule`; so
`AlgebraicGeometry.SmallEtale.EssImageAssociatedModuleGlue` holds as well.

The small étale site is essentially small, so a global presentation on it is a
`SheafOfModules.Presentation`, and a module with a global presentation on all of `S_étale` is an
`𝓕^a` with no hypothesis. Every object of the small étale site is étale over `S`, so a covering
family of the final object is an étale, hence fpqc, covering family of `S` itself.

## Main results

* `AlgebraicGeometry.SmallEtale.exists_isQuasicoherent_iso_associatedModule_of_presentation`,
  `AlgebraicGeometry.SmallEtale.essImage_associatedModule_of_presentation` and
  `AlgebraicGeometry.SmallEtale.essImage_associatedModule_of_hasGlobalPresentation`: **a globally
  presented module on `S_étale` is the associated module of a quasi-coherent `𝒪_S`-module**, with
  no hypothesis.
* `AlgebraicGeometry.SmallEtale.hasSheafify_smallEtale`: abelian presheaves on `S_étale` have a
  left exact sheafification.

## Implementation notes

Nothing here carries a `stacks` attribute: the statements about the clause of Stacks 03DX are
conditional on the globalization step, and a hypothesis is part of a citation.

The index type of the covering family lives in `Type (u + 1)`, the universe of the objects of the
small étale site, because that is what Stacks 03DN
(`DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation`) produces.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### A globally presented module on `S_étale` is an associated module -/

/-- Abelian presheaves on the small étale site of `S` have a left exact sheafification, the site
being essentially small. -/
public instance hasSheafify_smallEtale : HasSheafify (topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- **Stacks 03DX (2) at `τ = étale`, essential surjectivity, local step, at a
`SheafOfModules.Presentation`.**  A module on `S_étale` carrying a presentation in Mathlib's sense
is the associated module `𝓕^a` of a quasi-coherent `𝒪_S`-module `𝓕`. -/
public theorem exists_isQuasicoherent_iso_associatedModule_of_presentation
    {G : SheafOfModules.{u} (structureSheaf B S hS)} (P : G.Presentation) :
    ∃ G' : S.Modules, G'.IsQuasicoherent ∧
      Nonempty ((associatedModule B S hS).obj G' ≅ G) :=
  exists_isQuasicoherent_iso_associatedModule_of_cokernelFree B S hS
    ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π)
    (by simp) P.isColimit

end AlgebraicGeometry.SmallEtale

end

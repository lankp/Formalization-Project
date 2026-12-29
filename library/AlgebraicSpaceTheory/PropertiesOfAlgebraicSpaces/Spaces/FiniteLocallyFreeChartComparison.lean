/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen

/-!
# Étale restriction of modules compared with restriction to a slice at a chart

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over a scheme `S` contained in a big
fppf site `B`, and let `V` be an étale chart of `X`.  The slice of the small étale site of `X`
at `V` is equivalent to the slice of the small étale site of `Y` at the composite chart, by the
slice form of Stacks 04M0, and that equivalence matches the two structure sheaves.  Hence a
module on `Y` is finite locally free, respectively of rank `r`, on the slice at the composite
chart exactly when its étale restriction to `X` is on the slice at `V`.

Combined with Stacks 03LX for the structure sheaf this reads the module conjunct of Stacks 03ZV
for the base change `f' : X' ⟶ Y'` of a morphism `f : X ⟶ Y` along an étale `g : Y' ⟶ Y` on the
chart of `Y` obtained from a chart of `Y'` by postcomposition with `g`.

The slice at a chart also carries the modules `Mᵃ` of Stacks 03DU; the file records that the
presheaf of Stacks 03DS defining them is a sheaf, so that the free modules of the slice at an
affine chart are unconditionally of that form.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedSitePostcomp` and
  `AlgebraicGeometry.Space.smallEtaleRingedSitePostcompOverEquivalence` are postcomposition with
  an étale morphism of algebraic spaces and its slice comparison, stated for the projections of
  `AlgebraicGeometry.Space.smallEtaleRingedSite`.

## Implementation notes

The slice comparison `AlgebraicGeometry.Space.SmallEtale.postcompOverEquivalence` and its
continuity and dense-subsite instances are stated for `AlgebraicGeometry.Space.SmallEtale.topology`
over the category `AlgebraicGeometry.Space.SmallEtale`, whereas `AlgebraicGeometry.Space.Modules`
forces the projections of `AlgebraicGeometry.Space.smallEtaleRingedSite`.  Since the latter is a
definition, an object of the site carries two spellings of its ambient category which instance
search does not identify, and `CategoryTheory.Over` of such an object then has no `Category`
instance at reducible transparency.  The comparison is therefore restated here for the
projections, exactly as
`AlgebraicGeometry.Space.smallEtaleRingedSite_isContinuous_smallEtalePostcomp` restates
continuity of postcomposition itself.

The two transport statements are `DCAG.SheafOfModules.isFiniteLocallyFreeOnSite_reindex_iff` and
`AlgebraicGeometry.RingedSite.isFiniteLocallyFreeOfRank_reindex_iff` applied to that equivalence.
No comparison isomorphism intervenes: restriction along postcomposition leaves the underlying
scheme of a chart unchanged, so the transported structure sheaf is the structure sheaf of the
slice of the small étale ringed site of `X` on the nose, and likewise for the transported module.

The sheaf condition of Stacks 03DT is stated in the tree for presheaves of abelian groups and is
consumed, through `AlgebraicGeometry.Space.SmallEtale.sliceAssociatedModule`, in the underlying
types.  The two spellings are bridged by `CategoryTheory.isSheaf_iff_isSheaf_of_type` at the
`Type`-valued presheaf of module homomorphisms out of the structure sheaf, which
`AlgebraicGeometry.quasiCoherentPresheafIsoPresheafHom` identifies with the presheaf of Tag 03DS.

## References

* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03ZV](https://stacks.math.columbia.edu/tag/03ZV)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The slice comparison of Stacks 04M0 on the small étale ringed sites -/

/-- Postcomposition with an étale morphism `f : X ⟶ Y` of algebraic spaces, between the
underlying categories of the small étale ringed sites. -/
noncomputable abbrev smallEtaleRingedSitePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (smallEtaleRingedSite B S hS X.1 X.2).C ⥤ (smallEtaleRingedSite B S hS Y.1 Y.2).C :=
  smallEtalePostcomp B S hS f hf

/-- **Stacks 04M0, slice form.** Postcomposition with an étale morphism `f : X ⟶ Y` of algebraic
spaces is an equivalence from the slice of the small étale ringed site of `X` at a chart `V` onto
the slice of the small étale ringed site of `Y` at the composite chart. -/
noncomputable def smallEtaleRingedSitePostcompOverEquivalence (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    Over V ≌ Over ((smallEtaleRingedSitePostcomp B S hS f hf).obj V) :=
  SmallEtale.postcompOverEquivalence B S hS f hf V

/-- The slice comparison is continuous for the localized topologies of the small étale ringed
sites. -/
instance smallEtaleRingedSite_isContinuous_postcompOverEquivalence_functor (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).functor.IsContinuous
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over V)
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)) :=
  SmallEtale.isContinuous_overPostcomp B S hS f hf V

/-- The inverse of the slice comparison is continuous for the localized topologies of the small
étale ringed sites. -/
instance smallEtaleRingedSite_isContinuous_postcompOverEquivalence_inverse (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).inverse.IsContinuous
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over V) :=
  SmallEtale.isContinuous_postcompOverInverse B S hS f hf V

/-- The slice comparison is an equivalence of sites in the dense-subsite sense, for the localized
topologies of the small étale ringed sites. -/
instance smallEtaleRingedSite_isDenseSubsite_postcompOverEquivalence_inverse (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).inverse.IsDenseSubsite
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over V) :=
  SmallEtale.isDenseSubsite_postcompOverInverse B S hS f hf V

end AlgebraicGeometry.Space

end

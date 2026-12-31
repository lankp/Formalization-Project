/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeSiteComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import SchemeTheory.Divisors.RankLocalGenerators
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank

/-!
# Étale localization of algebraic spaces is an equivalence of sites

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w t

namespace AlgebraicGeometry.RingedSite

open DCAG.SheafOfModules

/-- The ringed site `(C', J')` with the direct image of the structure sheaf of `X` along an
equivalence `C' ≌ X.C`. -/
abbrev reindex (X : RingedSite.{u, v, w}) {C' : Type u} [Category.{v} C']
    (J' : GrothendieckTopology C') (e : C' ≌ X.C) [e.functor.IsContinuous J' X.J] :
    RingedSite.{u, v, w} where
  C := C'
  J := J'
  O := (e.functor.sheafPushforwardContinuous CommRingCat.{w} J' X.J).obj X.O

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be an étale morphism of algebraic spaces and `V` étale over `X`. The functor
from the étale `Y`-schemes over `V` to the étale `X`-schemes over `V` is cocontinuous. -/
theorem isCocontinuous_postcompOverInverse (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS X.1) :
    (postcompOverEquivalence B S hS f hf V).inverse.IsCocontinuous
      ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      ((topology B S hS X.1).over V) :=
  ((postcompOverEquivalence B S hS f hf V).symm.toAdjunction.isCocontinuous_iff_coverPreserving
    ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
    ((topology B S hS X.1).over V)).2 (coverPreserving_overPostcomp B S hS f hf V)

/-- The functor from the étale `Y`-schemes over `V` to the étale `X`-schemes over `V` is a dense
subsite. -/
instance isDenseSubsite_postcompOverInverse (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (V : SmallEtale B S hS X.1) :
    (postcompOverEquivalence B S hS f hf V).inverse.IsDenseSubsite
      ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
      ((topology B S hS X.1).over V) :=
  have _ := isCocontinuous_overPostcomp B S hS f hf V
  have _ := isCocontinuous_postcompOverInverse B S hS f hf V
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous
    ((topology B S hS X.1).over V)
    ((topology B S hS Y.1).over ((smallEtalePostcomp B S hS f hf).obj V))
    (postcompOverEquivalence B S hS f hf V)

end AlgebraicGeometry.Space.SmallEtale

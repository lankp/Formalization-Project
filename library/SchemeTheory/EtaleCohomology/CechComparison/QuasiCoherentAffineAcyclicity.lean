/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/QuasiCoherentAffineAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnTheSmallEtaleSite
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleStandardCoverings
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import SchemeTheory.LimitsOfSchemes.Descending.InfiniteProducts
public import SchemeTheory.TopologiesOnSchemes.BigSites.StandardCoveringSieves
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.SitesAndSheaves.Continuous.CoveringPullbacks
public import SchemeTheory.Descent.Topologies.CechVanishingStandardCovering
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOnSites.Cech.VanishingAlongAFunctor
public import Preliminaries.CohomologyOnSites.DerivedSections.RightDerivedSectionsEssentiallySmall

/-!
# The associated module of a quasi-coherent module is acyclic on affine objects

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module, and let `Fᵃ` be the associated
module of [Stacks, Tag 03DU].  This file proves that the higher cohomology of `Fᵃ` vanishes on
every object with affine total space, both on a localized big `τ`-site of `S` and on the small
étale site of `S`.

Both statements are one application of the Čech-vanishing criterion of [Stacks, Tag 03F9] in
the form transferred along a functor of sites,
`DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_functor`
respectively its `_of_enoughInjectives` sibling.  Every hypothesis of that criterion is
already available: the standard coverings of an affine object are cofinal, their fibre products
exist and are computed in the slice of all schemes, and the Čech cohomology of the image
covering vanishes by
`AlgebraicGeometry.isZero_cechCohomology_succ_quasiCoherentPresheaf`.

## Main results

**No `@[stacks]` attribute is attached.**  [Stacks, Tag 03P2] is a single equality, and neither
statement below is a part of it that the source delimits: both are an intermediate step towards
it.  The theorem is the comparison `H^p(S, ℱ) = H^p_τ(S, Fᵃ)`, whose proof is this
affine vanishing — in which both sides are zero, the left-hand one by [Stacks, Tag 01XD] — fed
into the Leray collapse along `ε : 𝒞 ⟶ S_Zar`.  That collapse is
`DCAG.Cohomology.BiggerSite.sheafCohomologyPushforwardIso`, and its hypothesis is the
vanishing of the higher direct images `R^q ε_* Fᵃ`.  That vanishing *does* follow from the
statements below, by
`isZero_rightDerived_pushforward_of_sheafCohomology_cover` in the namespace
`DCAG.Cohomology.HigherDirectImageOnACover`, once every object of the small Zariski
site of `S` has a covering family whose members go to affine objects of `𝒞`.  That covering
family is the affine opens below an open of `S`, which the functor from the opens of `S` into
`𝒞` carries to objects of `AlgebraicGeometry.overAffineObjects` respectively
`AlgebraicGeometry.smallEtaleAffineObjects`
(`AlgebraicGeometry.mem_overAffineObjects_opensBelowToOver` and its small étale counterpart),
and the identification `ε_* Fᵃ ≅ ℱ` the collapse compares against is
`AlgebraicGeometry.bigOverSectionsUnitIso` respectively
`AlgebraicGeometry.smallEtaleSectionsUnitIso`.  So the comparison itself is proved, in
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.BigSiteQuasiCoherentCohomology`
and `...CechComparison.SmallEtaleQuasiCoherentCohomology`, which are where the attributes of
[Stacks, Tag 03P2] and [Stacks, Tag 03DW] sit.

## Implementation notes

The topology on the slice of all schemes over `S` is taken to be the localization of the fpqc
topology in both cases.  Only two things are asked of it — that `Fᵃ` be a sheaf for it and that
the presenting functor be continuous into it — and both are available at the fpqc topology
uniformly, by `DCAG.EtaleCohomology.isSheaf_associatedPresheaf_of_le` at `le_rfl` and by
`AlgebraicGeometry.isContinuous_overToSlice_fpqc` respectively
`AlgebraicGeometry.Scheme.Etale.forget_isContinuous_fpqcOver`.  The pushforward along the
presenting functor is restriction, so the sheaf whose cohomology is computed does not depend on
that choice.

`CategoryTheory.Sheaf.H'` carries its `Ext` universe as a parameter, and the small étale
statement needs it to be the morphism universe `u` of the site, as the big-site statement
already has it: that is the universe at which
`DCAG.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections` — hence the
`Sheaf.H'` form of `isZero_rightDerived_pushforward_of_sheafCohomology_cover`, in the namespace
`DCAG.Cohomology.HigherDirectImageOnACover` — is available.  Instance search picks `u + 1`
instead, because
`AlgebraicGeometry.hasExt_sheaf_smallEtaleTopology` is declared after
`CategoryTheory.IsGrothendieckAbelian.hasExt`, which also applies, the abelian sheaves on that
site being Grothendieck abelian at `u`.  The criterion resolves its own `HasExt` binder by
instance search before unifying with the expected type, so writing `Sheaf.H'.{u}` in the
statement does not fix it; the priority is flipped locally instead, at that one declaration.

That flip is a workaround for an instance-priority accident between two available instances, not
a mathematical constraint.  The principled remedy is a version of
`sheafCohomologyIsoRightDerivedSections` with its `Ext` universe free rather than pinned to the
morphism universe of the site; that would make the flip unnecessary and would additionally allow
the `HasExt`-free
`DCAG.Cohomology.HigherDirectImageOnACover.isZero_rightDerived_pushforward_of_cover` to be
used here.

The small étale site uses the `_of_enoughInjectives` form of the criterion, not the plain
`DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_functor`: the category of
all schemes étale over `S` is **not** essentially small at the morphism universe of the site,
since `∐ i : I, S` is étale over `S` for every index type `I`.  The four homological inputs
the plain form derives from essential smallness are instead instances of
`StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleAbelianSheaves.lean`.

## References

* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
* [Stacks Project, Tag 03F9](https://stacks.math.columbia.edu/tag/03F9)
* [Stacks Project, Tag 03OZ](https://stacks.math.columbia.edu/tag/03OZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.CechSite
open scoped AlgebraicGeometry

universe u

-- The localized big sites are essentially small, so these two supply the homological inputs of
-- the Čech-vanishing criterion there.  They are not global instances, and `CategoryTheory.Sheaf.H'`
-- is defined through `Ext`, so without them the *statements* below do not even elaborate.
attribute [local instance] DCAG.Cohomology.FreeYonedaUnivLE.enoughInjectives_essentiallySmallSite
  DCAG.Cohomology.FreeYonedaUnivLE.hasExt_essentiallySmallSite

namespace AlgebraicGeometry

variable (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]

/-- `Fᵃ` as a sheaf on the localization at `S` of the fpqc topology on all schemes.  This is
the sheaf the two acyclicity statements below restrict along the presenting functor of their
site. -/
public def fpqcOverAssociatedSheaf : Sheaf (Scheme.fpqcTopology.{u}.over S) AddCommGrpCat.{u} :=
  ⟨quasiCoherentPresheafFunctor S F,
    DCAG.EtaleCohomology.isSheaf_associatedPresheaf_of_le S F le_rfl⟩

end AlgebraicGeometry

end

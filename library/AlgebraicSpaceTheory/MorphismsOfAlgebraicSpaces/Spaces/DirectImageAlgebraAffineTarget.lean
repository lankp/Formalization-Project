/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraAffineTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpaceGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.QuasicoherentCoprod
public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Unit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestrictionExact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.ModulesOnSites.MixedUniverseTensor
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.DirectImageRestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfModulesRestrictScalarsCongr
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFree
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherentUnconditional
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.ModulesOnSites.Colimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesProperties
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianImpliesQuasicoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsExactness
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffinePushforward
public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnitValue
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposUnitStructureMap
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageIsoComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback

/-!
# The first assertion of Stacks 08AI for an affine morphism to an affine scheme

Let `f : Y ⟶ schemeSpace V` be an affine morphism of algebraic spaces over a scheme `S`
contained in a big fppf site `B`, whose target is the algebraic space represented by an object
`V` of the site with **affine** underlying scheme, and let `𝒜 = f_*𝒪_Y`.  The first assertion of
Stacks 08AI — direct image is an equivalence from the quasi-coherent `𝒪_Y`-modules onto the
quasi-coherent `𝒜`-modules — is proved here for that `f`:
`AlgebraicGeometry.Space.affineDirectImageEquivalence_of_affineSchemeTarget`.

`AlgebraicGeometry.Space.affineDirectImageEquivalence_of_schemeTarget_of_presentations` already
reduced the assertion, for an affine morphism with representable target, to two hypotheses: that
every quasi-coherent `𝒜`-module and every quasi-coherent `𝒪_Y`-module admits a
`SheafOfModules.Presentation`, that is, is the cokernel of a map of free modules *globally* and
not merely on a covering.  This file discharges both, and that is where affineness of `V` enters.

## Implementation notes

### Why the target is a representable space with affine underlying scheme

Two separate restrictions are in force.

*The target is representable* because the only colimit input this tree has for direct image along
an affine morphism of algebraic spaces is
`AlgebraicGeometry.Space.preservesColimit_moduleDirectImage_of_schemeTarget`, which asks for it;
preservation of a colimit is not a local property of the base, so no chartwise glueing removes
that hypothesis.

*The underlying scheme of the target is affine* because the two discharged hypotheses are **false
without it**, not because a proof is missing.  A quasi-coherent module on a non-affine base need
not be globally a cokernel of free modules: on the projective line over a field, `𝒪(-1)` has no
global sections at all, so it is not even a quotient of a free module, while it is quasi-coherent
and is its own direct image along the identity.  So this is the largest case the shape of
`...affineDirectImageEquivalence_of_schemeTarget_of_presentations` can cover, and it is exactly
the case the chartwise reduction
`AlgebraicGeometry.Space.affineDirectImageEquivalence_of_isIso_over_affineCharts` consumes: that
reduction tests the unit and the counit on the slice at one **affine** étale chart of the target
at a time, and an étale chart of an algebraic space is representable by construction.

`AlgebraicGeometry.Space.isTerminal_isoChart` and
`AlgebraicGeometry.Space.hasGlobalPresentation_of_over_isTerminal` are between them the bridge
from `AlgebraicGeometry.Space.hasGlobalPresentation_over_affine_chart_directImageAlgebra` to a
`SheafOfModules.Presentation`.

### The two discharges run over different categories

The `𝒜`-module hypothesis and the `𝒪_Y`-module hypothesis are over different sites and different
sheaves of rings, so they are discharged by different routes, sharing only the descent along a
terminal object.

Over `𝒜`, on the small étale site of `schemeSpace V`, the terminal object is the identity chart
`AlgebraicGeometry.Space.idChart` and the global presentation on the slice at it is
`AlgebraicGeometry.Space.hasGlobalPresentation_over_affine_chart_directImageAlgebra`, which is
stated for an arbitrary affine chart and needs nothing beyond affineness of `f`.

Over `𝒪_Y` the site is the small étale site of `Y`, which is not given as representable; what
makes it so is that `Y` is affine over an affine scheme, so
`AlgebraicGeometry.Space.exists_representing_over_of_isAffineHom` — relative Tag 03JH at
Mathlib's `AlgebraicGeometry.IsAffineHom` — represents it by an object `W` of the site whose
projection to `V` is an affine morphism of schemes, hence with `W` affine by
`AlgebraicGeometry.isAffine_of_isAffineHom`.  The representing isomorphism is only an
isomorphism, not an equality, so the terminal object of the small étale site of `Y` is the
isomorphism read as a chart rather than an identity chart; that is the one place
`AlgebraicGeometry.Space.isTerminal_isoChart` is needed in the generality in which it is stated.
The global presentation on the slice there is Stacks 03DX for the small étale ringed site,
`AlgebraicGeometry.Space.hasGlobalPresentation_over_of_isAffine`.

### The descent along a terminal object

`AlgebraicGeometry.Space.hasGlobalPresentation_of_over_isTerminal` is the transport
`DCAG.SheafOfModules.hasGlobalPresentation_map` along the pushforward of modules under the
inverse of `CategoryTheory.Over.equivalenceOfIsTerminal`, which is an equivalence of sites — a
dense subsite in both directions by
`CategoryTheory.GrothendieckTopology.isDenseSubsite_overForget` — carrying the sheaf of rings
`R.over T` back to `R` and the restricted module back to the module, both on the nose; so the
structure map of the transport is the identity and no comparison isomorphism has to be built.
The transport is `DCAG.SheafOfModules.reindexEquivalence`, which is also where the colimit
preservation that moves the presentation comes from: its functor is a left adjoint.  The
statement is for the small étale site of a presheaf
rather than for an arbitrary site only because the universes then agree without a `max`: the
objects of the site and of its slices both lie in `Type (u + 1)`, which is what
`...hasGlobalPresentation_map` asks of the two sites it compares.

## References

* [Stacks Project, Tag 08AI](https://stacks.math.columbia.edu/tag/08AI)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03D4](https://stacks.math.columbia.edu/tag/03D4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The chart given by an isomorphism with a representable presheaf -/

section IsoChart

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T : BigFppfOver B S hS}

/-- **An isomorphism from a representable presheaf, read as an object of the small étale site.**
An isomorphism of presheaves is an étale chart by
`AlgebraicGeometry.Space.presheaf_etale_of_iso`, so an isomorphism `yoneda.obj T ≅ F` is an
étale chart of `F` with underlying object `T`. -/
def isoChart (e : yoneda.obj T ≅ F) : SmallEtale B S hS F :=
  ⟨CostructuredArrow.mk e.hom, presheaf_etale_of_iso B S hS e⟩

end IsoChart

end AlgebraicGeometry.Space

end

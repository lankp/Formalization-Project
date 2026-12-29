/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleQuasicoherentTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.SmallEtaleQuasicoherentClosure
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleQuasicoherentAbelian
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleAbelian

/-!
# Transporting the closure properties of quasi-coherent modules to the small étale site

Stacks 0GNB lists six closure properties of `QCoh(S_étale, 𝒪)`, and proves all six by
transporting the corresponding property of `QCoh(𝒪_S)` along the equivalence of Stacks 03DX (2).
**This file carries out that transport for clauses (1), (2), (3) and two of the three cases of
clause (4).**

The transport is run through the counit of the associated-module adjunction rather than through
the equivalence of categories, which avoids lifting a diagram into a full subcategory.  Write
`ε_*` for `AlgebraicGeometry.SmallEtale.restrictModule`, the right adjoint of `𝓕 ↦ 𝓕^a`.  For a
quasi-coherent `𝒢` on
`S_étale` the restriction `ε_*𝒢` is a quasi-coherent `𝒪_S`-module
(`AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule`) and the counit
`(ε_*𝒢)^a ⟶ 𝒢` is an isomorphism
(`AlgebraicGeometry.SmallEtale.isIso_counit`), both with no hypothesis.  So every diagram of
quasi-coherent modules on `S_étale` is canonically and naturally isomorphic to the image under
`𝓕 ↦ 𝓕^a` of a diagram of quasi-coherent `𝒪_S`-modules; `𝓕 ↦ 𝓕^a` is a left adjoint, hence
preserves colimits (Stacks 06VE (2), (3)), and it is left exact (Stacks 06VE (5)), so colimits
and kernels of the first diagram are the images of those of the second, which are quasi-coherent
by Schemes, Section 01LA.  Stacks 03DV (2) carries them back.

## Main results

* `AlgebraicGeometry.SmallEtale.counitIso`: the counit `(ε_*𝒢)^a ≅ 𝒢` at a quasi-coherent `𝒢`,
  with no hypothesis.

## Implementation notes

The index universe of the colimits is the universe `u` of the scheme, as in
`AlgebraicGeometry.SmallEtale.preservesColimitsOfSize_associatedModuleQcoh`, which states
Stacks 06VE (3) at the same size.  A direct sum is the special case of a discrete shape and a
cokernel the special case of a parallel pair, so clauses (1) and the cokernel half of (3) are
instances of the colimit statement, stated separately because the source states them separately
and because their shapes live in different universes.

The third case of clause (4) — an extension of two quasi-coherent modules is quasi-coherent — is
**not proved** here.  The source derives it not from clause (3) but from Stacks 06VE (10), which
asserts that a module sitting in a short exact sequence between two associated modules is itself
an associated module.  What is here is the reduction to it,
`isQuasicoherentOnSite_shortExact_X₂_of_essImageExtension`, carrying it as a hypothesis, together
with the equivalence that shows the two statements coincide on this site.

That hypothesis is **no longer missing**: 06VE (10) at `τ = étale` is
`AlgebraicGeometry.SmallEtale.essImage_X₂_of_shortExact` and the third case of 0GNB (4) itself is
`AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_shortExact_X₂`, both in
`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRestrictionRightExact.lean`,
which also supplies the `ObjectProperty.IsClosedUnderExtensions` instance for
`SheafOfModules.isQuasicoherentOnSite (structureSheaf B S hS)` unconditionally.  The two
statements in *this* file keep their hypothesis and keep carrying no attribute.

Clauses (5) and (6) are also not here.  (5) is
`AlgebraicGeometry.SmallEtale.tensorSheaf_isQuasicoherentOnSite`
(`StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleQuasicoherentTensor`).  (6) is
`AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_internalHomSheaf`
(`StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleInternalHomFinitePresentation`), at the
source hypothesis the clause states — finite presentation in the sense of Stacks 03DL (7) — and
with no hypothesis of its own.  So all six clauses of the tag are theorems.

## References

* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The counit at a quasi-coherent module -/

/-- **The counit of the associated-module adjunction of `S_étale` is an isomorphism at every
quasi-coherent module, with no hypothesis.**  Its second hypothesis in
`AlgebraicGeometry.SmallEtale.isIso_counit` is discharged by
`AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule`. -/
public theorem isIso_counit' (G : SheafOfModules.{u} (structureSheaf B S hS))
    (hG : G.IsQuasicoherentOnSite) :
    IsIso ((associatedModuleAdjunction B S hS).counit.app G) :=
  isIso_counit B S hS G hG (isQuasicoherent_restrictModule B S hS G hG)

/-- A quasi-coherent module on `S_étale` is the associated module of its own restriction to the
small Zariski site of `S`, by the counit. -/
public noncomputable def counitIso (G : SheafOfModules.{u} (structureSheaf B S hS))
    (hG : G.IsQuasicoherentOnSite) :
    (associatedModule B S hS).obj ((restrictModule B S hS).obj G) ≅ G :=
  haveI := isIso_counit' B S hS G hG
  asIso ((associatedModuleAdjunction B S hS).counit.app G)

/-- The forward map of `counitIso` is the counit of the associated-module adjunction at `G`. -/
@[simp]
public theorem counitIso_hom (G : SheafOfModules.{u} (structureSheaf B S hS))
    (hG : G.IsQuasicoherentOnSite) :
    (counitIso B S hS G hG).hom = (associatedModuleAdjunction B S hS).counit.app G :=
  rfl

end AlgebraicGeometry.SmallEtale

end

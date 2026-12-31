/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/InverseImageStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.MorphismsOfSchemes.Affine.Over

/-!
# The inverse-image structure sheaf of a morphism of schemes

Let `f : X ⟶ Y` be a morphism of schemes.  The inverse image `f⁻¹𝒪_Y` of the structure sheaf of
the target is a sheaf of commutative rings on `X`, and the Zariski site of `X` carrying it is a
ringed site `(X, f⁻¹𝒪_Y)`.  Forgetting commutativity gives the sheaf of rings over which sheaves
of `f⁻¹𝒪_Y`-modules are indexed, and the structure map of `f` becomes a homomorphism
`f⁻¹𝒪_Y ⟶ 𝒪_X` of sheaves of rings.

This is the ring sheaf through which a *relative* condition on an `𝒪_X`-module is expressed: an
`𝒪_X`-module read as an `f⁻¹𝒪_Y`-module.  Relative pseudo-coherence, relative perfectness and
relative Tor dimension are conditions of this kind.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.inverseImageStructureSheaf` is `f⁻¹𝒪_Y`, a sheaf of commutative
  rings on `X`.
* `AlgebraicGeometry.Scheme.Hom.inverseImageRingCatSheaf` is `f⁻¹𝒪_Y` with commutativity
  forgotten, the sheaf of rings over which sheaves of `f⁻¹𝒪_Y`-modules are taken.

## Implementation notes

`f⁻¹𝒪_Y` is Mathlib's `TopCat.Sheaf.pullback`, the left adjoint of `TopCat.Sheaf.pushforward`,
so the sheaf condition comes for free as the second component of the sheaf object and there is no
sheafification argument here.  It is an `abbrev` rather than a `def` because the structure map
`AlgebraicGeometry.inverseImageStructureMap` is already stated at its unfolded spelling, and the
two are to be interchangeable.

Nothing about the structure map is reconstructed: `AlgebraicGeometry.inverseImageStructureMap` is
the adjunct of `f.c`, and `inverseImageRingCatSheafMap` is its image under `sheafCompose` of the
forgetful functor to rings, which is exactly the shape
`SheafOfModules.restrictScalars` consumes.

The target of `inverseImageRingCatSheafMap` is `AlgebraicGeometry.Scheme.ringCatSheaf`, Mathlib's
sheaf of rings of a scheme, so that the category of `𝒪_X`-modules it restricts from is
`AlgebraicGeometry.Scheme.Modules`.  That spelling and the `ringSheaf` of the Zariski ringed site
of `X` have the same underlying presheaf and a `Prop`-valued sheaf condition, so they agree
however the sheaf condition was produced and no bridge isomorphism is needed; the same
observation is recorded for the other ringed-site structure of the tree as
`DCAG.CategoryTheory.RingedSite.ringSheaf_ofScheme`.

The sheaf of rings is called `inverseImageRingCatSheaf`, after
`AlgebraicGeometry.Scheme.ringCatSheaf`, because the name `inverseImageRingSheaf` is taken in this
namespace: `StacksFrontier/AlgebraicGeometry/AffineDifferentialsIso/DeRhamComplexSections.lean`
declares it as an `abbrev` for the `CommRingCat`-valued `f⁻¹𝒪_Y`, which is the same term as
`inverseImageStructureSheaf` below.  That abbreviation is therefore now redundant, and retiring it
in favour of `inverseImageStructureSheaf` is a separate dedup step, not taken here.

The ringed site uses `AlgebraicGeometry.RingedSite`, in which the objects of the site, its
morphisms and the sections of the structure sheaf have independent universes; for the Zariski
site of a scheme in `Scheme.{u}` all three are `u`.  The companion ringed site carrying `𝒪_X`
itself is `DCAG.AlgebraicGeometry.ReflexiveModules.schemeRingedSite`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image `f⁻¹𝒪_Y` of the structure sheaf of the target of a morphism of schemes
`f : X ⟶ Y`, a sheaf of commutative rings on `X`. -/
abbrev inverseImageStructureSheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj Y.sheaf

end AlgebraicGeometry.Scheme.Hom

end

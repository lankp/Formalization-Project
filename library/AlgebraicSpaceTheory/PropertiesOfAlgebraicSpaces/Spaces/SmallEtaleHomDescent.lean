/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleHomDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections

/-!
# Gluing morphisms of `𝒪_X`-modules from a covering family of étale charts

Let `X` be an algebraic space over a scheme `S` in a big fppf site `B`.  A family of étale charts
covering the final object of the small étale site of `X` is enough to glue morphisms of
`𝒪_X`-modules: a compatible family of morphisms over the charts extends to a unique morphism, and
a compatible family of isomorphisms to an isomorphism.  This is Stacks 03EM, instantiated at the
small étale site.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleStructurePresheaf`: the structure sheaf of the small étale
  site, as a `CommRingCat`-valued presheaf.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 04TT](https://stacks.math.columbia.edu/tag/04TT)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The structure sheaf of the small étale site of `F`, as a `CommRingCat`-valued presheaf. -/
noncomputable abbrev smallEtaleStructurePresheaf : (SmallEtale B S hS F)ᵒᵖ ⥤ CommRingCat.{u} :=
  (structureSheaf B S hS F hF).obj

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/SitesConormalComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Conormal.Stalk
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap
public import Preliminaries.SheavesOfModules.ConormalSheafStalk
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.Tensor
public import Mathlib.Algebra.Homology.Double
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic

/-!
# The ideal sheaf of the closed factor of an immersion

An immersion `i : Z ⟶ X` of schemes is the closed immersion `i.liftCoborder : Z ⟶ i.coborderRange`,
followed by an open immersion.

## Main definitions

* `DCAG.Conormal.Sites.idealSheafLift`: the ideal sheaf of `i.liftCoborder`.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

noncomputable section

namespace DCAG.Conormal.Sites

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

variable [IsImmersion i]

/-- The ideal sheaf of the canonical closed factor `i.liftCoborder` of an immersion: the sheaf
whose module pullback along that factor is the geometric conormal sheaf. -/
abbrev idealSheafLift := DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom

end DCAG.Conormal.Sites

end

end

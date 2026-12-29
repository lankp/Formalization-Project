/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections/TensorRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing

/-!
# Sections of tensor products and their restriction to an open

This file collects the calculations with sections of tensor products of sheaves of modules
used for the sections on the nonvanishing open of a section of an invertible sheaf, and the
comparison of tensor products with restriction to an open subspace of a ringed space.

## Implementation notes

Restricting a tensor product to an open subspace compares sheafification on the ambient
space with sheafification on the site over that open. The comparison is carried out on the
presheaf tensor products, where `DCAG.SheafOfModules.presheafTensorOverIso` identifies the
two parallel constructions of the sectionwise tensor product componentwise, and transported
across the adjunction of the sealed sheafification `DCAG.SheafOfModules.Tensor.sheafification`
by `DCAG.SheafOfModules.tensorRestrictionIso`, whose being an isomorphism is checked by local
bijectivity of the sheafification unit
(`DCAG.SheafOfModules.isIso_of_isLocallyBijective_unit_comp`).

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] _root_.SheafOfModules.forget PresheafOfModules.restrictScalars
  TopCat.Presheaf.IsSheaf TopCat.Sheaf AlgebraicGeometry.SheafedSpace.sheaf

attribute [local instance_reducible] TensorSheafification.structureSheaf

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace DirectSum
open scoped _root_.DCAG.SheafOfModules.TensorProduct

universe u

section AcceptedStatementInstances

-- An imported instance gives a second route to terminal objects; disabling it keeps the
-- terminal object in which the statements below are phrased.
attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

variable (X : Scheme.{u})
  (L F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The structure presheaf of rings of `X`. -/
public abbrev sectionSiteRing := X.toRingedSpace.presheaf
/-- The structure presheaf of rings of `X` is a sheaf. -/
public abbrev sectionSiteSheaf :=
  (structureSheafRing X.toRingedSpace).property

/-! The tensor product is defined by sheafifying the sectionwise tensor product.
Restriction to an open therefore requires a comparison between sheafification on
the ambient space and on the open subspace. -/

end AcceptedStatementInstances

end DCAG.SheafOfModules

end

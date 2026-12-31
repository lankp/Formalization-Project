/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleStructureSheafPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Sheafification on the slices of the small étale site of an algebraic space

Let `F` be an algebraic space over a scheme `S`. Its small étale ringed site
`AlgebraicGeometry.Space.smallEtaleRingedSite` is an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`:
the objects of the site live one universe above the sections of the structure sheaf. The derived
category of modules and the notion of a perfect object, an object that is locally isomorphic to a
strictly perfect complex ([Stacks, Tag 08G5]), need that presheaves of abelian groups sheafify on
every slice of the site; this file provides the instance.

## Main results

* `AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_addCommGrpCat`: presheaves of
  abelian groups with sections in the universe of the schemes sheafify on every slice of the small
  étale ringed site of `F`.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u d

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Presheaves of abelian groups with sections in the universe of the schemes sheafify on every
slice of the small étale ringed site of the algebraic space `F`. -/
instance smallEtaleRingedSite_hasSheafify_over_addCommGrpCat :
    ∀ V : (smallEtaleRingedSite B S hS F hF).C,
      HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{u} := by
  change ∀ V : SmallEtale B S hS F,
    HasSheafify ((SmallEtale.topology B S hS F).over V) AddCommGrpCat.{u}
  infer_instance

end AlgebraicGeometry.Space

end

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
# The structure sheaf of an algebraic space is a perfect object

Let `F` be an algebraic space over a scheme `S`. Its small étale ringed site
`AlgebraicGeometry.Space.smallEtaleRingedSite` is an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`:
the objects of the site live one universe above the sections of the structure sheaf. The structure
sheaf placed in degree zero is a perfect object of `D(𝒪_F)` in the sense of Stacks 08G5.

## Main results

* `AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_addCommGrpCat`: presheaves of
  abelian groups with sections in the universe of the schemes sheafify on every slice of the small
  étale ringed site of `F`.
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

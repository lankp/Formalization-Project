/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.Grp.AB
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite

/-!
# The small étale ringed site of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedSite`: the small étale site of an algebraic space `F`
  over `S` with its structure sheaf.
* `AlgebraicGeometry.Space.Modules`: the sheaves of modules on it.
* `AlgebraicGeometry.Space.QuasicoherentSheaves`: the quasi-coherent ones.

## References

* [Stacks Project, Tag 03G9](https://stacks.math.columbia.edu/tag/03G9)
* [Stacks Project, Tag 04KH](https://stacks.math.columbia.edu/tag/04KH)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The small étale site of the algebraic space `F` with its structure sheaf, as a ringed site. -/
def smallEtaleRingedSite (hF : IsAlgebraicSpace B S hS F) : RingedSite.{u + 1, u, u} where
  C := SmallEtale B S hS F
  J := SmallEtale.topology B S hS F
  O := structureSheaf B S hS F hF

/-- Presheaves of abelian groups on a slice of the small étale ringed site have sheafifications. -/
instance smallEtaleRingedSite_hasWeakSheafify_over (hF : IsAlgebraicSpace B S hS F) :
    ∀ U : (smallEtaleRingedSite B S hS F hF).C,
      HasWeakSheafify ((smallEtaleRingedSite B S hS F hF).J.over U) AddCommGrpCat.{u} := by
  change ∀ U : SmallEtale B S hS F,
    HasWeakSheafify ((SmallEtale.topology B S hS F).over U) AddCommGrpCat.{u}
  infer_instance

/-- The local equivalences of presheaves of abelian groups on a slice of the small étale ringed site
are the locally bijective morphisms. -/
instance smallEtaleRingedSite_wEqualsLocallyBijective_over (hF : IsAlgebraicSpace B S hS F) :
    ∀ U : (smallEtaleRingedSite B S hS F hF).C,
      ((smallEtaleRingedSite B S hS F hF).J.over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  change ∀ U : SmallEtale B S hS F,
    ((SmallEtale.topology B S hS F).over U).WEqualsLocallyBijective AddCommGrpCat.{u}
  infer_instance

/-- The sheaves of modules on the small étale ringed site of the algebraic space `F`.  The universe
of the modules is independent of that of the schemes. -/
noncomputable abbrev Modules (hF : IsAlgebraicSpace B S hS F) := SheafOfModules.{m}
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

/-- The quasi-coherent sheaves on the algebraic space `F`: the quasi-coherent sheaves of modules on
its small étale ringed site. -/
@[stacks 03G9]
noncomputable abbrev QuasicoherentSheaves (hF : IsAlgebraicSpace B S hS F) :=
  (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).FullSubcategory

end AlgebraicGeometry.Space

end

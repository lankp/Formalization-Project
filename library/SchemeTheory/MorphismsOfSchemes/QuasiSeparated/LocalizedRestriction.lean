/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiSeparated/LocalizedRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections

/-!
# Sections of a module over the empty open

* `DCAG.AlgebraicGeometry.QcqsLocalizedRestriction.eq_zero_of_le_bot`: a section of a sheaf of
  modules over an open contained in `⊥` is zero. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.QcqsLocalizedRestriction

variable {X : Scheme.{u}}

/-- A section of a sheaf of modules over an open contained in `⊥` is zero. -/
theorem eq_zero_of_le_bot (M : X.Modules) {V : X.Opens} (hV : V ≤ ⊥)
    (x : Γ(M, V)) : x = 0 :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun i : PEmpty.{u + 1} => i.elim) V (fun i => i.elim) (hV.trans bot_le) x 0
    (fun i => i.elim)

end DCAG.AlgebraicGeometry.QcqsLocalizedRestriction

end

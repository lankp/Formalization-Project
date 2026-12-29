/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiSeparated/LocalizedRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections

/-!
# Restriction maps of a sheaf of modules

Elementary lemmas on the restriction maps of a sheaf of modules on a scheme: that restricting
twice is restricting once, that restricting along `le_rfl` is the identity, and that a section
over an open contained in `⊥` vanishes.

## Main results

* `DCAG.AlgebraicGeometry.QcqsLocalizedRestriction.eq_zero_of_le_bot`: a section over an open
  below `⊥` is zero.

## Implementation notes

In `res_res` and `resRing_res` the inequality `C ≤ A` is an explicit argument, so that the
right-hand side is stated with whichever proof of it is given.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.QcqsLocalizedRestriction

variable {X : Scheme.{u}}

/-- A section of a sheaf of modules over an open contained in `⊥` vanishes: it is determined by
its restrictions to the empty cover. -/
theorem eq_zero_of_le_bot (M : X.Modules) {V : X.Opens} (hV : V ≤ ⊥)
    (x : Γ(M, V)) : x = 0 :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X)
    (fun i : PEmpty.{u + 1} => i.elim) V (fun i => i.elim) (hV.trans bot_le) x 0
    (fun i => i.elim)

end DCAG.AlgebraicGeometry.QcqsLocalizedRestriction

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/Separated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import SchemeTheory.GroupoidSchemes.Subgroups.Separation

/-!
# Group schemes over fields are separated

The underlying scheme of a group scheme over a field is separated.

## Main results

* `AlgebraicGeometry.isSeparated_of_groupScheme_over_field` proves that every group scheme over
  a field is separated as a scheme.

## References

* [Stacks Project, Tag 047L](https://stacks.math.columbia.edu/tag/047L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open MonoidalCategory MonObj

namespace AlgebraicGeometry

universe u

/-- **Stacks Project, Tag 047L.** The underlying scheme of a group scheme over a field is
separated. -/
@[stacks 047L, sga "3 VIB 1.1" "(2), special case", sga "3 VIB 6.2.4", sga "3 VIII 6.5" "partial"]
theorem isSeparated_of_groupScheme_over_field {k : Type u} [Field k]
    (G : Grp (Over (Spec (.of k)))) : G.X.left.IsSeparated := by
  let : GrpObj (Over.mk G.X.hom) :=
    GrpObj.ofIso (show G.X ≅ Over.mk G.X.hom from Over.isoMk (Iso.refl _))
  have : IsSeparated G.X.hom :=
    (isSeparated_iff_isClosedImmersion_one G.X.hom).2 inferInstance
  exact ⟨by
    simpa using
      (show IsSeparated (G.X.hom ≫ terminal.from (Spec (.of k))) from inferInstance)⟩

end AlgebraicGeometry

end

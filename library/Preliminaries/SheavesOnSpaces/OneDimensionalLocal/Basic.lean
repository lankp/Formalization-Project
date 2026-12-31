/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/OneDimensionalLocal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaves of modules with vanishing stalks

## Main results

* `AlgebraicGeometry.isZero_of_forall_isZero_stalk`: a sheaf of modules on a scheme is zero if all
  its stalks are.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u

namespace AlgebraicGeometry

/-- A sheaf of modules on a scheme is zero if all its stalks are zero. -/
theorem isZero_of_forall_isZero_stalk {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ x : X, IsZero (M.presheaf.stalk x)) : IsZero M := by
  let S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
  have hF : IsZero S := by
    rwa [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  let z : M ⟶ 0 := (isZero_zero _).from_ M
  let P := Scheme.Modules.toPresheaf X
  have hz : IsIso (P.map z) :=
    isIso_of_source_target_iso_zero (P.map z)
      ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of X))
        AddCommGrpCat).map_isZero hF).isoZero
      (P.map_isZero (isZero_zero _)).isoZero
  have : IsIso z := (isIso_iff_of_reflects_iso z P).mp hz
  exact (isZero_zero _).of_iso (asIso z)

end AlgebraicGeometry

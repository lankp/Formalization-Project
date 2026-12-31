/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ConormalSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Stalks

/-!
# Stalks of locally surjective morphisms of presheaves of rings

## Main results

* `DCAG.Sites.Conormal.stalkMap_surjective`: a locally surjective morphism of presheaves of
  commutative rings is surjective on stalks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

noncomputable section

namespace DCAG.Sites.Conormal

/-! ### The kernel of the map on stalks -/

section Presheaf

variable {X : TopCat.{u}} {A B : X.Presheaf CommRingCat.{u}} (φ : A ⟶ B) (x : X)

/-! ### The stalk of a locally surjective morphism -/

section LocallySurjective

variable [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) φ]

/-- A locally surjective morphism of presheaves of commutative rings is surjective on stalks. -/
theorem stalkMap_surjective :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ).hom := by
  intro t
  obtain ⟨U, hxU, b, rfl⟩ := B.exists_germ_eq t
  have hcov := Presheaf.IsLocallySurjective.imageSieve_mem
    (J := Opens.grothendieckTopology X) (f := φ) b
  obtain ⟨V, g, hg, hxV⟩ := Exists.imp (fun _ h ↦ h) (hcov x hxU)
  obtain ⟨a, ha⟩ := hg
  refine ⟨(A.germ V x hxV).hom a, ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV φ a).trans ?_
  rw [ha]
  exact TopCat.Presheaf.germ_res_apply B g x hxV b

end LocallySurjective

end Presheaf

end DCAG.Sites.Conormal

end

end

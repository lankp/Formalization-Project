/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/LocallyFreeRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
import Preliminaries.Tags.StacksAttribute

/-!
# The two actions of scalars on a stalk of a sheaf of modules

The stalk of a sheaf of modules over a sheaf `𝒪` of commutative rings is a module over the stalk of
`𝒪` as a presheaf of commutative rings, and over its stalk as a presheaf of rings. The two actions
agree through the isomorphism `SemilinearStalk.commStalkRingEquiv` of the two rings.

## Main results

* `AlgebraicGeometry.SheafOfModules.commStalkRingEquiv_smul_eq'`: the two actions agree.

A direct summand of a finite locally free sheaf of modules is finite locally free by
`DCAG.SheafOfModules.isFiniteLocallyFree_of_retract`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- The `CommRingCat`-valued and `RingCat`-valued stalk actions on the stalk of a presheaf of
modules agree through `SemilinearStalk.commStalkRingEquiv`. This is `SemilinearStalk.comm_smul_eq`
for a sheaf of commutative rings. -/
theorem commStalkRingEquiv_smul_eq' {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    (M : PresheafOfModules.{u} (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (s : TopCat.Presheaf.stalk (C := RingCat.{u})
      (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
    (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x) :
    SemilinearStalk.commStalkRingEquiv O.obj x s • m = s • m := by
  obtain ⟨U₁, hU₁, r₀, hr⟩ := TopCat.Presheaf.exists_germ_eq
    (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) s
  obtain ⟨U₂, hU₂, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  have hmem : x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  set rr : ToType (O.obj.obj (op (U₁ ⊓ U₂))) :=
    (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map (homOfLE inf_le_left).op r₀ with hrr
  set mm : ToType (M.presheaf.obj (op (U₁ ⊓ U₂))) :=
    M.presheaf.map (homOfLE inf_le_right).op m₀ with hmm
  have hr' : TopCat.Presheaf.germ (C := RingCat.{u})
      (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) (U₁ ⊓ U₂) x hmem rr = s := by
    simpa only [hrr, TopCat.Presheaf.germ_res_apply] using hr
  have hm' : TopCat.Presheaf.germ M.presheaf (U₁ ⊓ U₂) x hmem mm = m := by
    simpa only [hmm, TopCat.Presheaf.germ_res_apply] using hm
  rw [← hr', ← hm', SemilinearStalk.commStalkRingEquiv_germ]
  exact (PresheafOfModules.germ_smul M x (U₁ ⊓ U₂) hmem rr mm).symm.trans
    (PresheafOfModules.germ_ringCat_smul M x (U₁ ⊓ U₂) hmem rr mm)

/-!
The actions of the `CommRingCat`-valued and of the `RingCat`-valued stalk on the stalk of a presheaf
of modules agree through `SemilinearStalk.commStalkRingEquiv`. For a presheaf of rings this is
`SemilinearStalk.comm_smul_eq`.
-/

section Space

variable {X : TopCat.{u}}

/-- `CategoryTheory.Category (SheafOfModules R)` at the concrete site `Opens X`. Instance
search cannot produce it there, because the hom-universe of `SheafOfModules.instCategory` is a
`max` and `max ?a ?b ≟ u` does not unify; writing the levels out fixes it. -/
local instance categorySheafOfModules (R : TopCat.Sheaf RingCat.{u} X) :
    Category.{u} (_root_.SheafOfModules.{u} R) :=
  _root_.SheafOfModules.instCategory.{u, u, u, u}

end Space

/-! ### The category of sheaves of modules over a sheaf of commutative rings -/

section Main

variable {X : TopCat.{u}} {O : TopCat.Sheaf CommRingCat.{u} X}

/-- The category structure on sheaves of modules over the ring sheaf underlying `O`. -/
local instance categorySheafOfModulesToRingSheaf :
    Category.{u} (_root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O)) :=
  _root_.SheafOfModules.instCategory.{u, u, u, u}

end Main

end AlgebraicGeometry.SheafOfModules

end

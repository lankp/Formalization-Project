/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Sheafify/ModuleStalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map on stalks of a morphism of presheaves of modules

## Main definitions

* `DCAG.Sheafify.ModuleStalkTensor.ringPresheaf`: a presheaf of commutative rings, as a presheaf
  of rings.
* `DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom`: the linear map on the stalks at a point.
-/

@[expose] public section

open CategoryTheory TopCat

universe u

namespace DCAG.Sheafify.ModuleStalkTensor

/-- A presheaf of commutative rings, as a presheaf of rings. It is an abbreviation, so that the
lemmas on the composition apply. -/
abbrev ringPresheaf {X : TopCat.{u}} (O : TopCat.Presheaf CommRingCat.{u} X) :
    (TopologicalSpace.Opens X)ᵒᵖ ⥤ RingCat.{u} :=
  O ⋙ forget₂ CommRingCat.{u} RingCat.{u}

variable {X : TopCat.{u}}
variable (O' : TopCat.Presheaf CommRingCat.{u} X) (x : X)

/-- The map on the stalks at `x` given by a morphism of presheaves of `O'`-modules, linear over
`O'_x`. -/
@[ega "0 3.1.6" "special case"]
noncomputable def stalkLinearMapOfHom
    {M N : PresheafOfModules.{u} (ringPresheaf O')}
    (φ : M ⟶ N) :
    (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x)
      →ₗ[O'.stalk x] (TopCat.Presheaf.stalk (C := Ab.{u}) N.presheaf x) where
  toFun := (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
    ((PresheafOfModules.toPresheaf _).map φ)))
  map_add' a b := map_add _ a b
  map_smul' r m := by
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
    obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq O' r
    let W : TopologicalSpace.Opens X := U ⊓ V
    have hW : x ∈ W := ⟨hU, hV⟩
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    let ψ := (PresheafOfModules.toPresheaf _).map φ
    rw [← TopCat.Presheaf.germ_res_apply M.presheaf iU x hW s,
      ← TopCat.Presheaf.germ_res_apply O' iV x hW t,
      ← PresheafOfModules.germ_smul (R := O') M x W hW (O'.map iV.op t) (M.presheaf.map iU.op s)]
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW ψ _).trans ?_
    refine (congrArg (ConcreteCategory.hom
      (TopCat.Presheaf.germ (C := Ab.{u}) N.presheaf W x hW)) (map_smul (φ.app (Opposite.op W)).hom
      ((ringPresheaf O').map iV.op t) (M.presheaf.map iU.op s))).trans ?_
    refine (PresheafOfModules.germ_smul (R := O') N x W hW (O'.map iV.op t) _).trans ?_
    exact congrArg (O'.germ W x hW (O'.map iV.op t) • ·)
      (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW ψ (M.presheaf.map iU.op s)).symm

end DCAG.Sheafify.ModuleStalkTensor

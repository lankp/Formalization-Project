/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/RestrictStalkDepth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The map of stalks of a morphism of modules is linear

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.instModuleStalk`: Mathlib's module structure on the stalk of a
  module on a scheme, where instance search does not find it
* `AlgebraicGeometry.Scheme.Modules.stalkMapOfHom`: the map of stalks

## Main results

* `AlgebraicGeometry.Scheme.Modules.stalkMapOfHom_smul`
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The stalk of a module on a scheme is a module over the stalk of the structure sheaf. -/
instance instModuleStalk {X : Scheme.{u}} (M : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x

variable {X : Scheme.{u}} {F G : X.Modules}

/-- The map of stalks at `x` of a morphism of modules on a scheme, as a map of abelian groups. It is
an abbreviation, since the lemmas on `TopCat.Presheaf.stalkFunctor` are applied to it. -/
abbrev stalkMapOfHom (φ : F ⟶ G) (x : X) :
    F.presheaf.stalk x ⟶ G.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} x).map ((toPresheaf X).map φ)

/-- The map of stalks of a morphism of modules is linear over the stalk of the structure sheaf. -/
lemma stalkMapOfHom_smul (φ : F ⟶ G) (x : X) (r : X.presheaf.stalk x)
    (z : F.presheaf.stalk x) :
    (stalkMapOfHom φ x) (r • z) = r • (stalkMapOfHom φ x) z := by
  obtain ⟨U₁, hxU₁, r₁, hr₁⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  obtain ⟨U, hUU₁, hxU, t, hz⟩ := TopCat.Presheaf.exists_le_germ_eq F.presheaf z hxU₁
  set r₀ : Γ(X, U) := X.presheaf.map (homOfLE hUU₁).op r₁ with hr₀
  have hr : X.presheaf.germ U x hxU r₀ = r := by
    rw [hr₀, X.presheaf.germ_res_apply (homOfLE hUU₁) x hxU, hr₁]
  have hgermF : ∀ w : Γ(F, U), (stalkMapOfHom φ x) (F.presheaf.germ U x hxU w) =
      G.presheaf.germ U x hxU ((φ.val.app (op U)).hom w) := fun w ↦
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU ((toPresheaf X).map φ) w
  have hsmulF : F.presheaf.germ U x hxU (r₀ • t) =
      X.presheaf.germ U x hxU r₀ • F.presheaf.germ U x hxU t :=
    PresheafOfModules.germ_smul F.val x U hxU r₀ t
  set w : Γ(G, U) := (φ.val.app (op U)).hom t with hw
  have hlin : (φ.val.app (op U)).hom (r₀ • t) = r₀ • w :=
    (φ.val.app (op U)).hom.map_smul r₀ t
  have hsmulG : G.presheaf.germ U x hxU (r₀ • w) =
      X.presheaf.germ U x hxU r₀ • G.presheaf.germ U x hxU w :=
    PresheafOfModules.germ_smul G.val x U hxU r₀ w
  rw [← hr, ← hz, ← hsmulF, hgermF, hgermF, hlin, ← hw]
  exact hsmulG

end AlgebraicGeometry.Scheme.Modules

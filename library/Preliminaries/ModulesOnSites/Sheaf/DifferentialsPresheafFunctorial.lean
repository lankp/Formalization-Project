/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DifferentialsPresheafFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sets.Opens
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derivations and commutative squares of presheaves of rings

Consider a commutative square of presheaves of commutative rings on a topological space.

## Main definitions

* `SheafDifferentials.compDeriv`: the composition of a derivation with a morphism of rings.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace SheafDifferentials

variable {X : Type*} [TopologicalSpace X]

/-- The presheaves of commutative rings on the site of opens of `X`. -/
@[sga "3 I 3.1" "special case"]
abbrev PreRing (X : Type*) [TopologicalSpace X] := (Opens X)ᵒᵖ ⥤ CommRingCat

/-- A morphism of presheaves of commutative rings, whiskered with the forgetful functor to
`RingCat`, as a morphism of `RingCat`-valued presheaves. -/
abbrev φR {A B : PreRing X} (φ : A ⟶ B) := Functor.whiskerRight φ (forget₂ CommRingCat RingCat)

/-- Restriction of scalars: an `O₂'`-module `Ω'` viewed as an `O₂`-module along `φ : O₂ ⟶ O₂'`. -/
@[sga "4 IV 11.1.4" "special case"]
abbrev Ωres {A B : PreRing X} (φ : A ⟶ B)
    (Ω : PresheafOfModules (B ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules (A ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.restrictScalars (φR φ)).obj Ω

/-- Let `ι ≫ φ = ψ ≫ ι'` for morphisms `ι : O₁ ⟶ O₂`, `ψ : O₁ ⟶ O₁'`, `φ : O₂ ⟶ O₂'` and `ι' : O₁' ⟶
O₂'`. The composition of an `O₁'`-derivation `O₂' ⟶ Ω'` with `φ` is an `O₁`-derivation of `O₂` into
the restriction of scalars of `Ω'`. -/
def compDeriv {O₁ O₂ O₁' O₂' : PreRing X}
    {ι : O₁ ⟶ (𝟭 (Opens X)).op ⋙ O₂} {ι' : O₁' ⟶ (𝟭 (Opens X)).op ⋙ O₂'}
    {Ω' : PresheafOfModules (O₂' ⋙ forget₂ CommRingCat RingCat)}
    (d' : PresheafOfModulesOfCommRing.Derivation Ω' ι') (φ : O₂ ⟶ O₂') (ψ : O₁ ⟶ O₁')
    (hcomm : ι ≫ φ = ψ ≫ ι') : PresheafOfModulesOfCommRing.Derivation (Ωres φ Ω') ι where
  d {U} := (d'.d (X := U)).comp ((φ.app U).hom : (O₂.obj U) →+* (O₂'.obj U)).toAddMonoidHom
  d_mul {U} a b :=
    (congrArg (fun z => d'.d z) (map_mul (φ.app U).hom a b)).trans (d'.d_mul _ _)
  d_map {U V} f x := by
    have heq : (φ.app V).hom ((O₂.map f).hom x) = (O₂'.map f).hom ((φ.app U).hom x) := by
      simpa only [CommRingCat.comp_apply] using
        congrArg (fun (g : O₂.obj U ⟶ O₂'.obj V) => g.hom x) (φ.naturality f)
    exact (congrArg (fun z => d'.d z) heq).trans (d'.d_map _ _)
  d_app {U} a := by
    have hc : (φ.app U).hom ((ι.app U).hom a) = (ι'.app U).hom ((ψ.app U).hom a) := by
      simpa only [NatTrans.comp_app, CommRingCat.comp_apply] using
        congrArg (fun (g : O₁.obj U ⟶ O₂'.obj U) => g.hom a)
          (congrFun (congrArg NatTrans.app hcomm) U)
    exact (congrArg (fun z => d'.d z) hc).trans (d'.d_app _)

/-- The additive map underlying `compDeriv` is exactly `f ↦ d'(φ f)`. -/
theorem compDeriv_d {O₁ O₂ O₁' O₂' : PreRing X}
    {ι : O₁ ⟶ (𝟭 (Opens X)).op ⋙ O₂} {ι' : O₁' ⟶ (𝟭 (Opens X)).op ⋙ O₂'}
    {Ω' : PresheafOfModules (O₂' ⋙ forget₂ CommRingCat RingCat)}
    (d' : PresheafOfModulesOfCommRing.Derivation Ω' ι') (φ : O₂ ⟶ O₂') (ψ : O₁ ⟶ O₁')
    (hcomm : ι ≫ φ = ψ ≫ ι') {U : (Opens X)ᵒᵖ} (f : O₂.obj U) :
    (compDeriv d' φ ψ hcomm).d f = d'.d ((φ.app U).hom f) := rfl

end SheafDifferentials

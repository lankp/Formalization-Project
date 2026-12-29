/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DifferentialsPresheafFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Functoriality of differentials of presheaves of rings on a space

Let `X` be a topological space. A commutative square of presheaves of commutative rings on
the site of opens of `X` induces a canonical morphism between the associated modules of
differentials, characterized by `d f ↦ d (φ f)` on local sections, and these morphisms
respect identities and composition of squares.

## Main definitions

* `SheafDifferentials.compDeriv` composes a derivation with the upper horizontal morphism of a
  square.

## Implementation notes

Everything here is at the level of *presheaves* of modules: the universal property used is
`PresheafOfModulesOfCommRing.Derivation.Universal`, which factors derivations with values in an
arbitrary presheaf of modules.

A presheaf of rings on `X` is a presheaf of commutative rings on the site of opens,
`(Opens X)ᵒᵖ ⥤ CommRingCat`; the sheaf condition is available as the predicate
`IsRingSheaf` but is nowhere used. A homomorphism `φ : O₁ → O₂` is recorded in the shape
`O₁ ⟶ (𝟭 (Opens X)).op ⋙ O₂` that `PresheafOfModulesOfCommRing.Derivation` expects; since
`(𝟭 _).op ⋙ O₂ = O₂`, this is a morphism of presheaves of commutative rings.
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

/-- Restriction of scalars: an `O₂'`-module `Ω'` viewed as an `O₂`-module along
`φ : O₂ ⟶ O₂'`. The underlying objects and restriction maps are unchanged; only the module
structure is pulled back along `φ`. -/
@[sga "4 IV 11.1.4" "special case"]
abbrev Ωres {A B : PreRing X} (φ : A ⟶ B)
    (Ω : PresheafOfModules (B ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules (A ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.restrictScalars (φR φ)).obj Ω

/-- Given a commutative square of presheaves of rings
```
  O₂ --φ--> O₂'
  ↑ι        ↑ι'
  O₁ --ψ--> O₁'
```
(commutativity: `ι ≫ φ = ψ ≫ ι'`), and the `O₁'`-derivation `d' : Ω'.Derivation ι'`, the
composite `d' ∘ φ : O₂ → Ω'` (with `Ω'` viewed as an `O₂`-module via `φ`, i.e. `Ωres φ Ω'`)
is an `O₁`-derivation. -/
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

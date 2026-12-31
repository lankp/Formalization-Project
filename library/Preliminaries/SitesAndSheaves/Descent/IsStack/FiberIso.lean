/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/IsStack/FiberIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Isomorphisms of a fibre category

## Main definitions

* `CategoryTheory.Functor.Fiber.isoMk`: an isomorphism over an identity, as an isomorphism of the
  fibre.
* `CategoryTheory.Functor.fiberIsoOfCartesian`: the isomorphism of two cartesian lifts of a
  morphism.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe v₁ v₂ u₁ u₂

namespace Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

variable {p : 𝒳 ⥤ 𝒮}

/-- The isomorphism of the fibre over `S` of an isomorphism over the identity of `S`. -/
def Fiber.isoMk {S : 𝒮} {a b : p.Fiber S} (e : a.1 ≅ b.1) (he : p.IsHomLift (𝟙 S) e.hom) :
    a ≅ b :=
  have := he
  { hom := ⟨e.hom, he⟩
    inv := ⟨e.inv, inferInstance⟩
    hom_inv_id := Fiber.hom_ext e.hom_inv_id
    inv_hom_id := Fiber.hom_ext e.inv_hom_id }

/-- The morphism of `Fiber.isoMk e he` is `e.hom`. -/
@[simp] lemma Fiber.fiberInclusion_map_isoMk_hom {S : 𝒮} {a b : p.Fiber S} (e : a.1 ≅ b.1)
    (he : p.IsHomLift (𝟙 S) e.hom) :
    Fiber.fiberInclusion.map (Fiber.isoMk e he).hom = e.hom := rfl

/-- The inverse of `Fiber.isoMk e he` is `e.inv`. -/
@[simp] lemma Fiber.fiberInclusion_map_isoMk_inv {S : 𝒮} {a b : p.Fiber S} (e : a.1 ≅ b.1)
    (he : p.IsHomLift (𝟙 S) e.hom) :
    Fiber.fiberInclusion.map (Fiber.isoMk e he).inv = e.inv := rfl

/-- Two cartesian lifts of a morphism with the same target are isomorphic in the fibre. -/
noncomputable def fiberIsoOfCartesian {Z W : 𝒮} (b : Z ⟶ W) {a : 𝒳}
    {z z' : p.Fiber Z} (φ : z.1 ⟶ a) (φ' : z'.1 ⟶ a)
    (hφ : p.IsCartesian b φ) (hφ' : p.IsCartesian b φ') : z ≅ z' :=
  have := hφ
  have := hφ'
  Fiber.isoMk (IsCartesian.domainUniqueUpToIso p b φ' φ) inferInstance

/-- The isomorphism of two cartesian lifts is compatible with the lifts. -/
@[simp]
lemma fiberIsoOfCartesian_hom_fac {Z W : 𝒮} (b : Z ⟶ W) {a : 𝒳}
    {z z' : p.Fiber Z} (φ : z.1 ⟶ a) (φ' : z'.1 ⟶ a)
    (hφ : p.IsCartesian b φ) (hφ' : p.IsCartesian b φ') :
    Fiber.fiberInclusion.map (fiberIsoOfCartesian b φ φ' hφ hφ').hom ≫ φ' = φ :=
  have := hφ
  have := hφ'
  IsCartesian.fac p b φ' φ

end Functor

end CategoryTheory

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/Representability/EquivalenceOverComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion

/-!
# Equivalences of categories over a base

An equivalence `DCAG.RepresentableFibered.EquivalenceOver p q` of categories over `C` consists of
functors over `C` in both directions and of a unit and a counit with vertical components. Such
equivalences have identities, inverses and composites, and an equivalence over `C` is one over `C'`
after composition with a functor `C ⥤ C'`.

## Main definitions

* `DCAG.RepresentableFibered.EquivalenceOver.refl`: the identity

## Main results

* `DCAG.RepresentableFibered.whiskerRight_eq_eqToHom`: a natural transformation with vertical
  components becomes `eqToHom` over the base -/

@[expose] public section

open CategoryTheory

namespace DCAG.RepresentableFibered

universe v u v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u} [Category.{v} C]

/-- Whiskering a natural transformation with vertical components into the structure functor
gives the canonical `eqToHom`. -/
theorem whiskerRight_eq_eqToHom {D₁ : Type u₁} [Category.{v₁} D₁] {D₂ : Type u₂}
    [Category.{v₂} D₂] (p : D₁ ⥤ C) {F G : D₂ ⥤ D₁} (h : F ⋙ p = G ⋙ p) (α : F ⟶ G)
    (hα : ∀ x, p.IsHomLift (𝟙 (p.obj (F.obj x))) (α.app x)) :
    Functor.whiskerRight α p = eqToHom h := by
  ext x
  have := hα x
  simpa using IsHomLift.fac' p (𝟙 (p.obj (F.obj x))) (α.app x)

/-- The identity equivalence over `C`: a category over `C` is equivalent over `C` to itself,
with both 1-morphisms the identity functor and both 2-cells the identity. -/
def EquivalenceOver.refl {D₁ : Type u₁} [Category.{v₁} D₁] (p : D₁ ⥤ C) :
    EquivalenceOver p p where
  hom := ⟨𝟭 D₁, Functor.id_comp p⟩
  inv := ⟨𝟭 D₁, Functor.id_comp p⟩
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  unit_over := whiskerRight_eq_eqToHom _ _ _ fun _ ↦ IsHomLift.id rfl
  counit_over := whiskerRight_eq_eqToHom _ _ _ fun _ ↦ IsHomLift.id rfl

/-- The forward functor of the identity equivalence over `C` is the identity functor. -/
@[simp] lemma EquivalenceOver.refl_hom {D₁ : Type u₁} [Category.{v₁} D₁] (p : D₁ ⥤ C) :
    (EquivalenceOver.refl p).hom.functor = 𝟭 D₁ := rfl

/-- The backward functor of the identity equivalence over `C` is the identity functor. -/
@[simp] lemma EquivalenceOver.refl_inv {D₁ : Type u₁} [Category.{v₁} D₁] (p : D₁ ⥤ C) :
    (EquivalenceOver.refl p).inv.functor = 𝟭 D₁ := rfl

end DCAG.RepresentableFibered

end

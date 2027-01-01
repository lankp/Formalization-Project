/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafificationLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Preliminaries.SitesAndSheaves.LocallyBijective

/-!
# Sheafification of a morphism that is invertible locally

## References

* [Stacks Project, Tag 0H6Y](https://stacks.math.columbia.edu/tag/0H6Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace PresheafOfModules

universe w w' v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w'}] [J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- Let the objects with property `B` cover every object of the site. If a morphism of presheaves of
modules is invertible on the sections over these objects, then its sheafification is an
isomorphism. -/
@[stacks 0H6Y "for presheaves of modules"]
theorem isIso_sheafification_map_of_isIso_evaluation
    {B : ObjectProperty C} (hB : J.HasEnoughObjects B)
    {P Q : PresheafOfModules.{w'} R.obj} (f : P ⟶ Q)
    (hf : ∀ ⦃U : C⦄, B U → IsIso ((evaluation R.obj (op U)).map f)) :
    IsIso ((sheafification (𝟙 R.obj)).map f) := by
  let φ := (toPresheaf R.obj).map f
  have hbij : ∀ ⦃U : C⦄, B U → Function.Bijective (φ.app (op U)) := fun U hU ↦ by
    have := hf hU
    exact ConcreteCategory.bijective_of_isIso ((evaluation R.obj (op U)).map f)
  have := Presheaf.isLocallyInjective_of_hasEnoughObjects_injective J φ hB
    fun _ hU ↦ (hbij hU).1
  have := Presheaf.isLocallySurjective_of_hasEnoughObjects_surjective J φ hB
    fun _ hU ↦ (hbij hU).2
  change ((MorphismProperty.isomorphisms _).inverseImage (sheafification (𝟙 R.obj))) f
  rw [← inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
  exact J.W_of_isLocallyBijective φ

end PresheafOfModules

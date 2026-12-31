/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Gerbe/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids

/-!
# The identity functor is fibred in groupoids

A category is fibred in groupoids over itself.
-/

@[expose] public section

namespace CategoryTheory

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒳' : Type u₄} [Category.{v₄} 𝒳']

variable {p : 𝒳 ⥤ 𝒞} {r : 𝒳' ⥤ 𝒞} {a : 𝒳 ⥤ 𝒳'}

/-- The identity functor of a category is fibred in groupoids. -/
lemma isFiberedInGroupoids_id : (𝟭 𝒞).IsFiberedInGroupoids where
  exists_lift := by
    rintro V U f x rfl
    exact ⟨V, f, IsHomLift.map (p := 𝟭 𝒞) f⟩
  unique_lift := fun φ ψ f hf ↦ ⟨f, ⟨rfl, hf⟩, fun _ hχ ↦ hχ.1⟩

end Functor

end CategoryTheory

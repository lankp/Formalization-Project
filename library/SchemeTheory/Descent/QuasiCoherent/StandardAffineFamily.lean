/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/StandardAffineFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Compatible families of morphisms

Morphisms between the pullbacks of two objects along a family are a compatible family of sections
of the presheaf of morphisms if they agree after every further pullback.

## References

* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
-/

@[expose] public section

open CategoryTheory Opposite Pseudofunctor.LocallyDiscreteOpToCat

universe t v' v u' u

namespace DCAG.Descent

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {ι : Type t} {T : C} {X : ι → C} {M N : F.obj (.mk (op T))}

/-- Morphisms between the pullbacks of `M` and `N` along a family `f i : X i ⟶ T` which agree
after every further pullback form a compatible family of sections of the presheaf of morphisms
from `M` to `N`. -/
theorem compatible_presheafHom (f : ∀ i, X i ⟶ T)
    (ψ : ∀ i, (F.presheafHom M N).obj (op (Over.mk (f i))))
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ T) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      pullHom (ψ i₁) f₁ q q hf₁ hf₁ = pullHom (ψ i₂) f₂ q q hf₂ hf₂) :
    Presieve.Arrows.Compatible (F.presheafHom M N) (X := fun i ↦ Over.mk (f i))
      (B := Over.mk (𝟙 T)) (fun i ↦ Over.homMk (f i)) ψ := by
  intro i₁ i₂ Z g₁ g₂ _
  exact h Z.hom g₁.left g₂.left (by simpa using Over.w g₁) (by simpa using Over.w g₂)

end DCAG.Descent

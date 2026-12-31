/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.BaseChange.Defs
public import SchemeTheory.ToricSchemes.StableOpen.Defs

/-!
# Descent of morphisms and actions along an extension of the base field

## Main definitions

* `DCAG.Toric.IsBaseChangeOf`: a morphism of open subschemes is the base change of another.
* `DCAG.Toric.fieldExtensionProj`: the projection from the base change of a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Functor

universe u

namespace DCAG.Toric

open scoped Obj

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- The projection from the base change of a scheme over $k$ to this scheme. -/
noncomputable abbrev fieldExtensionProj (X : Over (Spec (.of k))) :
    ((fieldExtension K).obj X).left ⟶ X.left :=
  pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))

section Open

variable {Z Z₁ Z₂ : Over (Spec (.of k))}

/-- The morphism `φ'` of open subschemes of the base changes to `K` is the base change of the
morphism `φ` of open subschemes: it lies over `φ`. This determines `φ'`. -/
def IsBaseChangeOf {U₁ : Z₁.left.Opens} {U₂ : Z₂.left.Opens} (φ : overOpen U₁ ⟶ overOpen U₂)
    (φ' : overOpen (fieldExtensionProj K Z₁ ⁻¹ᵁ U₁) ⟶ overOpen (fieldExtensionProj K Z₂ ⁻¹ᵁ U₂)) :
    Prop :=
  φ'.left ≫ (fieldExtensionProj K Z₂ ⁻¹ᵁ U₂).ι ≫ fieldExtensionProj K Z₂ =
    (fieldExtensionProj K Z₁ ∣_ U₁) ≫ φ.left ≫ U₂.ι

end Open

end DCAG.Toric

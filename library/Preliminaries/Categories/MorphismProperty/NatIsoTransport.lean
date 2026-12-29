/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/MorphismProperty/NatIsoTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Transporting a morphism property along an isomorphism of functors

If a class `W` of morphisms respects isomorphisms and `Φ₁ ≅ Φ₂` are isomorphic functors, then
`Φ₁` carries a morphism into `W` exactly when `Φ₂` does: the naturality square of the
isomorphism is an isomorphism of arrows between the two images.

Mathlib has the corresponding statement for a single morphism being an isomorphism
(`CategoryTheory.NatIso.isIso_map_iff`) and for a whole class being inverted
(`CategoryTheory.MorphismProperty.IsInvertedBy.iff_of_iso`), but not this one.

## Main results

* `CategoryTheory.MorphismProperty.of_natIso_map`: the transport for a single morphism.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty

variable {C D : Type*} [Category* C] [Category* D] {W : MorphismProperty D} [W.RespectsIso]
  {Φ₁ Φ₂ : C ⥤ D}

/-- If `W` respects isomorphisms and `Φ₁ ≅ Φ₂`, then `W (Φ₁.map f)` implies `W (Φ₂.map f)`. -/
theorem of_natIso_map (e : Φ₁ ≅ Φ₂) {A B : C} {f : A ⟶ B} (h : W (Φ₁.map f)) :
    W (Φ₂.map f) :=
  (W.arrow_mk_iso_iff (Arrow.isoMk (e.app A) (e.app B) (by simp))).1 h

end CategoryTheory.MorphismProperty

end

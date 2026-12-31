/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/MorphismProperty/NatIsoTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Morphism properties and isomorphic functors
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

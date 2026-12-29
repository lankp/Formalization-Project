/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/BaseChange/Coreflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.Tags.StacksAttribute

/-!
# Coreflection along a finite family of idempotent localizations, and its transport

Let `𝒞` be a pretriangulated category and let `F i`, for `i` in a finite set, be exact
endofunctors equipped with natural transformations `η i : 𝟭 ⟶ F i` which are *idempotent
localizations*: `η i` is invertible on objects in the image of `F i`, and `F i` inverts
`η i`. Iterating the fibre of `η i` produces, for every object `X`, the universal object `Y`
with all `F i Y = 0` mapping to `X`.

The point of this file is that the construction is carried along any exact functor
`L : 𝒞 ⥤ 𝒟` which intertwines the two families: if `L (F i X) ≅ G i (L X)` for a second such
family `G i` on `𝒟`, then `L Y → L X` is again the universal object with all `G i` vanishing.
No compatibility of `L` with the units is needed, because the universal property of the fibre
only uses that the third object of the triangle lies in the image of the localization.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.LocalCohomology

/-- A morphism from an object killed by an idempotent localization `F` into an object in the
image of `F` vanishes. -/
lemma hom_eq_zero_of_localization {C : Type*} [Category C] [HasZeroMorphisms C]
    (F : C ⥤ C) (η : 𝟭 C ⟶ F) (hη : ∀ X, IsIso (η.app (F.obj X)))
    {T X : C} (hT : IsZero (F.obj T)) (g : T ⟶ F.obj X) : g = 0 := by
  have := hη X
  apply (cancel_mono (η.app (F.obj X))).1
  rw [zero_comp, ← Functor.id_map (f := g), η.naturality]
  rw [hT.eq_of_tgt (η.app T) 0, zero_comp]

end DCAG.LocalCohomology

end

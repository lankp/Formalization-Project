/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/UniversalHomeomorphism/Affine/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Universal homeomorphisms

## Main results

* `AlgebraicGeometry.universallyTopologicallyIsHomeomorph_isZariskiLocalAtTarget`: being a universal
  homeomorphism is Zariski local on the target.
* `AlgebraicGeometry.universalHomeomorphism_of_isIso`: an isomorphism is a universal homeomorphism.
* `AlgebraicGeometry.universalHomeomorphism_isHomeomorph`: a universal homeomorphism is a
  homeomorphism.

## References

* [Stacks Project, Tag 04DC](https://stacks.math.columbia.edu/tag/04DC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Being a homeomorphism on the underlying spaces is invariant under isomorphisms. -/
public instance topologically_isHomeomorph_respectsIso :
    (topologically @IsHomeomorph).RespectsIso :=
  topologically_respectsIso (P := @IsHomeomorph) (fun e => e.isHomeomorph) (by
    intro α β γ _ _ _ f g hf hg
    exact hg.comp hf)

/-- Being a homeomorphism on the underlying spaces is Zariski local on the target. -/
public instance topologicallyIsHomeomorph_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (topologically @IsHomeomorph) :=
  topologically_isZariskiLocalAtTarget' (P := @IsHomeomorph)
    (fun {α β} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) {ι : Type _}
      (U : ι → Opens β) (hU : IsOpenCover U) (hf : Continuous f) ↦
      hU.isHomeomorph_iff_restrictPreimage hf)

/-- Being a universal homeomorphism is Zariski local on the target. -/
public instance universallyTopologicallyIsHomeomorph_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (topologically @IsHomeomorph).universally :=
  universally_isZariskiLocalAtTarget (topologically @IsHomeomorph)
    (fun {X Y} (f : X ⟶ Y) {ι : Type _} (U : ι → Y.Opens) (hU : IsOpenCover U)
      (H : ∀ i, topologically @IsHomeomorph (f ∣_ U i)) ↦ by
    apply (hU.isHomeomorph_iff_restrictPreimage f.continuous).mpr
    intro i
    convert (by simpa only [topologically, morphismRestrict_base] using H i) using 1
    rfl)

/-- An isomorphism of schemes is a universal homeomorphism. -/
lemma universalHomeomorphism_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    UniversalHomeomorphism f := by
  rw [universalHomeomorphism_iff]
  have := topologically_isHomeomorph_respectsIso
  apply MorphismProperty.universally_mk' (P := topologically @IsHomeomorph) f
  intro T i hp
  have : HasPullback i f := hp
  exact topologically_iso_le (P := @IsHomeomorph) (fun e => e.isHomeomorph)
    (pullback.fst i f) inferInstance

/-- A universal homeomorphism is a homeomorphism. -/
lemma universalHomeomorphism_isHomeomorph {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversalHomeomorphism f] : IsHomeomorph f :=
  (inferInstance : UniversalHomeomorphism f).universally_isHomeomorph
    _ _ _ IsPullback.of_id_snd

end AlgebraicGeometry

end

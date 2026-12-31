/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfLocalizedEquivalences
import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions

/-!
# Right resolutions by a class of objects

## Main results

* `CategoryTheory.LocalizerMorphism.isRightDerivabilityStructure_of_resolutions`: a class of objects
  into which every object has a morphism of `W` is a right derivability structure.
* `CategoryTheory.LocalizerMorphism.hasRightResolutions_arrow_of_resolutions`: arrows then have
  resolutions as well.
-/

public section

namespace CategoryTheory.LocalizerMorphism

open LeftDerivedByResolutions

/-- Let `W` be closed under isomorphisms and have a calculus of left fractions.  If every object has
a morphism in `W` to an object with the property `P`, then the inclusion of the full subcategory of
these objects is a right derivability structure. -/
theorem isRightDerivabilityStructure_of_resolutions {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] [W.RespectsIso] (P : ObjectProperty C)
    (hP : ∀ X, ∃ (Y : C) (_ : P Y) (r : X ⟶ Y), W r) :
    (inclusionLocalizerMorphism W P).IsRightDerivabilityStructure := by
  rw [isRightDerivabilityStructure_iff_op]
  have := (hasLeftResolutions_inclusionLocalizerMorphism_iff W.op P.op).2 fun X ↦
    have ⟨Y, hY, r, hr⟩ := hP X.unop
    ⟨.op Y, hY, r.op, hr⟩
  have := isLeftDerivabilityStructure_inclusionLocalizerMorphism W.op P.op
  let L : LocalizerMorphism (W.op.inverseImage P.op.ι) (W.inverseImage P.ι).op :=
    { functor := P.opEquivalence.functor
      map := fun _ _ _ h ↦ h }
  have : L.functor.IsEquivalence := P.opEquivalence.isEquivalence_functor
  have : L.IsInduced := ⟨rfl⟩
  exact isLeftDerivabilityStructure_of_equivalences (T := inclusionLocalizerMorphism W.op P.op)
    (L := L) (R := .id _) (Iso.refl _)

/-- Let `W` have a calculus of left fractions.  If every object has a morphism in `W` to an object
with the property `P`, then every arrow has a resolution by an arrow between such objects. -/
theorem hasRightResolutions_arrow_of_resolutions {C : Type*} [Category* C]
    (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] (P : ObjectProperty C)
    (hP : ∀ X, ∃ (Y : C) (_ : P Y) (r : X ⟶ Y), W r) :
    (inclusionLocalizerMorphism W P).arrow.HasRightResolutions := fun g ↦ by
  obtain ⟨X, hX, r, hr⟩ := hP g.left
  obtain ⟨q, hq⟩ := (MorphismProperty.RightFraction.mk r hr g.hom).exists_leftFraction
  obtain ⟨Y, hY, s, hs⟩ := hP q.Y'
  exact ⟨{
    X₁ := Arrow.mk (ObjectProperty.homMk (q.f ≫ s) : (⟨X, hX⟩ : P.FullSubcategory) ⟶ ⟨Y, hY⟩)
    w := Arrow.homMk r (q.s ≫ s)
      ((Category.assoc _ _ _).symm.trans ((hq =≫ s).symm.trans (Category.assoc _ _ _)))
    hw := ⟨hr, W.comp_mem _ _ q.hs hs⟩ }⟩

end CategoryTheory.LocalizerMorphism

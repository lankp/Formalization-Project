/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/ReducedOfStalkUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
/-
Copyright (c) 2026 AxiomMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.OverField.Irreducible
public import SchemeTheory.MorphismsOfSchemes.Flat.ClosedSubscheme
public import SchemeTheory.Varieties.Pullback.StalkTensor
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import SchemeTheory.LimitsOfSchemes.ClosedImmersionFinitePresentationLimit
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField

/-!
# Lifting a morphism from a reduced scheme along a closed immersion

## Main results

* `AlgebraicGeometry.exists_lift_of_isClosedImmersion`: a morphism from a reduced scheme whose image
  lies in the image of a closed immersion factors through it.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

universe u

/-- A morphism from a reduced scheme whose image lies in the image of a closed immersion factors
through it. -/
lemma exists_lift_of_isClosedImmersion {X Y T : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    [IsReduced T] (f : T ⟶ Y) (hf : Set.range f ⊆ Set.range i) : ∃ g : T ⟶ X, g ≫ i = f := by
  obtain ⟨g, hg⟩ := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    i.ker f).2 (by
      rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
      exact hf)
  refine ⟨g ≫ inv i.toImage, ?_⟩
  calc (g ≫ inv i.toImage) ≫ i = (g ≫ inv i.toImage) ≫ (i.toImage ≫ i.imageι) :=
        congrArg ((g ≫ inv i.toImage) ≫ ·) i.toImage_imageι.symm
    _ = g ≫ i.imageι := by simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    _ = f := hg

end AlgebraicGeometry

end

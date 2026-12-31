/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# The map of function fields of a dominant morphism

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.functionFieldMap`: the map `R(Y) → R(X)` of a dominant morphism
  `X ⟶ Y` of integral schemes.

## Main results

* `AlgebraicGeometry.instIsDominantOfIsOpenImmersion`: an open immersion of integral schemes is
  dominant.
* `AlgebraicGeometry.instIsIsoFunctionFieldMap`: it induces an isomorphism of function fields.

## References

* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]

/-- The image of the generic point under a dominant morphism of integral schemes specializes to the
generic point. -/
theorem specializes_genericPoint_of_isDominant [IsDominant f] :
    f (genericPoint X) ⤳ genericPoint Y :=
  ((genericPoint_spec X).image f.continuous).specializes
    (by rw [Set.image_univ, f.denseRange.closure_range]; trivial)

/-- The map `R(Y) → R(X)` of function fields of a dominant morphism of integral schemes. -/
noncomputable def Scheme.Hom.functionFieldMap [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant f) ≫
    f.stalkMap (genericPoint X)

/-- An open immersion of integral schemes is dominant. -/
instance (priority := 100) instIsDominantOfIsOpenImmersion [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty f)⟩

/-- An open immersion of integral schemes induces an isomorphism of function fields. -/
instance instIsIsoFunctionFieldMap [IsOpenImmersion f] : IsIso f.functionFieldMap :=
  have : IsIso (Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant f)) :=
    (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f).symm)).isIso_hom
  inferInstanceAs (IsIso (_ ≫ _))

end AlgebraicGeometry

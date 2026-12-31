/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/InverseImageRingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Geometry.RingedSpace.Basic

/-!
# The inverse image of a ringed space

Let `X` be a ringed space and `i : Z ⟶ X` a continuous map.

## Main definitions

* `AlgebraicGeometry.RingedSpace.inverseImage`: the ringed space `(Z, i⁻¹𝒪_X)`.
* `AlgebraicGeometry.RingedSpace.inverseImageProjection`: the canonical morphism
  `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` over `i`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 008C](https://stacks.math.columbia.edu/tag/008C)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u, u}) {Z : TopCat.{u}} (i : Z ⟶ X.carrier)

/-- The ringed space `(Z, i⁻¹𝒪_X)`. -/
noncomputable def inverseImage : RingedSpace.{u, u} where
  carrier := Z
  presheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} i).obj X.sheaf).obj
  IsSheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} i).obj X.sheaf).property

/-- The underlying space of `(Z, i⁻¹𝒪_X)` is `Z`. -/
@[simp]
theorem inverseImage_carrier : (inverseImage X i).carrier = Z := rfl

/-- The structure sheaf of `(Z, i⁻¹𝒪_X)` is `i⁻¹𝒪_X`. -/
@[simp]
theorem inverseImage_presheaf :
    (inverseImage X i).presheaf = ((TopCat.Sheaf.pullback CommRingCat.{u} i).obj X.sheaf).obj :=
  rfl

/-- The morphism `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` over `i`. On structure sheaves it is the unit `𝒪_X ⟶
i_*(i⁻¹𝒪_X)`. -/
noncomputable def inverseImageProjection : inverseImage X i ⟶ X :=
  InducedCategory.homMk
    { base := i
      c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i).unit.app X.sheaf).hom }

/-- The continuous map of `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` is `i`. -/
@[simp]
theorem inverseImageProjection_base : (inverseImageProjection X i).hom.base = i := rfl

/-- The morphism of structure sheaves of `(Z, i⁻¹𝒪_X) ⟶ (X, 𝒪_X)` is the unit of `i⁻¹ ⊣ i_*` at
`𝒪_X`. -/
@[simp]
theorem inverseImageProjection_c :
    (inverseImageProjection X i).hom.c =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i).unit.app X.sheaf).hom :=
  rfl

end AlgebraicGeometry.RingedSpace

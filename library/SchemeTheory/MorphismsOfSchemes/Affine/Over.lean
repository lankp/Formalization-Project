/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/Over.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute

/-!
# Schemes affine over a base

## Main definitions

* `AlgebraicGeometry.IsAffineHomOver`: the structure morphism of a scheme over `S` is affine.
* `AlgebraicGeometry.AffineOver`: the category of schemes affine over `S`.
* `AlgebraicGeometry.inverseImageStructureMap`: the map `g⁻¹ 𝒪_S ⟶ 𝒪_T` of a morphism `g : T ⟶ S`.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The property of an object over `S` that its structure morphism is affine. -/
abbrev IsAffineHomOver (S : Scheme.{u}) : ObjectProperty (Over S) :=
  fun X ↦ IsAffineHom X.hom

/-- The category of schemes affine over `S`. -/
abbrev AffineOver (S : Scheme.{u}) := (IsAffineHomOver S).FullSubcategory

/-- The map `g⁻¹ 𝒪_S ⟶ 𝒪_T` of a morphism of schemes `g : T ⟶ S`: the adjoint of
`𝒪_S ⟶ g_* 𝒪_T`. -/
noncomputable def inverseImageStructureMap {T S : Scheme.{u}} (g : T ⟶ S) :
    (TopCat.Sheaf.pullback CommRingCat g.base).obj S.sheaf ⟶ T.sheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
    S.sheaf T.sheaf).symm ⟨g.c⟩

end AlgebraicGeometry

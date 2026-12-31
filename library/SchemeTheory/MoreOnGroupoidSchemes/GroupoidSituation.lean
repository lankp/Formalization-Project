/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/GroupoidSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.GroupoidSchemes.Basic

/-!
# Groupoid schemes with a morphism to the scheme of objects

## Main definitions

* `AlgebraicGeometry.FlatLocallyFinitelyPresentedGroupoidSituation`: a groupoid scheme `(U, R, s, t,
  c)` and `g : U' ⟶ U` with `s` and `t` flat and locally of finite presentation and `g` locally of
  finite presentation.
* `AlgebraicGeometry.LocallyOfFiniteTypeGroupoidSituation`: the same with `s`, `t` and `g` locally
  of finite type.

## References

* [Stacks Project, Tag 04LE](https://stacks.math.columbia.edu/tag/04LE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- A groupoid scheme `(U, R, s, t, c)` with `s` and `t` flat and locally of finite presentation,
and a morphism `g : U' ⟶ U` locally of finite presentation. -/
structure FlatLocallyFinitelyPresentedGroupoidSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The groupoid scheme `(U, R, s, t, c, e, i)` over `S`. -/
  groupoid : GroupoidScheme S
  /-- The scheme `U'`. -/
  U' : Scheme.{u}
  /-- The morphism `g : U' ⟶ U`. -/
  g : U' ⟶ groupoid.objects.left
  /-- The source map `s : R ⟶ U` is flat. -/
  [sourceFlat : Flat groupoid.source.left]
  /-- The target map `t : R ⟶ U` is flat. -/
  [targetFlat : Flat groupoid.target.left]
  /-- The source map `s : R ⟶ U` is locally of finite presentation. -/
  [sourceLocallyOfFinitePresentation :
    LocallyOfFinitePresentation groupoid.source.left]
  /-- The target map `t : R ⟶ U` is locally of finite presentation. -/
  [targetLocallyOfFinitePresentation :
    LocallyOfFinitePresentation groupoid.target.left]
  /-- The morphism `g : U' ⟶ U` is locally of finite presentation. -/
  [gLocallyOfFinitePresentation : LocallyOfFinitePresentation g]

attribute [instance]
  FlatLocallyFinitelyPresentedGroupoidSituation.sourceFlat
  FlatLocallyFinitelyPresentedGroupoidSituation.targetFlat
  FlatLocallyFinitelyPresentedGroupoidSituation.sourceLocallyOfFinitePresentation
  FlatLocallyFinitelyPresentedGroupoidSituation.targetLocallyOfFinitePresentation
  FlatLocallyFinitelyPresentedGroupoidSituation.gLocallyOfFinitePresentation

namespace FlatLocallyFinitelyPresentedGroupoidSituation

/-- The fibre product `U' ×_{g, U, t} R`. -/
noncomputable def fiberProduct
    (D : FlatLocallyFinitelyPresentedGroupoidSituation) : Scheme.{u} :=
  pullback D.g D.groupoid.target.left

/-- The morphism `h = s ∘ pr₁ : U' ×_{g, U, t} R ⟶ U`. -/
noncomputable def h
    (D : FlatLocallyFinitelyPresentedGroupoidSituation) :
    D.fiberProduct ⟶ D.groupoid.objects.left :=
  pullback.snd D.g D.groupoid.target.left ≫ D.groupoid.source.left

end FlatLocallyFinitelyPresentedGroupoidSituation

/-- A groupoid scheme `(U, R, s, t, c)` with `s` and `t` locally of finite type, and a morphism `g :
U' ⟶ U` locally of finite type. -/
structure LocallyOfFiniteTypeGroupoidSituation where
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The groupoid scheme `(U, R, s, t, c, e, i)` over `S`. -/
  groupoid : GroupoidScheme S
  /-- The scheme `U'`. -/
  U' : Scheme.{u}
  /-- The morphism `g : U' ⟶ U`. -/
  g : U' ⟶ groupoid.objects.left
  /-- The source map `s : R ⟶ U` is locally of finite type. -/
  [sourceLocallyOfFiniteType : LocallyOfFiniteType groupoid.source.left]
  /-- The target map `t : R ⟶ U` is locally of finite type. -/
  [targetLocallyOfFiniteType : LocallyOfFiniteType groupoid.target.left]
  /-- The morphism `g : U' ⟶ U` is locally of finite type. -/
  [gLocallyOfFiniteType : LocallyOfFiniteType g]

attribute [instance]
  LocallyOfFiniteTypeGroupoidSituation.sourceLocallyOfFiniteType
  LocallyOfFiniteTypeGroupoidSituation.targetLocallyOfFiniteType
  LocallyOfFiniteTypeGroupoidSituation.gLocallyOfFiniteType

namespace LocallyOfFiniteTypeGroupoidSituation

/-- The fibre product `U' ×_{g, U, t} R`. -/
noncomputable def fiberProduct
    (D : LocallyOfFiniteTypeGroupoidSituation) : Scheme.{u} :=
  pullback D.g D.groupoid.target.left

/-- The morphism `h = s ∘ pr₁ : U' ×_{g, U, t} R ⟶ U`. -/
noncomputable def h
    (D : LocallyOfFiniteTypeGroupoidSituation) :
    D.fiberProduct ⟶ D.groupoid.objects.left :=
  pullback.snd D.g D.groupoid.target.left ≫ D.groupoid.source.left

end LocallyOfFiniteTypeGroupoidSituation

end AlgebraicGeometry

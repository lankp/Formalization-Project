/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent

/-!
# The definitions of the adjoint pair `(^*, _*)` on `D_qc`

The data of [GL26, Lemma 2.13]: the category `Sp` of quasi-compact quasi-separated algebraic spaces,
and, on `D_qc` of its objects, the adjunctions `Lf^* ⊣ Rf_*`, the isomorphisms `L(𝟙)^* ≅ 𝟭` and
`d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*` of the derived pullback, and the isomorphisms `R(𝟙)_* ≅ 𝟭` and
`c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` of the derived direct image.  This file holds definitions only;
that they form an adjoint pair of pseudofunctors is `DCAG.Mates.dqcPullPushData`
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Qcqs.lean`),
which is built from them.

## Main definitions

* `DCAG.Mates.Sp`: the category of quasi-compact quasi-separated algebraic spaces.
* `DCAG.Mates.pushSp`: the functor `Rf_*` on `D_qc` for a morphism of `Sp`.
* `DCAG.Mates.adjQc`: the adjunction `Lf^* ⊣ Rf_*` on `D_qc`.
* `DCAG.Mates.pullIdQc`, `DCAG.Mates.pullCompQc`: the isomorphisms
  `L(𝟙)^* ≅ 𝟭` and `d_{f,g}`.
* `DCAG.Mates.pushIdQc`, `DCAG.Mates.pushCompQc`: the isomorphisms
  `R(𝟙)_* ≅ 𝟭` and `c_{f,g}`.
* `DCAG.Mates.instCommShiftPullQc`,
  `DCAG.Mates.instCommShiftPushQc`: the commutation of `Lf^*` and `Rf_*` on
  `D_qc` with the shifts.

## Implementation notes

The unit and the counit of `adjQc` and the components of `pullIdQc` and `pullCompQc` are those of
AxiomMath's adjunction and of its canonical isomorphisms on `D(𝒪)`.  As in [Stacks, Tag 0D6E],
`c_{f,g}` is the isomorphism that `d_{f,g}` determines by the uniqueness of right adjoints: its
conjugate.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemma 2.13.
* [Stacks] The Stacks Project, Tags 07A6, 0D6D and 0D6E.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An algebraic space is **quasi-compact and quasi-separated** (GL26 §2.2): quasi-compact
(Stacks 03E2) and quasi-separated over `ℤ` (Stacks 03BS). -/
def IsQcqs : ObjectProperty (AlgebraicSpaces B S hS) := fun X ↦
  IsQuasiCompactSpace B S hS X.1 ∧ IsQuasiSeparatedSpace X

variable (B S hS) in
/-- **`Sp`** (GL26 Lemma 2.13): the category of quasi-compact quasi-separated algebraic spaces
over the base scheme `S`, a full subcategory of AxiomMath's `AlgebraicSpaces B S hS`.  An
abbreviation, so that the category structure of a full subcategory applies. -/
abbrev Sp : Type (u + 1) := (IsQcqs (B := B) (S := S) (hS := hS)).FullSubcategory

variable {X Y Z : Sp B S hS}

/-- The derived direct image `Rf_* : D_qc(X) ⥤ D_qc(Y)` along a morphism `f` of `Sp`, which is
quasi-compact and quasi-separated (Stacks 073B (1) and 03KR).  An abbreviation, so that the lax
monoidal structure of `pushQc` applies. -/
abbrev pushSp (f : X ⟶ Y) : (Dqc X.obj).FullSubcategory ⥤ (Dqc Y.obj).FullSubcategory :=
  pushQc f.hom
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.obj.2 Y.property.2
      X.property.1 f.hom.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.obj.2
      X.property.2
      f.hom.hom)

/-- The adjunction `Lf^* ⊣ Rf_*` on `D_qc`, for a morphism `f` of `Sp`: its unit and counit are
those of the adjunction on `D(𝒪)` (Stacks 07A6). -/
def adjQc (f : X ⟶ Y) : pullQc f.hom ⊣ pushSp f where
  unit :=
    { app E := ObjectProperty.homMk ((pullPushAdj f.hom).unit.app E.obj)
      naturality _ _ φ := ObjectProperty.hom_ext _ ((pullPushAdj f.hom).unit.naturality φ.hom) }
  counit :=
    { app E := ObjectProperty.homMk ((pullPushAdj f.hom).counit.app E.obj)
      naturality _ _ φ := ObjectProperty.hom_ext _ ((pullPushAdj f.hom).counit.naturality φ.hom) }
  left_triangle_components E :=
    ObjectProperty.hom_ext _ ((pullPushAdj f.hom).left_triangle_components E.obj)
  right_triangle_components E :=
    ObjectProperty.hom_ext _ ((pullPushAdj f.hom).right_triangle_components E.obj)

/-- The isomorphism `L(𝟙)^* ≅ 𝟭` on `D_qc(X)`: its components are those of AxiomMath's canonical
isomorphism on `D(𝒪_X)`. -/
def pullIdQc (X : Sp B S hS) : pullQc (𝟙 X : X ⟶ X).hom ≅ 𝟭 (Dqc X.obj).FullSubcategory :=
  let e := (DerivedPullbackComposition.canonical B S hS).idIso X.obj
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (e.app E.obj))
    fun φ ↦ ObjectProperty.hom_ext _ (e.hom.naturality φ.hom)

/-- The isomorphism `d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*` on `D_qc`: its components are those of
AxiomMath's canonical isomorphism on `D(𝒪)` (Stacks 0D6D). -/
def pullCompQc (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullQc (f ≫ g).hom ≅ pullQc g.hom ⋙ pullQc f.hom :=
  let e := ((DerivedPullbackComposition.canonical B S hS).iso f.hom g.hom (f.hom ≫ g.hom) rfl).symm
  NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (e.app E.obj))
    fun φ ↦ ObjectProperty.hom_ext _ (e.hom.naturality φ.hom)

/-- The isomorphism `R(𝟙)_* ≅ 𝟭` on `D_qc(X)`: the conjugate of the inverse of `L(𝟙)^* ≅ 𝟭`. -/
def pushIdQc (X : Sp B S hS) : pushSp (𝟙 X) ≅ 𝟭 (Dqc X.obj).FullSubcategory :=
  (conjugateIsoEquiv Adjunction.id (adjQc (𝟙 X)) (pullIdQc X)).symm

/-- The isomorphism `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` on `D_qc`: the conjugate of the inverse of
`d_{f,g}` (Stacks 0D6E, by the uniqueness of right adjoints). -/
def pushCompQc (f : X ⟶ Y) (g : Y ⟶ Z) : pushSp (f ≫ g) ≅ pushSp f ⋙ pushSp g :=
  (conjugateIsoEquiv ((adjQc g).comp (adjQc f)) (adjQc (f ≫ g)) (pullCompQc f g)).symm

end DCAG.Mates

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ X)

/-- `Lf^*` on `D_qc` commutes with the shifts: the structure of `Lf^*` on `D(𝒪)`, restricted. -/
instance instCommShiftPullQc : (pullQc f).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc Y) ((Dqc X).ι ⋙ pull f) fun E ↦
    derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E.obj E.property

/-- `Rf_*` on `D_qc` commutes with the shifts: the structure of `Rf_*` on `D(𝒪)`, restricted. -/
instance instCommShiftPushQc (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) : (pushQc f hfqc hfqs).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc Y).ι ⋙ push f) fun E ↦
    qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E.obj E.property

end DCAG.Mates

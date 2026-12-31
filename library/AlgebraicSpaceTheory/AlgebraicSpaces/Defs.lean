/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import SchemeTheory.Descent.LocalProperties.Regular

/-!
# The definitions on algebraic spaces that the statements of [GL26] and [GL26b] use

The vocabulary of the results of [GL26] and [GL26b] stated in `preprints/` from this subject:
the space `|X|` of points of an algebraic space with its topology and the maps `|f|`,
representatives of points by morphisms from spectra of fields, closed points, the spectrum of a
field as an algebraic space, flat, smooth, locally finitely presented, proper, finite type and
quasi-affine morphisms, and regular and Noetherian algebraic spaces.  It holds definitions only;
their API is in the files of their subjects
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`,
`library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/`,
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Smooth.lean`), which import this
one.  Everything is built from AxiomMath's definitions (Stacks 02IS, 03BT, 03BU, 03BY, 025Z, 03E6,
03MK, 03XP, 03ZC) and Mathlib.

## Main definitions

* `DCAG.AlgebraicSpace.Pts`, `DCAG.AlgebraicSpace.instTopologicalSpacePts`,
  `DCAG.AlgebraicSpace.ptsMap`: `|X|`, its topology, and `|f| : |X| → |Y|` (§2.2).
* `DCAG.AlgebraicSpace.Representative` with `space`, `hom`, `point`, `Represents`: a
  representative `t : Spec k ⟶ X` of a point of `|X|`.
* `DCAG.AlgebraicSpace.IsClosedPt`: a closed point of `|X|`.
* `DCAG.AlgebraicSpace.IsFlatHom`, `DCAG.AlgebraicSpace.IsSmoothHom`,
  `DCAG.AlgebraicSpace.IsLocallyOfFinitePresentationHom`: flat, smooth and locally
  finitely presented morphisms of algebraic spaces.
* `DCAG.AlgebraicSpace.IsProperHom`, `DCAG.AlgebraicSpace.IsFiniteTypeHom`,
  `DCAG.AlgebraicSpace.IsQuasiAffineHom`: proper, finite type and quasi-affine morphisms.
* `DCAG.AlgebraicSpace.IsRegularSpace`, `DCAG.AlgebraicSpace.IsNoetherianSpace`,
  `DCAG.AlgebraicSpace.IsQuasiSeparatedSpace`: regular, Noetherian and quasi-separated
  algebraic spaces.
* `DCAG.AlgebraicSpace.fieldSpace`: `Spec k`, with a structure morphism to the base, as an
  algebraic space; `DCAG.AlgebraicSpace.ofHom`: the representative given by a morphism
  `Spec k ⟶ X` (Lemma 2.8).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `|X|`, the set of points of an algebraic space (Stacks 03BT, 03BU): AxiomMath's
`points`.  An abbreviation, so that AxiomMath's API on `points` applies to it as it stands. -/
abbrev Pts (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  points B S hS X.1

/-- The topology on `|X|` (Stacks 03BY): AxiomMath's `pointTopology`. -/
instance instTopologicalSpacePts (X : AlgebraicSpaces B S hS) : TopologicalSpace (Pts X) :=
  pointTopology B S hS X.1

/-- `|f| : |X| → |Y|`: AxiomMath's `pointsMap`.  An abbreviation, so that AxiomMath's API on
`pointsMap` applies to it as it stands. -/
abbrev ptsMap {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Pts X → Pts Y :=
  pointsMap B S hS X.1 f.hom

/-- A representative of a point of `X`: a field `k` (with `Spec k` in the site), a structure
morphism `Spec k ⟶ S` and a section of `X` over `Spec k` (AxiomMath's `FieldValuedPoint`).
By the Yoneda lemma it is a morphism `Spec k ⟶ X` of algebraic spaces, `Representative.hom`.
An abbreviation, so that AxiomMath's API on `FieldValuedPoint` applies to it as it stands. -/
abbrev Representative (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  FieldValuedPoint B S hS X.1

namespace Representative

variable {X : AlgebraicSpaces B S hS}

/-- `Spec k` as an algebraic space over the base (the representable sheaf of `Spec k ⟶ S`,
Stacks 025Z).  An abbreviation, so that it is AxiomMath's `yonedaSpace` for instance search and
for AxiomMath's API. -/
abbrev space (x : Representative X) : AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (x.siteObject B S hS X.1)

/-- The morphism `t : Spec k ⟶ X` of algebraic spaces given by a representative (Yoneda). -/
def hom (x : Representative X) : x.space ⟶ X :=
  ObjectProperty.homMk (yonedaEquiv.symm x.value)

/-- The point `[x] ∈ |X|` of a representative: AxiomMath's `FieldValuedPoint.class`.  An
abbreviation, so that AxiomMath's API on the class of a field-valued point applies to it. -/
abbrev point (x : Representative X) : Pts X :=
  x.class B S hS X.1

/-- `x` represents `p ∈ |X|` (Stacks 03BT): its class is `p`.  An abbreviation, so that it can be
rewritten with and substituted as the equation it is. -/
abbrev Represents (x : Representative X) (p : Pts X) : Prop :=
  x.point = p

end Representative

/-- A **closed point** of `|X|`.  An abbreviation, so that the API on closed sets applies to it
as it stands. -/
abbrev IsClosedPt {X : AlgebraicSpaces B S hS} (p : Pts X) : Prop :=
  IsClosed ({p} : Set (Pts X))

section Properties

variable {X Y : AlgebraicSpaces B S hS}

/-- **Noetherian algebraic space** (Stacks 03EA; GL26 §2.2): AxiomMath's `IsNoetherian`
(quasi-compact, absolutely quasi-separated, étale-locally Noetherian).  An abbreviation: it writes
AxiomMath's property for the space `X` instead of its sheaf. -/
abbrev IsNoetherianSpace (X : AlgebraicSpaces B S hS) : Prop :=
  Space.IsNoetherian B S hS X.1

/-- **Quasi-separated algebraic space** (Stacks 03BS (3)): AxiomMath's `IsAbsolutelyQuasiSeparated`,
quasi-separated over `Spec ℤ`, the terminal scheme, which every big fppf site contains
(`AlgebraicGeometry.BigFppfSite.contains_terminal`). -/
abbrev IsQuasiSeparatedSpace (X : AlgebraicSpaces B S hS) : Prop :=
  Space.IsAbsolutelyQuasiSeparated B S hS X.1

/-- **Proper morphism** of algebraic spaces (Stacks 03ZM): separated, of finite type and
universally closed; AxiomMath's `IsProper`.  An abbreviation: it writes AxiomMath's property for the
morphism `f` of spaces instead of that of sheaves. -/
abbrev IsProperHom (f : X ⟶ Y) : Prop :=
  Space.IsProper B S hS f.hom

/-- **Morphism of finite type** of algebraic spaces (Stacks 03XF(3)): AxiomMath's
`IsFiniteType`.  An abbreviation: it writes AxiomMath's property for the morphism `f` of spaces
instead of that of sheaves. -/
abbrev IsFiniteTypeHom (f : X ⟶ Y) : Prop :=
  Space.IsFiniteType B S hS f.hom

/-- **Quasi-affine morphism** of algebraic spaces (Stacks 03WL): every base change to an affine
scheme is represented by a quasi-affine scheme; AxiomMath's `IsQuasiAffineHom`.  An abbreviation:
it writes AxiomMath's property for the morphism `f` of spaces instead of that of sheaves. -/
abbrev IsQuasiAffineHom (f : X ⟶ Y) : Prop :=
  Space.IsQuasiAffineHom B S hS f.hom

/-- **Flat morphism** of algebraic spaces (Stacks 03MK, 03ML (1), via 03MJ): AxiomMath's
`IsFlat`.  An abbreviation, so that AxiomMath's API on `Space.IsFlat` applies to it as it
stands. -/
abbrev IsFlatHom (f : X ⟶ Y) : Prop :=
  Space.IsFlat B S hS f.hom

/-- **Smooth morphism** of algebraic spaces (Stacks 03ZC (1)): every commutative square of
étale scheme charts of it has a smooth underlying morphism of schemes; AxiomMath's
`Space.IsSmooth`.  An abbreviation, so that AxiomMath's API on `Space.IsSmooth` (Stacks 03ZF and
the stability results) applies to it as it stands. -/
abbrev IsSmoothHom (f : X ⟶ Y) : Prop :=
  Space.IsSmooth B S hS f.hom

/-- **Morphism locally of finite presentation** of algebraic spaces (Stacks 03XP (1)): every
commutative square of étale scheme charts of it has an underlying morphism of schemes locally of
finite presentation; AxiomMath's `Space.IsLocallyOfFinitePresentation`.  An abbreviation, so
that AxiomMath's API applies to it as it stands. -/
abbrev IsLocallyOfFinitePresentationHom (f : X ⟶ Y) : Prop :=
  Space.IsLocallyOfFinitePresentation B S hS f.hom

/-- **Regular algebraic space** (Stacks 03E6, with regularity of schemes, Stacks 02IS): `X` has a
surjective étale atlas by a regular scheme; AxiomMath's `Space.HasEtaleLocalProperty` at
`AlgebraicGeometry.IsRegular`, the form AxiomMath states regularity of algebraic spaces in.  An
abbreviation, so that AxiomMath's API on étale-local properties applies to it as it stands. -/
abbrev IsRegularSpace (X : AlgebraicSpaces B S hS) : Prop :=
  Space.HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsRegular T)

end Properties

end DCAG.AlgebraicSpace

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section FieldSpace

variable (hS) {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The object `(Spec k, σ)` of the big fppf site over the base.  An abbreviation, so that it is
an `Over.mk` for the API of over categories and for unification. -/
abbrev fieldObject : BigFppfOver B S hS :=
  Over.mk (⟨σ⟩ : B.obj hk ⟶ B.obj hS)

/-- `Spec k`, with structure morphism `σ : Spec k ⟶ S`, as an algebraic space.  An abbreviation,
so that it is AxiomMath's `yonedaSpace` for instance search and for AxiomMath's API. -/
abbrev fieldSpace : AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (fieldObject hS hk σ)

variable {hS hk σ}

/-- The representative given by a morphism `t : Spec k ⟶ X` (Yoneda). -/
def ofHom {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X) : Representative X where
  carrier := k
  contained := hk
  toBase := σ
  value := yonedaEquiv t.hom

end FieldSpace

end DCAG.AlgebraicSpace

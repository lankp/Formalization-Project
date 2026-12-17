/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.AlgebraicGeometry.Spaces.Category
import StacksFrontier.AlgebraicGeometry.Spaces.Points
import StacksFrontier.AlgebraicGeometry.Spaces.PointsTopology

/-!
# The definitions on algebraic spaces that the statements of [GL26] use

The vocabulary of the results of [GL26] stated in `Preprints/Spaces/GL26.lean` from this
subject: the space `|X|` of points of an algebraic space with its topology and the maps
`|f|`, representatives of points by morphisms from spectra of fields, closed points, and the
spectrum of a field as an algebraic space.  It holds definitions only; their API is in the files
of their subjects (`FourierMukai/Statements/Notions.lean`,
`FourierMukai/AlgebraicSpace/Points/`), which import this one.  Everything is built from
AxiomMath's definitions (Stacks 03BT, 03BU, 03BY, 025Z) and Mathlib.

## Main definitions

* `RelativeFM.Spaces.Statements.Pts`, `RelativeFM.Spaces.Statements.ptsTopology`,
  `RelativeFM.Spaces.Statements.ptsMap`: `|X|`, its topology, and `|f| : |X| → |Y|` (§2.2).
* `RelativeFM.Spaces.Statements.Representative` with `space`, `hom`, `point`, `Represents`: a
  representative `t : Spec k ⟶ X` of a point of `|X|`.
* `RelativeFM.Spaces.Statements.IsClosedPt`: a closed point of `|X|`.
* `RelativeFM.Spaces.Points.fieldSpace`: `Spec k`, with a structure morphism to the base, as an
  algebraic space; `RelativeFM.Spaces.Points.ofHom`: the representative given by a morphism
  `Spec k ⟶ X` (Lemma 2.8).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace RelativeFM.Spaces.Statements

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `|X|`, the set of points of an algebraic space (Stacks 03BT, 03BU): AxiomMath's
`points`. -/
abbrev Pts (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  points B S hS X.1

/-- The topology on `|X|` (Stacks 03BY): AxiomMath's `pointTopology`. -/
instance ptsTopology (X : AlgebraicSpaces B S hS) : TopologicalSpace (Pts X) :=
  pointTopology B S hS X.1

/-- `|f| : |X| → |Y|`: AxiomMath's `pointsMap`. -/
abbrev ptsMap {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Pts X → Pts Y :=
  pointsMap B S hS X.1 f.hom

/-- A representative of a point of `X`: a field `k` (with `Spec k` in the site), a structure
morphism `Spec k ⟶ S` and a section of `X` over `Spec k` (AxiomMath's `FieldValuedPoint`).
By the Yoneda lemma it is a morphism `Spec k ⟶ X` of algebraic spaces, `Representative.hom`. -/
abbrev Representative (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  FieldValuedPoint B S hS X.1

namespace Representative

variable {X : AlgebraicSpaces B S hS}

/-- `Spec k` as an algebraic space over the base (the representable sheaf of `Spec k ⟶ S`,
Stacks 025Z). -/
abbrev space (x : Representative X) : AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (x.siteObject B S hS X.1)

/-- The morphism `t : Spec k ⟶ X` of algebraic spaces given by a representative (Yoneda). -/
def hom (x : Representative X) : x.space ⟶ X :=
  ObjectProperty.homMk (yonedaEquiv.symm x.value)

/-- The point `[x] ∈ |X|` of a representative. -/
abbrev point (x : Representative X) : Pts X :=
  x.class B S hS X.1

/-- `x` represents `p ∈ |X|` (Stacks 03BT): its class is `p`. -/
abbrev Represents (x : Representative X) (p : Pts X) : Prop :=
  x.point = p

end Representative

/-- A **closed point** of `|X|`. -/
abbrev IsClosedPt {X : AlgebraicSpaces B S hS} (p : Pts X) : Prop :=
  IsClosed ({p} : Set (Pts X))

end RelativeFM.Spaces.Statements

namespace RelativeFM.Spaces.Points

open RelativeFM.Spaces.Statements

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section FieldSpace

variable (hS) {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The object `(Spec k, σ)` of the big fppf site over the base. -/
abbrev fieldObject : BigFppfOver B S hS :=
  Over.mk (⟨σ⟩ : B.obj hk ⟶ B.obj hS)

/-- `Spec k`, with structure morphism `σ : Spec k ⟶ S`, as an algebraic space. -/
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

end RelativeFM.Spaces.Points

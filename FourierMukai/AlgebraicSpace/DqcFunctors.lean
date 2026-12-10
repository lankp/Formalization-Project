/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Functors
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectImage
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedTensorClosed
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre

/-!
# The derived functors on `D_qc` of an algebraic space

For an algebraic space `X`, `D_qc(X)` is a triangulated subcategory of `D(𝒪_X)`, and the derived
pullback, the derived tensor product and, for a quasi-compact quasi-separated morphism, the
derived pushforward preserve it.  This file records these facts, which are AxiomMath theorems,
and the functors between the categories `D_qc` they give.

## Main definitions

* `pullQc`: `Lf^* : D_qc(X) ⥤ D_qc(Y)` for `f : Y ⟶ X` (Stacks 08F4).
* `tensorQc`: `E ⊗^L - : D_qc(X) ⥤ D_qc(X)` for `E ∈ D_qc(X)` (Stacks 08F5).
* `pushQc`: `Rf_* : D_qc(X) ⥤ D_qc(Y)` for `f : X ⟶ Y` quasi-compact and quasi-separated
  (Stacks 08FA).

## Main results

* `Dqc_isTriangulated`: `D_qc(X)` is a triangulated subcategory of `D(𝒪_X)` (Stacks 06UQ).

## References

* [Stacks, Tags 06UQ, 08F4, 08F5, 08FA]
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D_qc(X)` is a triangulated subcategory of `D(𝒪_X)` (Stacks 06UQ): AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`. -/
theorem Dqc_isTriangulated (X : AlgebraicSpaces B S hS) : (Dqc X).IsTriangulated :=
  isTriangulated_quasicoherentDerivedCategory B S hS X.1 X.2

/-- The derived pullback `Lf^* : D_qc(X) ⥤ D_qc(Y)` along `f : Y ⟶ X`, which preserves `D_qc` by
AxiomMath's `AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`
(Stacks 08F4). -/
def pullQc {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  (Dqc Y).lift ((Dqc X).ι ⋙ pull f) fun E =>
    derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E.obj E.property

/-- The derived tensor product `E ⊗^L - : D_qc(X) ⥤ D_qc(X)` with `E ∈ D_qc(X)`, which preserves
`D_qc` by AxiomMath's `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`
(Stacks 08F5). -/
def tensorQc {X : AlgebraicSpaces B S hS} (E : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).lift ((Dqc X).ι ⋙ (tensor X).obj E.obj) fun F =>
    qcohDerived_smallEtaleDerivedTensor X E.obj F.obj E.property F.property

/-- The derived pushforward `Rf_* : D_qc(X) ⥤ D_qc(Y)` along a quasi-compact quasi-separated
`f : X ⟶ Y`, which preserves `D_qc` by AxiomMath's
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj` (Stacks 08FA, part (1)). -/
def pushQc {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  (Dqc Y).lift ((Dqc X).ι ⋙ push f) fun E =>
    qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E.obj E.property

end RelativeFM.Spaces

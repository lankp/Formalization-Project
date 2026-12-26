/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectImage
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre

/-!
# The definitions of the derived pullback and direct image on `D_qc`

The derived pullback along a morphism of algebraic spaces and the derived direct image along a
quasi-compact quasi-separated one, as functors between the categories `D_qc`.  This file holds
definitions only; their API is in `FourierMukai/AlgebraicSpace/DqcFunctors/Basic.lean`, which
imports it.

## Main definitions

* `FourierMukai.AlgebraicSpace.Dqc_isTriangulated`: `D_qc(X)` is triangulated, an instance.
* `FourierMukai.AlgebraicSpace.pullQc`: `Lf^*` on `D_qc`.
* `FourierMukai.AlgebraicSpace.pushQc`: `Rf_*` on `D_qc`.

## References

* [Stacks, Tags 08F4 and 08FA]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D_qc(X)` is a triangulated subcategory of `D(𝒪_X)` (Stacks 06UQ): AxiomMath's
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`. -/
instance Dqc_isTriangulated (X : AlgebraicSpaces B S hS) : (Dqc X).IsTriangulated :=
  isTriangulated_quasicoherentDerivedCategory B S hS X.1 X.2

/-- The derived pullback `Lf^* : D_qc(X) ⥤ D_qc(Y)` along `f : Y ⟶ X`, which preserves `D_qc` by
AxiomMath's `AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`
(Stacks 08F4). -/
def pullQc {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  (Dqc Y).lift ((Dqc X).ι ⋙ pull f) fun E ↦
    derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E.obj E.property

/-- The derived pushforward `Rf_* : D_qc(X) ⥤ D_qc(Y)` along a quasi-compact quasi-separated
`f : X ⟶ Y`, which preserves `D_qc` by AxiomMath's
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj` (Stacks 08FA, part (1)). -/
def pushQc {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  (Dqc Y).lift ((Dqc X).ι ⋙ push f) fun E ↦
    qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E.obj E.property

end FourierMukai.AlgebraicSpace

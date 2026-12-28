/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

/-!
# Global functions of a scheme over a field

The ring map from the base field to the global functions of a scheme over it.

## Main definitions

* `AlgebraicGeometry.Scheme.baseFieldToGlobalFunctions`: the ring map $k \to \Gamma(X, \mathcal
  O_X)$ of a scheme $f : X \to \operatorname{Spec} k$ over a field: the map on global functions of
  $f$ after $k = \Gamma(\operatorname{Spec} k, \mathcal O)$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The ring map $k \to \Gamma(X, \mathcal O_X)$ of a scheme $f : X \to \operatorname{Spec} k$
over a field: the map on global functions of $f$ after $k = \Gamma(\operatorname{Spec} k,
\mathcal O)$. -/
def baseFieldToGlobalFunctions :
    k →+* (structureSheafRing X.toRingedSpace).obj.obj (op ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom

end AlgebraicGeometry.Scheme

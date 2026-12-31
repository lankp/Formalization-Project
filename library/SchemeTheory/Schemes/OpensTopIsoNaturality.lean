/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/OpensTopIsoNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Naturality of the global sections of an open subscheme

For opens `U ≤ V` of a scheme `X`, the restriction `Γ(X, V) ⟶ Γ(X, U)` is the map on global sections
of the inclusion of open subschemes.

## Main results

* `AlgebraicGeometry.opens_topIso_naturality`
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The identification of the sections on an open with the global sections of the corresponding
open subscheme is natural in the open. -/
lemma opens_topIso_naturality {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    V.topIso.inv ≫ (X.homOfLE h).appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE h).op := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom]
  exact (congrArg _ (X.presheaf.map_comp _ _).symm).trans (X.presheaf.map_comp _ _).symm

end AlgebraicGeometry

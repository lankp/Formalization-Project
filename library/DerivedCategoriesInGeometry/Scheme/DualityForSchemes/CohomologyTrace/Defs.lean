/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPushforward.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.QcqsTrace

/-!
# The trace of an affine morphism on cohomology sheaves

## Main definitions

* `DCAG.Duality.cohomologyTrace`: the trace $g_*H^m(g^!E) \to H^m(E)$ of an affine morphism `g`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory DerivedCategory

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {V W : Scheme.{u}} (g : V ⟶ W) [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace V]
  [QuasiSeparatedSpace V] [IsAffineHom g]

/-- The trace $g_*H^m(g^!E) \to H^m(E)$ of an affine morphism `g`: the inverse of the isomorphism
$H^m(\mathbf{R}g_*g^!E) \to g_*H^m(g^!E)$ followed by $H^m$ of the trace
$\mathbf{R}g_*g^!E \to E$. -/
def cohomologyTrace (E : quasiCoherentDerivedCategory W) (m : ℤ) :
    (Scheme.Modules.pushforward g).obj (cohomologySheaf ((properShriek g).obj E).obj m) ⟶
      cohomologySheaf E.obj m :=
  inv ((cohomologyPushforwardMap g m).app ((properShriek g).obj E).obj) ≫
    (homologyFunctor W.Modules m).map ((qcqsTrace g).app E).hom

end DCAG.Duality

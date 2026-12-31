/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactQuasiSeparated.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChange

/-!
# The right adjoint of the direct image

The right adjoint of the derived direct image on `D_qc` along a quasi-compact and quasi-separated
morphism.

## Main definitions

* `Duality.upperTimes`: `f^× : D_qc(Y) ⥤ D_qc(X)` (GL26 `sec:duality_functors`): the right adjoint
  of `Rf_* : D_qc(X) ⥤ D_qc(Y)` (Stacks 0E55), AxiomMath's
  `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint`.
* `Duality.upperTimesAdj`: the adjunction `Rf_* ⊣ f^×` on `D_qc`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.Duality

/-- **`f^× : D_qc(Y) ⥤ D_qc(X)`** (GL26 `sec:duality_functors`): the right adjoint of
`Rf_* : D_qc(X) ⥤ D_qc(Y)` (Stacks 0E55), AxiomMath's
`AlgebraicGeometry.Space.quasicoherentDerivedRightAdjoint`.  An abbreviation, so that AxiomMath's
results on that functor apply to it as they stand. -/
abbrev upperTimes {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f) :
    (Dqc Y).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  quasicoherentDerivedRightAdjoint f hf.srcQc hf.srcQs hf.tgtQs

/-- The adjunction `Rf_* ⊣ f^×` on `D_qc`; its counit is the trace map (Stacks 0E5K).  AxiomMath's
`AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointAdjunction`, an abbreviation, so that
AxiomMath's results on that adjunction apply to it as they stand. -/
abbrev upperTimesAdj {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f) :
    pushQc f hf.qc hf.qs ⊣ upperTimes f hf :=
  quasicoherentDerivedRightAdjointAdjunction f hf.srcQc hf.srcQs hf.tgtQs
    hf.qc hf.qs

end DCAG.Duality

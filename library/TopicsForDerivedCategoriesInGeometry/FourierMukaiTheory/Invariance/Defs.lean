/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
public import TriangulatedCategories.Defs

/-!
# Fourier–Mukai kernels on bounded coherent objects

Let `Y₁` and `Y₂` be algebraic spaces over `S'` and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The kernel `E`
induces a Fourier–Mukai equivalence if its integral transform `Φ_E` restricts to an equivalence
`D^b_coh(Y₁) ≌ D^b_coh(Y₂)`; then `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners, given by `E`.

## Main definitions

* `DCAG.Invariance.IsFourierMukaiKernel`.
* `DCAG.Invariance.perfTransform`: the integral transform on perfect objects, when it
  preserves them.

## References

* [GL26b, Section 2]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.CategoricalPreliminaries

namespace DCAG.Invariance

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS}

/-- **`Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by `E`** ([GL26b, Section 2]): the object
`E` lies in `D^b_coh(Y₁ ×_{S'} Y₂)`, and its integral transform `Φ_E` restricts to an equivalence
`D^b_coh(Y₁) ≌ D^b_coh(Y₂)`.  [GL26b] makes the definition for `Y₁` and `Y₂` proper and flat over a
Noetherian `S'`; these are hypotheses of the results. -/
structure IsFourierMukaiKernel (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (E : D B S hS (pullback f₁ f₂)) :
    Prop where
  /-- The kernel is bounded with coherent cohomology. -/
  dbCoh : DbCoh _ E
  /-- The transform restricts to an equivalence on bounded coherent objects. -/
  isEquivalenceOn : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)

section PerfTransform

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z)
  {K : D B S hS (pullback f₁ f₂)} (hperf : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P))

/-- `Φ_K` as a functor `Perf(Y₁) ⥤ Perf(Y₂)`, when it preserves perfect objects. -/
def perfTransform : (Perf Y₁).FullSubcategory ⥤ (Perf Y₂).FullSubcategory :=
  (Perf Y₂).lift ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K) fun P ↦ hperf P.obj P.property

end PerfTransform

end DCAG.Invariance

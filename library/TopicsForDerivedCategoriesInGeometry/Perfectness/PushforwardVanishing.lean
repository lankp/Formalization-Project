/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.ProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# Morphisms that vanish on direct images

Let `f : X' ⟶ X` be a quasi-compact and quasi-separated morphism of algebraic spaces and let
`h : M ⟶ 𝒪_X` be a morphism in `D_qc(X)` whose composite with `𝒪_X ⟶ Rf_* 𝒪_{X'}` vanishes.  By
adjunction `Lf^* h = 0`, so by the projection formula `h ⊗ Rf_* K = 0` for every `K ∈ D_qc(X')`.
For the closed immersion `Spec R ⧸ I ⟶ Spec R` this is the step from the vanishing of `h` modulo
`I` to its vanishing on the complexes of `R ⧸ I`-modules.

## Main results

* `DCAG.Perfectness.pull_map_eq_zero_of_comp_unit_eq_zero`: `Lf^* h = 0`.
* `DCAG.Perfectness.tensor_push_map_eq_zero`: `Rf_* K ⊗ h = 0`.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS} (f : X' ⟶ X)

/-- If `h : M ⟶ N` vanishes in `Rf_* Lf^* N`, then `Lf^* h = 0`. -/
theorem pull_map_eq_zero_of_comp_unit_eq_zero {M N : D B S hS X} (h : M ⟶ N)
    (h0 : h ≫ (pullPushAdj f).unit.app N = 0) : (pull f).map h = 0 := by
  apply ((pullPushAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero,
    ← h0]
  exact ((pullPushAdj f).unit.naturality h).symm

/-- **Vanishing on direct images**: if `h : M ⟶ N` in `D_qc(X)` vanishes in `Rf_* Lf^* N`, then
`Rf_* K ⊗^L h = 0` for every `K ∈ D_qc(X')` (Stacks 08IN). -/
theorem tensor_push_map_eq_zero (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) {M N : D B S hS X} (hN : Dqc X N) (h : M ⟶ N)
    (h0 : h ≫ (pullPushAdj f).unit.app N = 0) {K : D B S hS X'} (hK : Dqc X' K) :
    ((tensor X).obj ((push f).obj K)).map h = 0 := by
  have := isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs K hK N hN
  have : ((tensor X').obj K).PreservesZeroMorphisms :=
    let T := smallEtaleDerivedTensorProduct B S hS X'
    let _ := T.commShift_right K
    have := T.exact_right K
    Functor.IsTriangulated.instPreservesZeroMorphisms (F := T.tensor.obj K)
  have h1 : ((tensor X).obj ((push f).obj K)).map h ≫ smallEtaleProjectionFormulaMap B S hS f K N
      = 0 := by
    rw [BaseChange.smallEtaleProjectionFormulaMap_naturality_right,
      pull_map_eq_zero_of_comp_unit_eq_zero f h h0, Functor.map_zero, Functor.map_zero,
      Limits.comp_zero]
  rw [← Category.comp_id (((tensor X).obj ((push f).obj K)).map h),
    ← IsIso.hom_inv_id (smallEtaleProjectionFormulaMap B S hS f K N), reassoc_of% h1,
      Limits.zero_comp]

end DCAG.Perfectness

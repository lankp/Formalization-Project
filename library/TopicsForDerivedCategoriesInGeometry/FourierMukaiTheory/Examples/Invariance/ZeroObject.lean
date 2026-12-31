/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.BoundedBelow
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Compact
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.InducedEquivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Non-vacuity of the statements of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/` (GL26 Remarks 2.6,
2.7)

Every hypothesis-carrying notion of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/` is satisfiable.

* `homBoundedBelow P`, `homologicallyFinite P` (`Intrinsic.lean`): a zero object has both
  properties (`homBoundedBelow_of_isZero`, `homologicallyFinite_of_isZero`).
* `genAisle G`, `approximable G P` (`Approximable.lean`): a zero object lies in `genAisle G`
  (`genAisle_of_isZero`) and every object of `P` is approximable by `P` modulo the aisle of `G`
  (`approximable_of_mem`).  The two hypotheses of `approximable_iff_minusC` on a `t`-structure
  (`G ∈ t^{≤ b}`, `genCoaisle G ⊆ t^{≥ A}`) hold for the standard `t`-structure of
  `D_{qc,|X|}(X)` and a compact generator `G`, `X` quasi-compact quasi-separated (the proof of
  `approximable_iff_isPseudoCoherent_univ`); the functors of `approximable_map_iff` include the
  identity.
* A compact generator of `D_qc(X)` exists for `X` quasi-compact quasi-separated
  (`RelativelyQuasiPerfect.exists_isCompactGeneratorQc`), so the hypotheses of
  `approximable_iff_isPseudoCoherent` and `isCompactGeneratorQc_map` are satisfiable.
* "`Φ` restricts to an equivalence `P → Q`" (`CategoricalPreliminaries.IsEquivalenceOn`), "`Φ` is an
  equivalence", "`Φ` commutes with shifts", "`Φ` is exact", "`Φ` preserves coproducts": the identity
  functor of `D_qc(Y)` (`CategoricalPreliminaries.isEquivalenceOn_id`; Mathlib's instances for `𝟭`).
  So the hypotheses of `isEquivalenceOn_perf_of_isEquivalence`,
  `isEquivalence_of_isEquivalenceOn_perf`, `isEquivalenceOn_dminusCoh_of_isEquivalence`,
  `isEquivalenceOn_dbCoh_of_dminusCoh`, `isEquivalenceOn_perf_of_dbCoh` and `isEquivalenceOn_tfae`
  hold for `Y₁ = Y₂` Noetherian and `Φ = 𝟭` (`nonVacuity_isEquivalenceOn_tfae`); Noetherian
  algebraic spaces exist (`setup_hypotheses_satisfiable`).
* `homologicallyFinite_of_perf`, `perf_of_homologicallyFinite` (`Perfect.lean`): a zero object is
  perfect, lies in `D^b_coh` and is homologically finite (`homologicallyFinite_of_isZero`).
* **Remark 2.7** (`isRelPerfOver_of_isEquivalenceOn`): proper morphisms of Noetherian algebraic
  spaces exist (identities), the zero kernel lies in `D^-_coh` (`dminusCoh_of_isZero`), and "`Φ_K`
  induces an equivalence on `𝒮`" is satisfiable as a notion
  (`CategoricalPreliminaries.isEquivalenceOn_id`); no kernel inducing an equivalence is constructed
  here.  It uses GL26 Remark 2.6 and Corollary 1.4
  (`BaseChange.isRelativelyPerfect_iff_transformOver_preserves`).
* GL26 Lemma 6.1 (`BaseChange.exists_isGE_iff_forall_shift_hom_eq_zero`) and the closed-point step
  of GL26 Theorem 1.3 (`BaseChange.exists_representative_isPseudoCoherent_push_structureDerived`)
  are theorems, used by name.

## Main results

* `DCAG.Examples.homBoundedBelow_of_isZero`: a zero object is bounded below relative to
  every `P`.
* `DCAG.Examples.homologicallyFinite_of_isZero`: a zero object is homologically finite
  relative to every `P`.
* `DCAG.Examples.genAisle_of_isZero`: a zero object lies in `genAisle G`.
* `DCAG.Examples.approximable_of_mem`: an object of `P` is approximable by `P` modulo the
  aisle of every `G` (the triangle `E → E → 0 → E[1]`).
* `DCAG.Examples.nonVacuity_isEquivalenceOn_tfae`: non-vacuity of Remark 2.6: the identity
  functor of `D_qc(Y)` is an equivalence and restricts to an equivalence on `D^-_coh`, `D^b_coh`
  and `Perf`.

## References

* [GL26] Remark 2.6, Lemma 6.1, Theorem 1.3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.Invariance

open DCAG.AlgebraicSpace

open DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard

section Categorical

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]

/-- A zero object is bounded below relative to every `P`. -/
theorem homBoundedBelow_of_isZero (P : ObjectProperty C) {X : C} (hX : IsZero X) :
    homBoundedBelow P X :=
  fun _ _ ↦ ⟨0, fun _ _ g ↦ hX.eq_of_tgt g 0⟩

/-- A zero object is homologically finite relative to every `P`. -/
theorem homologicallyFinite_of_isZero (P : ObjectProperty C) {E : C} (hE : IsZero E) :
    homologicallyFinite P E :=
  fun _ _ ↦ ⟨0, fun t _ g ↦ ((shiftFunctor C t).map_isZero hE).eq_of_src g 0⟩

end Categorical

section Triangulated

open CategoryTheory.Pretriangulated
open scoped ZeroObject

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- A zero object lies in `genAisle G`. -/
theorem genAisle_of_isZero (G : C) {F : C} (hF : IsZero F) : genAisle G F :=
  fun _ _ f ↦ hF.eq_of_src f 0

/-- An object of `P` is approximable by `P` modulo the aisle of every `G` (the triangle
`E → E → 0 → E[1]`). -/
theorem approximable_of_mem (G : C) {P : ObjectProperty C} {E : C} (hE : P E) :
    approximable G P E := fun n ↦
  ⟨E, 0, 𝟙 E, 0, 0, contractible_distinguished E, hE,
    genAisle_of_isZero G ((shiftFunctor C (-n)).map_isZero (isZero_zero C))⟩

end Triangulated

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Remark 2.6**: the identity functor of `D_qc(Y)` is an equivalence and
restricts to an equivalence on `D^-_coh`, `D^b_coh` and `Perf`. -/
theorem nonVacuity_isEquivalenceOn_tfae (Y : AlgebraicSpaces B S hS) :
    (𝟭 (Dqc Y).FullSubcategory).IsEquivalence ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory ↦ DminusCoh Y A.obj)
        (fun A : (Dqc Y).FullSubcategory ↦ DminusCoh Y A.obj) (𝟭 _) ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory ↦ DbCoh Y A.obj)
        (fun A : (Dqc Y).FullSubcategory ↦ DbCoh Y A.obj) (𝟭 _) ∧
      IsEquivalenceOn (fun A : (Dqc Y).FullSubcategory ↦ Perf Y A.obj)
        (fun A : (Dqc Y).FullSubcategory ↦ Perf Y A.obj) (𝟭 _) :=
  ⟨inferInstance, isEquivalenceOn_id _, isEquivalenceOn_id _, isEquivalenceOn_id _⟩

end DCAG.Examples

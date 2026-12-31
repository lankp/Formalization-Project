/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Descent
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Bounded
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# GL26 Proposition 6.8: integral transforms preserving `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Proposition 6.8** (`prop:preservation_of_dbcoh`).  Let `S` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S` proper morphisms of algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the
projections.  For a pseudo-coherent `E ∈ D_qc(Y₁ ×_S Y₂)` the following are equivalent:
(1) `E` is `p₁`-perfect; (2) `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.

## Main results

* `transformOver_preserves_dbCoh_of_isRelativelyPerfect`: **(1) ⇒ (2)**, from theorems of AxiomMath.
  Proof: `E ⊗^L Lp₁^*A ∈ D^b_coh(Y₁ ×_S Y₂)` for `A ∈ D^b_coh(Y₁)` (bounded because `E` is
  `p₁`-perfect, pseudo-coherent because `E` and `Lp₁^*A` are, Stacks 08H4 and 09J9), and `R(p₂)_*`
  preserves `D^b_coh` because `p₂` is proper (Stacks 08GK).
* `dbCoh_tensorObj_pull`: the first step.

**(2) ⇒ (1)** and the equivalence, Proposition 6.8 as stated, are in
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/BoundedCoherent/Converse.lean`
(`isRelativelyPerfect_of_transformOver_preserves_dbCoh`,
`isRelativelyPerfect_iff_transformOver_preserves_dbCoh`), from Theorem 1.3
(`thm:stacky_all_coincide`), Lemma 5.4 (`lem:neeman2023cor5_10`) and Lemma 6.1
(`lem:boundedness_via_coaisle`, `BaseChange.exists_isGE_iff_hom_shift_eq_zero`).

In the statement, `Φ_E` is `transformOver f₁ f₂ E`, `p₁`-perfect is
`IsRelativelyPerfect (pullback.fst f₁ f₂) E` and `D^b_coh` is `DbCoh`.

## Implementation notes

The proof of `transformOver_preserves_dbCoh_of_isRelativelyPerfect` uses
`RelativelyQuasiPerfect.isPseudoCoherent_tensorObj` and `dbCoh_push_of_isProper`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/BaseChange/BoundedCoherent/Coherent.lean`) and
AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` and
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback` (Stacks 08H4).

## References

* [GL26] Proposition 6.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08GK, 08H4, 09J9.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Lp₁^*A ⊗^L E ∈ D^b_coh(Y₁ ×_S Y₂)`** for `A ∈ D^b_coh(Y₁)` and a pseudo-coherent,
`p₁`-perfect `E`: the tensor product is bounded because `E` is `p₁`-perfect, and pseudo-coherent
because pullbacks and tensor products of pseudo-coherent complexes are ([Stacks, Tags 08H4,
09J9]). -/
theorem dbCoh_tensorObj_pull {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {E : D B S hS (pullback f₁ f₂)} (hEpc : AlgebraicSpace.IsPseudoCoherent _ E)
    (hrel : RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E)
    {A : D B S hS Y₁} (hA : DbCoh Y₁ A) :
    DbCoh (pullback f₁ f₂) (tensorObj ((pull (pullback.fst f₁ f₂)).obj A) E) := by
  exact ⟨Perfectness.dbqc_of_iso (((tensorBraiding _).app E).app _) (hrel.2 A hA.1),
    RelativelyQuasiPerfect.isPseudoCoherent_tensorObj
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ A hA.2) hEpc⟩

/-- **Proposition 6.8, (1) ⇒ (2)** (`prop:preservation_of_dbcoh`).  Let `S'` be a Noetherian
algebraic space, `f_i : Y_i ⟶ S'` proper and `E ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent.  If `E` is
`p₁`-perfect, then `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.
-/
theorem transformOver_preserves_dbCoh_of_isRelativelyPerfect
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (_hEq : Dqc _ E)
    (hEpc : AlgebraicSpace.IsPseudoCoherent _ E)
    (hrel : RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E)
    (A : D B S hS Y₁) (hA : DbCoh Y₁ A) : DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) := by
  have hY₁ : IsNoetherianSpace Y₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ : IsNoetherianSpace Y₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  exact dbCoh_push_of_isProper (pullback.snd f₁ f₂) hY₂
    (isProperHom_snd hf₁)
    (dbCoh_tensorObj_pull f₁ f₂ hEpc hrel hA)

end DCAG.BaseChange

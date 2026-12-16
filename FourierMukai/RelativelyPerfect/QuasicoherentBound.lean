/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.CohomologyDevissage
import FourierMukai.Perfectness.Affine
import FourierMukai.RelativelyPerfect.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedTensorClosed
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentSheavesProperties

/-!
# Relative perfectness tested on quasi-coherent modules

GL26, **Remark 4.2 (3)** (`rmk:relative_perfects3`): for a morphism `f : Y ⟶ X` of algebraic
spaces, an object `E ∈ D_qc(Y)` is `f`-perfect if and only if there is one interval `[a, b]`
outside which the cohomology sheaves of `E ⊗^L Lf^*M` vanish, for every quasi-coherent
`𝒪_X`-module `M`.

## Main results

* `RelativeFM.Spaces.isRelativelyPerfect_iff_exists_bounds`: Remark 4.2 (3).
* `RelativeFM.Spaces.Dbqc_isTriangulated`: `D^b_qc(X)` is a triangulated subcategory of `D(X)`.
* `RelativeFM.Spaces.dbqc_singleFunctor_obj`: a quasi-coherent module placed in one degree lies in
  `D^b_qc(X)`.

## Implementation notes

The two directions are those of GL26.

* If `E` is `f`-perfect and no interval works, choose for each `n` a quasi-coherent `M_n` with
  cohomology of `E ⊗^L Lf^*M_n` outside `[-n, n]`.  The direct sum `M = ⊕ M_n` is quasi-coherent
  (Stacks 03M1), so `E ⊗^L Lf^*M` is bounded, by an interval `[a, b]`.  Each `M_n` is a retract
  of `M`, so the cohomology of `E ⊗^L Lf^*M_n` vanishes outside `[a, b]` too, which fails for
  `n > max(|a|, |b|)`.
* If an interval works, every `B ∈ D^b_qc(X)` is built, by finitely many extensions, from its
  shifted cohomology sheaves (`DerivedCategory.prop_map_obj_of_isGE_of_isLE`, Stacks 08J5), and
  `E ⊗^L Lf^*(-)` is triangulated with `D^b_qc(Y)` a triangulated subcategory.

## References

* [GL26] Remark 4.2 (3)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 08J5](https://stacks.math.columbia.edu/tag/08J5)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- `D^b_qc(X)` is a triangulated subcategory of `D(X)`: AxiomMath's
`DerivedCategoryB.derivedCategoryBBounded_isTriangulated` for the weak Serre subcategory of
quasi-coherent modules (Stacks 03M1). -/
theorem Dbqc_isTriangulated (X : AlgebraicSpaces B S hS) : (Dbqc X).IsTriangulated :=
  DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite X)

/-- A quasi-coherent `𝒪_X`-module placed in a single degree lies in `D^b_qc(X)`. -/
theorem dbqc_singleFunctor_obj {M : Space.Modules.{u, u} B S hS X.1 X.2} (hM : qcoh X M) (n : ℤ) :
    Dbqc X ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj M) :=
  (Perfectness.dbqc_iff _).2 ⟨⟨n, n,
    (inferInstance : ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
      M).IsGE n),
    (inferInstance : ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
      M).IsLE n)⟩,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _ (isWeakSerre_isQuasicoherentOnSite X) n
      hM⟩

/-- The cohomology sheaves of `E ⊗^L Lf^*M`, for an `𝒪_X`-module `M` placed in degree `0`. -/
abbrev homologyTensorPullSingle (f : Y ⟶ X) (E : D B S hS Y)
    (M : Space.Modules.{u, u} B S hS X.1 X.2) (j : ℤ) : Space.Modules.{u, u} B S hS Y.1 Y.2 :=
  (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
    (tensorObj E ((pull f).obj
      ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)))

/-- The cohomology of `E ⊗^L Lf^*N` at a direct summand `N` of `M` vanishes where that of
`E ⊗^L Lf^*M` does. -/
theorem isZero_homologyTensorPullSingle_of_retract (f : Y ⟶ X) (E : D B S hS Y)
    {N M : Space.Modules.{u, u} B S hS X.1 X.2} (r : Retract N M) (j : ℤ)
    (h : IsZero (homologyTensorPullSingle f E M j)) :
    IsZero (homologyTensorPullSingle f E N j) := by
  let G := DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0 ⋙ pull f ⋙
    (tensor Y).obj E ⋙ DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j
  have hr : Retract (G.obj N) (G.obj M) := r.map G
  have : Mono hr.i := hr.splitMono.mono
  exact IsZero.of_mono hr.i h

/-- An integer outside `[-n, n]`, for `n = |a| + |b| + 1`, lies outside `[a, b]`. -/
private theorem lt_or_gt_of_not_mem_Icc {a b j : ℤ} {n : ℕ} (hn : (n : ℤ) = |a| + |b| + 1)
    (hj : j ∉ Set.Icc (-(n : ℤ)) n) : j < a ∨ b < j := by
  have := neg_abs_le a
  have := le_abs_self b
  have := abs_nonneg a
  have := abs_nonneg b
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj
  lia

/-- The direction `⇒` of Remark 4.2 (3): for an `f`-perfect `E`, one interval bounds the
cohomology of `E ⊗^L Lf^*M` for every quasi-coherent `M`.  Otherwise choose, for each `n`, a
quasi-coherent `M_n` with cohomology of `E ⊗^L Lf^*M_n` outside `[-n, n]`; the direct sum
`⊕ M_n` is quasi-coherent (Stacks 03M1, AxiomMath's
`isClosedUnderColimitsOfShape_quasicoherentSheaves_of_essentiallySmall`), so `E ⊗^L Lf^*(⊕ M_n)`
lies in some `[a, b]`, and so does each `E ⊗^L Lf^*M_n`, a retract of it. -/
theorem exists_bounds_of_isRelativelyPerfect (f : Y ⟶ X) {E : D B S hS Y}
    (hE : IsRelativelyPerfect f E) :
    ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M →
      ∀ j ∉ Set.Icc a b, IsZero (homologyTensorPullSingle f E M j) := by
  by_contra hne
  push Not at hne
  choose M hM j hj hnz using fun n : ℕ => hne (-n) n
  have hqc := isClosedUnderColimitsOfShape_quasicoherentSheaves_of_essentiallySmall B S hS X.1 X.2
    (Discrete ℕ)
  have hqM : qcoh X (∐ M) := (qcoh X).prop_colimit _ fun n => hM n.as
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 (hE.2 _ (dbqc_singleFunctor_obj hqM 0))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = |a| + |b| + 1 :=
    ⟨_, Int.toNat_of_nonneg (by positivity)⟩
  have hr : Retract (M n) (∐ M) := ⟨Sigma.ι M n, Sigma.π M n, Sigma.ι_π_eq_id M n⟩
  refine hnz n (isZero_homologyTensorPullSingle_of_retract f E hr (j n) ?_)
  rcases lt_or_gt_of_not_mem_Icc hn (hj n) with h | h
  · exact DerivedCategory.isZero_of_isGE _ a (j n) h (hX := ha)
  · exact DerivedCategory.isZero_of_isLE _ b (j n) h (hX := hb)

/-- The direction `⇐` of Remark 4.2 (3): if one interval bounds the cohomology of `E ⊗^L Lf^*M`
for every quasi-coherent `M`, then `E ⊗^L Lf^*` sends every shifted quasi-coherent module into
`D^b_qc(Y)`, hence, by dévissage along the truncation triangles of Stacks 08J5
(`DerivedCategory.prop_map_obj_of_isGE_of_isLE`), every object of `D^b_qc(X)`. -/
theorem isRelativelyPerfect_of_exists_bounds (f : Y ⟶ X) {E : D B S hS Y} (hE : Dqc Y E)
    (h : ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M →
      ∀ j ∉ Set.Icc a b, IsZero (homologyTensorPullSingle f E M j)) :
    IsRelativelyPerfect f E := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨hE, fun A hA => ?_⟩
  obtain ⟨⟨a', b', ha', hb'⟩, hAq⟩ := (Perfectness.dbqc_iff A).1 hA
  have := Dbqc_isTriangulated Y
  have : (Dbqc Y).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (isWeakSerre_isQuasicoherentOnSite Y)
  let : ((tensor Y).obj E).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS Y).commShift_right E
  have : ((tensor Y).obj E).IsTriangulated :=
    (smallEtaleDerivedTensorProduct B S hS Y).exact_right E
  have hq₀ : (qcoh X).ContainsZero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := Space.Modules.{u, u} B S hS X.1 X.2)
    exact ⟨⟨Z, hZ, DerivedCategoryB.zero_mem_of_isWeakSerre _
      (isWeakSerre_isQuasicoherentOnSite X) Z hZ⟩⟩
  have : (pull f).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS f
  have h0 : ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M →
      Dbqc Y ((pull f ⋙ (tensor Y).obj E).obj
        ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)) := by
    intro M hM
    have hq : Dqc Y ((pull f ⋙ (tensor Y).obj E).obj
        ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)) :=
      qcohDerived_smallEtaleDerivedTensor Y E _ hE
        (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f _
          (dbqc_singleFunctor_obj hM 0).2)
    refine (Perfectness.dbqc_iff _).2 ⟨⟨a, b, ?_, ?_⟩, hq⟩
    · exact (DerivedCategory.isGE_iff _ a).2 fun i hi => h M hM i fun hm => (not_le.2 hi) hm.1
    · exact (DerivedCategory.isLE_iff _ b).2 fun i hi => h M hM i fun hm => (not_le.2 hi) hm.2
  refine DerivedCategory.prop_map_obj_of_isGE_of_isLE (pull f ⋙ (tensor Y).obj E) (Dbqc Y)
    (qcoh X) (hB₀ := hq₀) (hBi := (isWeakSerre_isQuasicoherentOnSite X).isClosedUnderIsomorphisms)
    (fun M hM m => ?_) A a' b' hAq
  refine (Dbqc Y).prop_of_iso ((pull f ⋙ (tensor Y).obj E).mapIso
    (((DerivedCategory.singleFunctors (Space.Modules.{u, u} B S hS X.1 X.2)).shiftIso (-m) m 0
      (neg_add_cancel m)).app M)) ?_
  exact (Dbqc Y).prop_of_iso (((pull f ⋙ (tensor Y).obj E).commShiftIso (-m)).app _).symm
    ((Dbqc Y).le_shift (-m) _ (h0 M hM))

/-- **Remark 4.2 (3)** (`rmk:relative_perfects3`): an object `E ∈ D_qc(Y)` is `f`-perfect if and
only if there is an interval `[a, b]` such that `𝓗^j(E ⊗^L Lf^*M) = 0` for every `j ∉ [a, b]` and
every quasi-coherent `𝒪_X`-module `M`.

Source statement: "Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated
algebraic spaces. We claim that for any $E$ is $f$-perfect if, and only if, there exists
$[a,b]\subseteq \mathbb{Z}$ such that
$\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$
and $M\in \operatorname{Qcoh}(X)$."

The statement is read for `E ∈ D_qc(Y)`, the setting of Definition 4.1; `M` is placed in degree
`0`.  It holds for any morphism `f` of algebraic spaces: neither direction of the argument uses
that `X` and `Y` are quasi-compact and quasi-separated, so the printed statement is the special
case of a morphism of quasi-compact quasi-separated algebraic spaces. -/
@[paper GL26 "rmk:relative_perfects3"]
theorem isRelativelyPerfect_iff_exists_bounds (f : Y ⟶ X) {E : D B S hS Y} (hE : Dqc Y E) :
    IsRelativelyPerfect f E ↔ ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M →
      ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
          (tensorObj E ((pull f).obj
            ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)))) :=
  ⟨exists_bounds_of_isRelativelyPerfect f, isRelativelyPerfect_of_exists_bounds f hE⟩

end RelativeFM.Spaces

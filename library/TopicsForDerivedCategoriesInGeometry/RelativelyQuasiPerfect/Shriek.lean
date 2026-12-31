/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded

/-!
# GL26 Lemma 5.14: `f^!` preserves `D^+_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), Lemma 5.14 (`lem:upper_shriek_preserves_Dplusqc`).

## Main results

* `DCAG.RelativelyQuasiPerfect.isGE_pull_of_isFlat`: `Lj^*` preserves `D^{≥ c}` for `j`
  flat: `Hⁱ(Lj^*M) ≅ j^*Hⁱ(M)` (`AlgebraicSpace.homologyPullIsoOfIsFlat`).
* `DCAG.RelativelyQuasiPerfect.exists_isGE_upperShriek_obj_uniform`: Lemma 5.14, uniform
  form: for a compactification `c : f = p ∘ j` with `X` quasi-compact and quasi-separated, there
  is `N` such that `f^! = Lj^* ∘ p^×` sends `D_qc(X) ∩ D^{≥ c}` into `D^{≥ c - N}` for every `c`.
* `DCAG.RelativelyQuasiPerfect.exists_isGE_upperShriek_obj`: Lemma 5.14
  (`lem:upper_shriek_preserves_Dplusqc`): let `f : Y ⟶ X` be a separated morphism of finite
  presentation between Noetherian algebraic spaces; then `f^!(D^+_qc(X)) ⊆ D^+_qc(Y)`, for `f^! =
  Lj^* ∘ p^×` defined by any Nagata compactification `c : f = p ∘ j`.

## Implementation notes

The functor `Lj^*` is exact for the standard t-structures, since an open immersion is étale
(`isEtale_of_isOpenImmersion`, [Stacks, Tag 0CIP]) and an étale morphism is flat
(`isFlat_of_isEtale`, [Stacks, Tag 0467]).

### Formal statements

`f^!` is `Duality.upperShriek c` for a compactification `c`
(`library/TopicsForDerivedCategoriesInGeometry/Duality/Basic.lean`);
"`f` separated of finite presentation between Noetherian spaces" is `Duality.IsNoethSepFpHom`.
`D^+_qc(X)` is `∃ a, E.IsGE a` for `E ∈ D_qc(X)`.

The proofs use AxiomMath's `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact` (the functors),
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.qcohDerived_truncLE` (Stacks 0E56) and
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom` (exactness of `Lj^*`).

## References

* [GL26] Lemma 5.14.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0467, 0CIP and 0E56.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Lj^*` preserves `D^{≥ c}` for `j` flat**: `Hⁱ(Lj^*M) ≅ j^*Hⁱ(M)`
(`AlgebraicSpace.homologyPullIsoOfIsFlat`). -/
theorem isGE_pull_of_isFlat
    {X Y : AlgebraicSpaces B S hS} (j : X ⟶ Y) (hj : IsFlat B S hS j.hom) (M : D B S hS Y)
    (c : ℤ) (hM : M.IsGE c) : ((pull j).obj M).IsGE c := by
  have : (modulePullback B S hS j).IsLeftAdjoint :=
    (modulePullbackAdjunction B S hS j).isLeftAdjoint
  have : (modulePullback B S hS j).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact ((modulePullback B S hS j).map_isZero (M.isZero_of_isGE c i hi)).of_iso
    (AlgebraicSpace.homologyPullIsoOfIsFlat j hj i M)

/-- **Lemma 5.14, uniform form**: for a compactification `c : f = p ∘ j` with `X` quasi-compact
and quasi-separated, there is `N` such that `f^! = Lj^* ∘ p^×` sends `D_qc(X) ∩ D^{≥ c}` into
`D^{≥ c - N}` for every `c`. -/
theorem exists_isGE_upperShriek_obj_uniform {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c :
    Duality.Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    ∃ N : ℤ, ∀ (E : (Dqc X).FullSubcategory) (a : ℤ), E.obj.IsGE a →
      ((upperShriek c hXqc hXqs).obj E).obj.IsGE (a - N) := by
  obtain ⟨N, hN⟩ := exists_forall_isGE_upperTimes c.p (c.isQcqsHom_p hXqc hXqs) hXqc
  refine ⟨N, fun E a hE ↦ ?_⟩
  rw [upperShriek_eq c hXqc hXqs (c.isQcqsHom_p hXqc hXqs)]
  exact isGE_pull_of_isFlat c.j
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS c.isOpenImmersion_j)) _ _
    (hN E a hE)

/-- **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`): let `f : Y ⟶ X` be a separated
morphism of finite presentation between Noetherian algebraic spaces.  Then
`f^!(D^+_qc(X)) ⊆ D^+_qc(Y)`, for `f^! = Lj^* ∘ p^×` defined by any Nagata compactification
`c : f = p ∘ j`.

Source statement: Let $f\colon Y\to X$ be a separated finitely presented morphism of Noetherian
algebraic spaces. Then $f^! (D^+_{\operatorname{qc}}(X))\subseteq D^+_{\operatorname{qc}}(Y)$. -/
@[paper GL26 "lem:upper_shriek_preserves_Dplusqc"]
theorem exists_isGE_upperShriek_obj {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsNoethSepFpHom
    f)
    (c : Duality.Compactification f) (E : (Dqc X).FullSubcategory) (hE : ∃ a : ℤ, E.obj.IsGE a) :
    ∃ b : ℤ, ((upperShriek c hf.noetherian_target.1
      hf.noetherian_target.2.1).obj E).obj.IsGE b := by
  obtain ⟨N, hN⟩ := exists_isGE_upperShriek_obj_uniform c
    hf.noetherian_target.1 hf.noetherian_target.2.1
  obtain ⟨a, ha⟩ := hE
  exact ⟨a - N, hN E a ha⟩

end DCAG.RelativelyQuasiPerfect

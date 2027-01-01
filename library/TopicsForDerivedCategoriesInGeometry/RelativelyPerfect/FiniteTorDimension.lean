/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.QuasicoherentBound
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Morphisms of finite tor-dimension and relatively perfect complexes

GL26, **Remark 4.2 (4)** (`rmk:relative_perfects4`).  A morphism `f : Y ⟶ X` of algebraic spaces
has *finite tor-dimension* if one interval `[a, b]` bounds the cohomology sheaves of `Lf^*M` for
every quasi-coherent `𝒪_X`-module `M`.  For `Y` quasi-compact, the following are equivalent:
`𝒪_Y` is `f`-perfect; `f` has finite tor-dimension; every perfect complex on `Y` is `f`-perfect.
The definition is in `library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/Defs.lean`.

## Main results

* `DCAG.RelativelyPerfect.hasGlobalFiniteTorDimension_tfae`: `f` has finite tor-dimension if and
  only if `𝒪_Y` is `f`-perfect, if and only if all perfect complexes are (Remark 4.2 (4)).
* `DCAG.RelativelyPerfect.hasGlobalFiniteTorDimension_id`: the identity has finite
  tor-dimension.

## Implementation notes

The condition is `𝓗^j(Lf^*M) ≅ 0`, that is `𝓗^j(𝒪_Y ⊗^L Lf^*M) ≅ 0`.  The bound is global.
AxiomMath's `AlgebraicGeometry.Space.HasFiniteTorDimension` is defined on étale charts and is not
used here; the two agree for quasi-compact quasi-separated spaces
(`hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension` in
`library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/FiniteTorDimensionComparison.lean`).

## References

* [GL26] Remark 4.2 (4), Proposition 3.12
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- `𝒪_Y` is `f`-perfect if and only if `f` has finite tor-dimension: Remark 4.2 (3) for
`E = 𝒪_Y`, with `𝒪_Y ⊗^L Lf^*M ≅ Lf^*M`. -/
theorem isRelativelyPerfect_structureDerived_iff (f : Y ⟶ X) :
    IsRelativelyPerfect f (structureDerived Y) ↔ HasGlobalFiniteTorDimension f := by
  have hO : Dqc Y (structureDerived Y) :=
    qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2)
  rw [isRelativelyPerfect_iff_exists_bounds f hO, hasGlobalFiniteTorDimension_iff]
  refine exists₂_congr fun a b ↦ forall₂_congr fun M _ ↦ forall₂_congr fun j _ ↦ ?_
  exact ((DerivedCategory.homologyFunctor _ j).mapIso
    (RelativelyQuasiPerfect.leftUnitIso _)).isZero_iff

/-- **Remark 4.2 (4)** (`rmk:relative_perfects4`): for a morphism `f : Y ⟶ X` of algebraic spaces
with `Y` quasi-compact, the following are equivalent: (1) `f` has finite tor-dimension; (2) `𝒪_Y`
is `f`-perfect; (3) every perfect complex on `Y` is `f`-perfect.

Source statement: "Recall that a morphism $f\colon Y\to X$ of quasi-compact quasi-separated
algebraic spaces has \textbf{finite tor-dimension} if there exists $[a,b]\subseteq \mathbb{Z}$ such
that $\mathcal{H}^j (\mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and $M\in
\operatorname{Qcoh}(X)$. Hence, by \eqref{rmk:relative_perfects3}, $\mathcal{O}_Y$ is $f$-perfect
if, and only if, $f$ has finite tor-dimension. In such a case, it follows from
\Cref{prop:perfectness} that every perfect complex on $Y$ is $f$-perfect. Conversely, if every
perfect complex on $Y$ is $f$-perfect, then so is $\mathcal{O}_Y$, and hence $f$ is of finite
tor-dimension."

(1) ⇔ (2) is Remark 4.2 (3) for `E = 𝒪_Y` and holds for any `f`; (2) ⇒ (3) uses that a perfect
complex has finite flat dimension, Proposition 3.12 (1) ⇒ (2)
(`Perfectness.hasFiniteFlatDimension_of_perf`), which needs `Y` quasi-compact; (3) ⇒ (2) because
`𝒪_Y` is perfect (AxiomMath's `isPerfect_unit`).  No other hypothesis of the printed statement is
used. -/
@[paper GL26 "rmk:relative_perfects4"]
theorem hasGlobalFiniteTorDimension_tfae (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    [HasGlobalFiniteTorDimension f, IsRelativelyPerfect f (structureDerived Y),
      ∀ P : D B S hS Y, Perf Y P → IsRelativelyPerfect f P].TFAE := by
  tfae_have 1 ↔ 2 := (isRelativelyPerfect_structureDerived_iff f).symm
  tfae_have 2 → 3 := fun h P hP ↦ by
    have hPf := Perfectness.hasFiniteFlatDimension_of_perf hYqc hP
    refine isRelativelyPerfect_iff.2 ⟨hPf.dqc, fun A hA ↦ hPf.dbqc_tensorObj ?_⟩
    exact Perfectness.dbqc_of_iso (RelativelyQuasiPerfect.leftUnitIso _) (h.dbqc_tensorObj_pull hA)
  tfae_have 3 → 2 := fun h ↦ h _ (isPerfect_unit Y)
  tfae_finish

/-- The identity of an algebraic space has finite tor-dimension: `L(𝟙 X)^* ≅ 𝟭`, and a module in
degree `0` has its cohomology in degree `0`. -/
theorem hasGlobalFiniteTorDimension_id (X : AlgebraicSpaces B S hS) :
    HasGlobalFiniteTorDimension (𝟙 X) := by
  refine hasGlobalFiniteTorDimension_iff.2 ⟨0, 0, fun M _ j hj ↦ ?_⟩
  refine ((DerivedCategory.homologyFunctor _ j).mapIso
    ((smallEtaleDerivedModulePullbackIdIso B S hS X).app _)).isZero_iff.2 ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 j h
      (hX := (inferInstance : ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M).IsGE 0))
  · exact DerivedCategory.isZero_of_isLE _ 0 j h
      (hX := (inferInstance : ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M).IsLE 0))

end DCAG.RelativelyPerfect

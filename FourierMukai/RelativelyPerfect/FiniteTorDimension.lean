/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Perfectness.Characterization
import FourierMukai.RelativelyPerfect.QuasicoherentBound
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionCanonical
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect

/-!
# Morphisms of finite tor-dimension and relatively perfect complexes

GL26, **Remark 4.2 (4)** (`rmk:relative_perfects4`).  A morphism `f : Y ⟶ X` of algebraic spaces
has *finite tor-dimension* if one interval `[a, b]` bounds the cohomology sheaves of `Lf^*M` for
every quasi-coherent `𝒪_X`-module `M`.  For `Y` quasi-compact, the following are equivalent:
`𝒪_Y` is `f`-perfect; `f` has finite tor-dimension; every perfect complex on `Y` is `f`-perfect.

## Main definitions

* `RelativeFM.Spaces.HasGlobalFiniteTorDimension f`: `f` has finite tor-dimension, in GL26's
  global sense.

## Main results

* `RelativeFM.Spaces.hasGlobalFiniteTorDimension_tfae`: Remark 4.2 (4).
* `RelativeFM.Spaces.hasGlobalFiniteTorDimension_id`: the identity has finite tor-dimension.

## Implementation notes

GL26's definition reads "`𝓗^j(E ⊗^L Lf^*M) ≅ 0`" with no `E` in scope; it is read as
`𝓗^j(Lf^*M) ≅ 0`, which is `𝓗^j(𝒪_Y ⊗^L Lf^*M)`.  The bound is global, as printed.  AxiomMath's
`AlgebraicGeometry.Space.HasFiniteTorDimension` is a different, étale-local notion and is not
used here.

## References

* [GL26] Remark 4.2 (4), Proposition 3.12
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- **Remark 4.2 (4)** (`rmk:relative_perfects4`), the definition it recalls: a morphism
`f : Y ⟶ X` of algebraic spaces has *finite tor-dimension* if there is an interval `[a, b]` with
`𝓗^j(Lf^*M) = 0` for every `j ∉ [a, b]` and every quasi-coherent `𝒪_X`-module `M`.  The bound
is uniform in `M`; AxiomMath's étale-local `AlgebraicGeometry.Space.HasFiniteTorDimension` is a
different notion. -/
@[paper GL26 "rmk:relative_perfects4" "finite tor-dimension"]
def HasGlobalFiniteTorDimension (f : Y ⟶ X) : Prop :=
  ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M → ∀ j ∉ Set.Icc a b,
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj
        M)))

/-- `𝒪_Y` is `f`-perfect if and only if `f` has finite tor-dimension: Remark 4.2 (3) for
`E = 𝒪_Y`, with `𝒪_Y ⊗^L Lf^*M ≅ Lf^*M`. -/
theorem isRelativelyPerfect_unitD_iff (f : Y ⟶ X) :
    IsRelativelyPerfect f (BoxGeneration.unitD Y) ↔ HasGlobalFiniteTorDimension f := by
  have hO : Dqc Y (BoxGeneration.unitD Y) :=
    qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2)
  rw [isRelativelyPerfect_iff_exists_bounds f hO, HasGlobalFiniteTorDimension]
  refine exists₂_congr fun a b => forall₂_congr fun M _ => forall₂_congr fun j _ => ?_
  exact ((DerivedCategory.homologyFunctor _ j).mapIso (BoxGeneration.leftUnitIso _)).isZero_iff

/-- **Remark 4.2 (4)** (`rmk:relative_perfects4`): for a morphism `f : Y ⟶ X` of algebraic spaces
with `Y` quasi-compact, the following are equivalent: (1) `f` has finite tor-dimension; (2) `𝒪_Y`
is `f`-perfect; (3) every perfect complex on `Y` is `f`-perfect.

Source statement: "Recall that a morphism $f\colon Y\to X$ of quasi-compact quasi-separated
algebraic spaces has \textbf{finite tor-dimension} if there exists $[a,b]\subseteq \mathbb{Z}$ such
that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$
and $M\in \operatorname{Qcoh}(X)$. Hence, by \eqref{rmk:relative_perfects3}, $\mathcal{O}_Y$ is
$f$-perfect if, and only if, $f$ has finite tor-dimension. In such a case, it follows from
\Cref{prop:perfectness} that every perfect complex on $Y$ is $f$-perfect. Conversely, if every
perfect complex on $Y$ is $f$-perfect, then so is $\mathcal{O}_Y$, and hence $f$ is of finite
tor-dimension."

The definition is read with `𝓗^j(Lf^*M)` (`HasGlobalFiniteTorDimension`).  (1) ⇔ (2) is Remark
4.2 (3) for `E = 𝒪_Y` and holds for any `f`; (2) ⇒ (3) uses that a perfect complex has finite flat
dimension, Proposition 3.12 (1) ⇒ (2) (`Perfectness.hasFiniteFlatDimension_of_perf`), which
needs `Y` quasi-compact; (3) ⇒ (2) because `𝒪_Y` is perfect (AxiomMath's `isPerfect_unit`).  No
other hypothesis of the printed statement is used. -/
@[paper GL26 "rmk:relative_perfects4"]
theorem hasGlobalFiniteTorDimension_tfae (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    [HasGlobalFiniteTorDimension f, IsRelativelyPerfect f (BoxGeneration.unitD Y),
      ∀ P : D B S hS Y, Perf Y P → IsRelativelyPerfect f P].TFAE := by
  tfae_have 1 ↔ 2 := (isRelativelyPerfect_unitD_iff f).symm
  tfae_have 2 → 3 := fun h P hP => by
    obtain ⟨hPq, hPb⟩ := Perfectness.hasFiniteFlatDimension_of_perf hYqc hP
    refine ⟨hPq, fun A hA => hPb _ ?_⟩
    exact Perfectness.dbqc_of_iso (BoxGeneration.leftUnitIso _) (h.2 A hA)
  tfae_have 3 → 2 := fun h => h _ (isPerfect_unit Y)
  tfae_finish

/-- The identity of an algebraic space has finite tor-dimension: `L(𝟙 X)^* ≅ 𝟭`, and a module in
degree `0` has its cohomology in degree `0`. -/
theorem hasGlobalFiniteTorDimension_id (X : AlgebraicSpaces B S hS) :
    HasGlobalFiniteTorDimension (𝟙 X) := by
  refine ⟨0, 0, fun M _ j hj => ?_⟩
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

end RelativeFM.Spaces

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactQuasiSeparated.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.GeneratorBoundedBelow
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.Preservation
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Affine
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.DualGenerator

/-!
# Zero objects are detected by `Rf_*(- ⊗^𝐋 P)`

Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces and `P` a compact
generator of `D_{qc}(Y)`.  An object `E` of `D_{qc}(Y)` is zero if and only if
`Rf_*(E ⊗^𝐋 P) ≅ 0`.

## Main definitions

* `DCAG.RelativelyQuasiPerfect.homPushTensorEquiv`: for `P` perfect,
  `Hom(𝒪_X[n], Rf_*(E ⊗^𝐋 P)) ≃ Hom(P^∨[n], E)`.

## Main results

* `DCAG.RelativelyQuasiPerfect.isZero_iff_isZero_push_tensorObj`: [GL26, Lemma 5.13]
  (`lem:zero_iff_pushforward_zero`).

## Implementation notes

`P` is an object of AxiomMath's `D_QCoh(𝒪_Y)` with
`AlgebraicSpace.IsCompactGeneratorQc P`, `Rf_*` is `AlgebraicSpace.push f` on `D(𝒪_Y)`, and `f`
satisfies the hypotheses of Stacks 0E55 (`Duality.IsQcqsHom`).

## References

* [GL26], Lemma 5.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08J7, 08JJ.

## Tags

compact generator, derived pushforward, derived dual
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y X : AlgebraicSpaces B S hS}

/-- For `f : Y ⟶ X`, `P` perfect and `E` in `D(𝒪_Y)`,
`Hom(𝒪_X[n], Rf_*(E ⊗^𝐋 P)) ≃ Hom(P^∨[n], E)`: the adjunction `Lf^* ⊣ Rf_*` with
`Lf^*𝒪_X ≅ 𝒪_Y`, then Stacks 08JJ and 08J7. -/
def homPushTensorEquiv (f : Y ⟶ X) {P : D B S hS Y} (hP : Perf Y P) (E : D B S hS Y) (n : ℤ) :
    ((structureDerived X)⟦n⟧ ⟶ (push f).obj (tensorObj E P)) ≃ ((dual P)⟦n⟧ ⟶ E) :=
  ((homEquivPushShift f (structureDerived X) (tensorObj E P) n).trans
    (((shiftFunctor _ n).mapIso (smallEtaleDerivedPullbackUnitIso B S hS f)).homCongr
      (Iso.refl _))).trans
      (homUnitTensorEquiv hP E n)

/-- **Lemma 5.13** (`lem:zero_iff_pushforward_zero`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces and `P` a compact generator of `D_{qc}(Y)`.  Then
`E ∈ D_{qc}(Y)` is zero if and only if `Rf_*(E ⊗^𝐋 P) ≅ 0`.

Source statement: "Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. Let $P\in D_{\operatorname{qc}}(Y)$ be a compact generator. Then
$E\in D_{\operatorname{qc}}(Y)$ is the zero object if, and only if,
$\mathbf{R}f_\ast (E\otimes^{\mathbf{L}} P)\cong 0$." -/
@[paper GL26 "lem:zero_iff_pushforward_zero"]
theorem isZero_iff_isZero_push_tensorObj {Y X : AlgebraicSpaces B
    S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hP : IsCompactGeneratorQc P)
    (E : D B S hS Y) (hE : Dqc Y E) :
    IsZero E ↔ IsZero ((push f).obj (tensorObj E (qcObj P))) := by
  refine ⟨fun h ↦ isZero_push_obj f (isZero_tensorObj_left h _), fun h ↦ ?_⟩
  have hP' : Perf Y (qcObj P) := hP.perf hf.srcQc hf.srcQs
  have hPd := isCompactGeneratorQc_dual hf.srcQc hf.srcQs hP
    (qcohDerived_of_isPerfect_derivedCategoryB Y _ (perf_dual hP'))
  exact hPd.isZero E hE fun n g ↦
    (homPushTensorEquiv f hP' E n).symm.injective (h.eq_of_tgt _ _)

end DCAG.RelativelyQuasiPerfect

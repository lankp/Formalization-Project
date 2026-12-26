/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.UpperTimes
public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
public import FourierMukai.Duality.NonVacuity
public import FourierMukai.Mates.Qcqs
public import FourierMukai.Perfectness.Characterization
public import FourierMukai.Statements.NonVacuity
public import FourierMukai.Duality.Sigma
public import FourierMukai.Duality.UnboundedRestriction
public import StacksFrontier.AlgebraicGeometry.Spaces.LocallyNoetherianFiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactEtaleLocalTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas

/-!
# `f^!` does not change along a morphism of compactifications

GL26 `sec:duality_functors` defines `f^! := Lj^* ∘ p^×` for a Nagata compactification `f = p ∘ j`
([Nee23, Construction 9.4]).  This file proves the step of the independence of the compactification
that involves the duality functors: for two compactifications `c₃`, `c₁` of `f : Y ⟶ X` and a
**morphism of compactifications** `q : c₃ ⟶ c₁` (`CompactificationHom`: `q` proper, `q ∘ j₃ = j₁`,
`p₁ ∘ q = p₃` and `q⁻¹(j₁(Y)) = j₃(Y)`, that is the square `(j₃, 𝟙_Y, q, j₁)` is cartesian), there
is a natural isomorphism

`upperShriekIsoOfHom : Lj₃^* ∘ p₃^× ≅ Lj₁^* ∘ p₁^×`

on all of `D_qc(X)`, for `X` Noetherian.  It is the composite

`Lj₃^*p₃^× ≅ Lj₃^*(p₁ ∘ q)^× ≅ Lj₃^*q^×p₁^× ≅ (𝟙_Y)^×Lj₁^*p₁^× ≅ L(𝟙_Y)^*Lj₁^*p₁^× ≅ Lj₁^*p₁^×`

of `δ(q, p₁)` (`upperTimesCompIso`), the base change map of the cartesian square `(j₃, 𝟙_Y, q, j₁)`,
invertible on all of `D_qc` because `𝟙_Y` is an isomorphism
(`isIso_upperTimesBaseChange_app_of_isIso`, [Nee23, Lemma 5.20 (i)]), `(𝟙_Y)^× ≅ L(𝟙_Y)^*`
(`upperTimesIsoPullQc`, from the proof of GL26 Lemma 2.22) and Stacks 0D6D.

Any two compactifications are dominated by a third through such morphisms ([Nee23, Lemma 8.5];
`exists_dominating_compactification`, `Duality/Domination.lean`, where the third is the closure of
`Y` in the fibre product over `X` of the two compactifying spaces, as in Stacks 0F4B), so
`f^!` does not depend on the compactification (`nonempty_upperShriek_iso`,
`Duality/Domination.lean`).

## Main definitions

* `CompactificationHom`: A morphism of compactifications.
* `upperShriekIsoOfHom`: `Lj₃^* ∘ p₃^× ≅ Lj₁^* ∘ p₁^×` for a morphism `c₃ ⟶ c₁` of
  compactifications.

## Main results

* `isNoetherian_of_isProper'`: An algebraic space proper over a Noetherian algebraic space is
  Noetherian (Stacks 04ZK).
* `isQcqsHom_of_qcqs`: A morphism between quasi-compact quasi-separated spaces satisfies the
  hypotheses of Stacks 0E55.

## References

* [Nee23] Lemmas 5.20 and 8.5, Construction 9.4.
* [GL26] Lemma 2.22.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04ZK, 0D6D, 0E55, 0F4B.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An algebraic space proper over a Noetherian algebraic space is Noetherian (Stacks 04ZK;
AxiomMath's `AlgebraicGeometry.Space.isNoetherian_of_isProper`). -/
theorem isNoetherian_of_isProper' {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hf : IsProper B S hS f.hom) :
    IsNoetherian B S hS B.contains_terminal X.1 :=
  ⟨isQuasiCompactSpace_source_of_isQuasiCompact B S hS Y.2 hYN.1 hf.2.1.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal X.2 hYN.2.1
      (isQuasiSeparated_of_isSeparated B S hS hf.1),
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS X.2 Y.2 f.hom hf.2.1.1 hYN.2.2⟩

/-- A morphism between quasi-compact quasi-separated spaces satisfies the hypotheses of
Stacks 0E55. -/
theorem isQcqsHom_of_qcqs {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqs : IsQuasiSeparatedSpace Y) : IsQcqsHom f :=
  ⟨hXqc, hXqs, hYqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y.2 hYqs hXqc
    f.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal X.2 hXqs f.hom⟩

/-- **A morphism of compactifications** `c₃ ⟶ c₁` of `f : Y ⟶ X`: a proper `q` between the
compactifying spaces with `p₁ ∘ q = p₃` and with the square `(j₃, 𝟙_Y, q, j₁)` cartesian, i.e.
`q ∘ j₃ = j₁` and `q⁻¹(j₁(Y)) = j₃(Y)`. -/
structure CompactificationHom {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c₃ c₁ : Compactification f) where
  /-- The morphism of compactifying spaces. -/
  q : c₃.space ⟶ c₁.space
  /-- The morphism `q` is proper. -/
  isProper_q : IsProper B S hS q.hom
  /-- The morphism `q` lies over `X`: `p₁ ∘ q = p₃`. -/
  comm_p : q ≫ c₁.p = c₃.p
  /-- The square `(j₃, 𝟙_Y, q, j₁)` is cartesian. -/
  isPullback : IsPullback c₃.j (𝟙 Y) q c₁.j

/-- **`f^!` along a morphism of compactifications** ([Nee23, Construction 9.4]): for a morphism
`φ : c₃ ⟶ c₁` of compactifications of `f : Y ⟶ X`, `X` Noetherian and `Y` quasi-compact and
quasi-separated, `Lj₃^* ∘ p₃^× ≅ Lj₁^* ∘ p₁^×` on all of `D_qc(X)`. -/
def upperShriekIsoOfHom {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {c₃ c₁ : Compactification f} (φ : CompactificationHom c₃ c₁)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) :
    upperShriek c₃ hXN.1 hXN.2.1 ≅ upperShriek c₁ hXN.1 hXN.2.1 := by
  have hN₁ := isNoetherian_of_isProper' c₁.p hXN c₁.isProper_p
  have hN₃ := isNoetherian_of_isProper' c₃.p hXN c₃.isProper_p
  have hq : IsQcqsHom φ.q := isQcqsHom_of_qcqs φ.q hN₃.1 hN₃.2.1 hN₁.2.1
  have hp₁ := pQcqs c₁ hXN.1 hXN.2.1
  have hp₃ := pQcqs c₃ hXN.1 hXN.2.1
  have hqp : IsQcqsHom (φ.q ≫ c₁.p) := isQcqsHom_of_qcqs _ hN₃.1 hN₃.2.1 hXN.2.1
  have hj₁ : IsQuasiCompact B S hS c₁.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal c₁.space.2 hN₁.2.1 hYqc
      c₁.j.hom
  have hj₁f : IsFlat B S hS c₁.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS c₁.isOpenImmersion_j)
  have hid := isQcqsHom_of_isPullback φ.isPullback hq hYqc hYqs
  have hcl : IsClosed (Set.range (pointsMap B S hS Y.1 (𝟙 Y : Y ⟶ Y).hom)) := by
    rw [ObjectProperty.FullSubcategory.id_hom, pointsMap_id, Set.range_id]
    exact isClosed_univ
  -- the base change map of the square `(j₃, 𝟙_Y, q, j₁)`, invertible on all of `D_qc`
  have : ∀ E, IsIso ((upperTimesBaseChange φ.isPullback hq hYqc hYqs hj₁f).app E) := fun E ↦
    isIso_upperTimesBaseChange_app_of_isIso φ.isPullback hq φ.isProper_q hN₃ hN₁
      c₁.isOpenImmersion_j hj₁ hYqc hYqs hj₁f inferInstance E
  have : IsIso (upperTimesBaseChange φ.isPullback hq hYqc hYqs hj₁f) :=
    NatIso.isIso_of_isIso_app _
  let eId : upperTimes (𝟙 Y) hid ≅ pullQc (𝟙 Y) :=
    FourierMukai.Duality.upperTimesIsoPullQc (𝟙 Y)
      hid (WeakApproximability.isOpenImmersion_id Y) hcl
  exact Functor.isoWhiskerRight (upperTimesCongr φ.comm_p.symm hp₃ hqp ≪≫
      FourierMukai.Duality.upperTimesCompIso φ.q c₁.p hq hp₁ hqp)
      (pullQc c₃.j) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (upperTimes c₁.p hp₁)
      (asIso (upperTimesBaseChange φ.isPullback hq hYqc hYqs hj₁f) ≪≫
        Functor.isoWhiskerLeft (pullQc c₁.j) eId ≪≫
        quasicoherentDerivedModulePullbackCompIso (𝟙 Y) c₁.j ≪≫
        eqToIso (by rw [Category.id_comp]; rfl))

end FourierMukai.Duality

#print axioms FourierMukai.Duality.isNoetherian_of_isProper'
#print axioms FourierMukai.Duality.upperShriekIsoOfHom

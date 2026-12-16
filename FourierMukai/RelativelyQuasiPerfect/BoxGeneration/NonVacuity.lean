/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration

/-!
# Non-vacuity for GL26 Lemma 5.4 (`lem:neeman2023cor5_10`)

CLAUDE.md, verification step 5: the hypothesis-carrying notions of
`FourierMukai/RelativelyQuasiPerfect/BoxGeneration/BoxProduct.lean` are satisfiable.

* `exists_isCompactGeneratorQc`: **`IsCompactGeneratorQc` is inhabited**: every quasi-compact
  quasi-separated algebraic space has a compact generator of `D_qc` in that sense.  From GL26
  Lemma A.9 at `Z = |X|` (`Supported.exists_perfect_compact_generator`, Stacks 0AEC, 0AED) and
  Stacks 09M8.
* `isCompactGeneratorQc_boxObj_nonVacuity`: at an affine `X = h_{T₀}` (for instance `T₀ = S` for an
  affine base `S`, e.g. `S = Spec ℤ`, `Supported.isAffine_terminal`), with `T = Y₁ = Y₂ = X` and
  `f₁ = f₂ = 𝟙`, every hypothesis of `isCompactGeneratorQc_boxObj_of_isAffineHom` is met (`𝟙` is
  affine) and the lemma applies; so do the hypotheses of
  `isCompactGeneratorQc_boxObj_of_factorization` (`s = j = 𝟙`, `p = 𝟙`) and, through these, of
  `isCompactGeneratorQc_boxObj_of_conservative`.

## Assumptions

Those of `Lemma54.lean` and of `Supported.exists_perfect_compact_generator`; the affine example
uses Stacks 03JX (`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`).
AxiomMath theorems only.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.BoxGeneration

open RelativeFM.Spaces RelativeFM.Spaces.LP26 RelativeFM.Spaces.Statements
  RelativeFM.Spaces.Supported

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Compact generators of `D_qc(X)` exist** for `X` quasi-compact and quasi-separated
(Stacks 09IY, here from GL26 Lemma A.9 at `Z = |X|`): the perfect generator `P` of
`D_{qc,|X|}(X) = D_qc(X)` of `Supported.exists_perfect_compact_generator` is compact in `D_qc(X)`
(Stacks 09M8)
and every object of `D_qc(X)` receiving only zero maps from its shifts is zero.  So
`IsCompactGeneratorQc` is satisfiable. -/
theorem exists_isCompactGeneratorQc
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hZ : B.Contains (⊤_ Scheme.{u})) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactGeneratorQc P := by
  have := isTriangulated_qcohDerived X
  have := isTriangulated_support X Set.univ
  obtain ⟨P, hP, -, hgen⟩ := exists_perfect_compact_generator X hXqc hZ hXqs Set.univ
    isClosed_univ
    (by rw [Set.compl_univ]; exact isCompact_empty)
  refine ⟨P.obj, (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs P.obj).2 hP, fun
    E hE horth => ?_⟩
  let E' : DqcZ X Set.univ :=
    ⟨⟨E, hE⟩, (cohomologySupportedOn_iff_supp_subset X Set.univ E).2 (Set.subset_univ _)⟩
  let F := ιZ X Set.univ
  have hz : IsZero E' := hgen fun n f => by
    apply F.map_injective
    rw [Functor.map_zero, ← cancel_epi ((F.commShiftIso n).inv.app P), comp_zero]
    exact horth n _
  exact F.map_isZero hz

/-- **Non-vacuity of Lemma 5.4** (`lem:neeman2023cor5_10`): at an affine `X = h_{T₀}`, with
`T = Y₁ = Y₂ = X` and `f₁ = f₂ = 𝟙`, the hypotheses of `isCompactGeneratorQc_boxObj_of_isAffineHom`
hold (`X` is qcqs, `𝟙` is affine, compact generators exist by `exists_isCompactGeneratorQc`), and
the lemma gives a compact generator `Lg₁^*P ⊗^L Lg₂^*P` of `D_qc(X ×_X X)`. -/
theorem isCompactGeneratorQc_boxObj_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    (hbc : EtaleBaseChangeInput B S hS)
    (h09JB : QuasiPerfect.Tag09JBInput B S hS)
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Supported.representedSpace T₀).1
        (Supported.representedSpace T₀).2, IsCompactGeneratorQc P ∧
      ∃ hG : Dqc (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀)))
          (boxObj (𝟙 _) (𝟙 _) (qcObj P) (qcObj P)),
        IsCompactGeneratorQc (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS
          (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀))).1
          (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀))).2) :=
            by
  set X := Supported.representedSpace T₀
  obtain ⟨hXqc, hXqs, -, -⟩ := nonVacuity_affine_univ hZ T₀ hT₀
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hZ hXqs
  exact ⟨P, hP, isCompactGeneratorQc_boxObj_of_isAffineHom hZ hbc
    h09JB (𝟙 X) (𝟙 X) (isAffineHom_id X.1) hXqs hXqc hXqs hXqc
    hXqs P P hP hP⟩

/-- **Non-vacuity of `isCompactGeneratorQc_boxObj_of_factorization`**: at an affine `X = h_{T₀}`,
with `T = Y₁ = Y₂ = U = P = X` and `f₁ = f₂ = s = j = p = 𝟙`, every hypothesis is met (`𝟙` is étale,
surjective, a quasi-compact open immersion and affine), and the lemma applies. -/
theorem isCompactGeneratorQc_boxObj_of_factorization_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    (hbc : EtaleBaseChangeInput B S hS)
    (h09JB : QuasiPerfect.Tag09JBInput B S hS)
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Supported.representedSpace T₀).1
        (Supported.representedSpace T₀).2, IsCompactGeneratorQc P ∧
      ∃ hG : Dqc (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀)))
          (boxObj (𝟙 _) (𝟙 _) (qcObj P) (qcObj P)),
        IsCompactGeneratorQc (⟨_, hG⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS
          (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀))).1
          (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace T₀))).2) :=
            by
  set X := Supported.representedSpace T₀
  obtain ⟨hXqc, hXqs, -, -⟩ := nonVacuity_affine_univ hZ T₀ hT₀
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hZ hXqs
  have hsurj : IsSurjective B S hS (𝟙 X : X ⟶ X).hom := by
    change Function.Surjective (pointsMap B S hS X.1 (𝟙 X.1))
    rw [pointsMap_id]
    exact Function.surjective_id
  exact ⟨P, hP, isCompactGeneratorQc_boxObj_of_factorization hZ hbc
    h09JB (𝟙 X) (𝟙 X) hXqs hXqc hXqs hXqc hXqs P P hP hP
    (𝟙 X) (isEtale_id B S hS X.1) hsurj hXqc hXqs (𝟙 X) (𝟙 X)
    (isOpenImmersion_of_isIso B S hS (𝟙 X.1))
      ((AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ X.2 hXqs hXqc _)
    (isAffineHom_id X.1) rfl⟩

/-- **Non-vacuity of `isZero_of_orthogonal_box_unit_iff`**: at an affine `X = h_{T₀}` with
`a = f₂ = 𝟙` and `P₂` a compact generator of `D_qc(X)`, the hypotheses hold (the projection
`X ×_X X ⟶ X` is quasi-compact and quasi-separated), so the equivalence holds there. -/
theorem isZero_of_orthogonal_box_unit_iff_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS (Supported.representedSpace T₀).1
        (Supported.representedSpace T₀).2, IsCompactGeneratorQc P ∧
      ((∀ N : D B S hS (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace
        T₀))), Dqc _ N →
        (∀ (n : ℤ) (g : (boxObj (𝟙 _) (𝟙 _) (unitD (Supported.representedSpace T₀)) (qcObj P))⟦n⟧ ⟶
          N),
          g = 0) → IsZero N) ↔
      (∀ N : D B S hS (pullback (𝟙 (Supported.representedSpace T₀)) (𝟙 (Supported.representedSpace
        T₀))), Dqc _ N →
        IsZero ((push (pullback.snd (𝟙 (Supported.representedSpace T₀)) (𝟙
          (Supported.representedSpace T₀)))).obj N) →
          IsZero N)) := by
  set X := Supported.representedSpace T₀
  obtain ⟨hXqc, hXqs, -, -⟩ := nonVacuity_affine_univ hZ T₀ hT₀
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hZ hXqs
  obtain ⟨hWqc, hWqs⟩ := pullback_isQcqs (𝟙 X) (𝟙 X) hZ hXqs hXqc hXqs hXqc hXqs
  exact ⟨P, hP, isZero_of_orthogonal_box_unit_iff (𝟙 X) (𝟙 X) (qcObj P) hP.2
    ((AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ X.2 hXqs hWqc _)
      ((AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ
      (pullback (𝟙 X) (𝟙 X)).2 hWqs _)⟩

end RelativeFM.Spaces.BoxGeneration

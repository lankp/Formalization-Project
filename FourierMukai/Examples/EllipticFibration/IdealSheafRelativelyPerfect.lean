/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Examples.EllipticFibration.DiagonalIdeal
import FourierMukai.IntegralTransform.Kernels.Diagonal
import FourierMukai.RelativelyPerfect.Bounded
import FourierMukai.RelativelyPerfect.QuasiAffine
import FourierMukai.Perfectness.Affine
import FourierMukai.BaseChange.BoundedCoherent.Triangulated
import StacksFrontier.AlgebraicGeometry.Spaces.AffineHomTfae
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ClosedImmersions
import FourierMukai.BaseChange.BaseChangeIsomorphisms

/-!
# GL26 Lemma 11.1: `C_f` is relatively perfect over both factors

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11,
**Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`).  Let `f : Y ⟶ X` be a proper flat morphism
of algebraic spaces with `Y` quasi-compact and quasi-separated, `C_f` the cone of the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` and `p, q : Y ×_X Y ⟶ Y` the projections.  Then `C_f` is relatively
perfect for `p` and for `q`.  This is `isRelativelyPerfect_fst_snd_diagCone`.

## Proof

Let `r` be either projection; `r` is flat (base change of `f`) and `Δ_f ≫ r = 𝟙_Y`.
* `C_f ∈ D_qc`: `𝒪 ∈ D_qc`, `R(Δ_f)_*𝒪_Y ∈ D_qc` (Stacks 08FA; `Δ_f` is quasi-compact and
  quasi-separated, `f` being separated) and `D_qc` is triangulated (Stacks 06UQ).
* For `A ∈ D^b_qc(Y)`, `Lr^*A ∈ D^b_qc` (`r` flat).  Tensoring the triangle
  `𝒪 ⟶ R(Δ_f)_*𝒪_Y ⟶ C_f ⟶` with `Lr^*A` gives a distinguished triangle (`⊗^L` is exact in each
  variable) with first term `𝒪 ⊗^L Lr^*A ≅ Lr^*A ∈ D^b_qc` and second term
  `R(Δ_f)_*𝒪_Y ⊗^L Lr^*A ≅ R(Δ_f)_*(𝒪_Y ⊗^L LΔ_f^*Lr^*A) ≅ R(Δ_f)_*A` (projection formula,
  Stacks 08IN; `Δ_f ≫ r = 𝟙`), which lies in `D^b_qc` because `Δ_f` is affine (a closed
  immersion, Stacks 07U2), so `R(Δ_f)_*` is `t`-exact on `D_qc` (Stacks 08F7, 073H).  The third
  term `C_f ⊗^L Lr^*A` is then in `D^b_qc` (two out of three), which is Definition 4.1.

## Rendering

* The proof checks Definition 4.1 (`def:relative_perf_stacks`) directly; no other result of GL26 is
  used.
* `Y` is not assumed quasi-compact and quasi-separated: relative perfectness
  (`IsRelativelyPerfect`) is defined for any morphism, and the proof uses only that `f` is
  separated and flat.
* The projections are `pullback.fst f f` (GL26's `p`) and `pullback.snd f f` (GL26's `q`).

## Inputs

Stacks 06UQ (`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`), 08F4
(`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`), 08FA
(`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`), 08IN
(`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`), the exactness of flat pullback on
cohomology (`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`) and Stacks
08F7/073H (`AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom`). Every
other AxiomMath result used (Stacks 07U2, 03WI) is in the `FourierMukaiSpaces` import closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The diagonal is affine -/

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The diagonal `Δ_f : Y ⟶ Y ×_X Y` of a separated (e.g. proper) morphism is **affine**: up to
the identification of `Y ×_X Y` with the presheaf fibre product (`Kernels.isPullback_diagonal_hom`)
it is the presheaf diagonal, a closed immersion, hence affine (Stacks 07U2, AxiomMath's
`isAffineHom_of_isClosedImmersion`; base change, Stacks 03WI). -/
theorem isAffineHom_diagonal (hf : IsProperHom f) :
    IsAffineHom B S hS (pullback.diagonal f).hom :=
  IsAffineHom.of_isPullback (isPullback_diagonal_hom f)
    (isAffineHom_of_isClosedImmersion B S hS _ hf.1)

/-! ### Lemma 11.1 -/

/-- **`C_f ∈ D_qc(Y ×_X Y)`** for `f` separated (e.g. proper). -/
theorem dqc_diagCone (hf : IsProperHom f) : Dqc (pullback f f) (diagCone f) := by
  have := Dqc_isTriangulated (pullback f f)
  have : (Dqc (pullback f f)).IsClosedUnderIsomorphisms :=
    Supported.isClosedUnderIsomorphisms_qcohDerived _
  exact (Dqc (pullback f f)).ext_of_isTriangulatedClosed₃ _
    (structureConeTriangle_distinguished (pullback.diagonal f)) (Dqc_structureObj _)
    (AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS _
      (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) _ (Dqc_structureObj Y))

/-- `LΔ_f^* Lr^* ≅ 𝟭` for a morphism `r` with `Δ_f ≫ r = 𝟙` (Stacks 0D6D; `L(𝟙)^* ≅ 𝟭`). -/
def diagPullIsoOf (r : pullback f f ⟶ Y) (hr : pullback.diagonal f ≫ r = 𝟙 Y) :
    pull r ⋙ pull (pullback.diagonal f) ≅ 𝟭 (D B S hS Y) :=
  (pullComp B S hS (pullback.diagonal f) r).symm ≪≫ eqToIso (by rw [hr]) ≪≫
    (canon B S hS).idIso Y

/-- **`C_f` is relatively perfect over `r`** for a flat `r : Y ×_X Y ⟶ Y` with `Δ_f ≫ r = 𝟙`
(either projection), `f` separated (e.g. proper).  The proof of Lemma 11.1 (module docstring). -/
theorem isRelativelyPerfect_diagCone (hf : IsProperHom f) (r : pullback f f ⟶ Y)
    (hr : IsFlatHom r) (hΔr : pullback.diagonal f ≫ r = 𝟙 Y) :
    IsRelativelyPerfect r (diagCone f) := by
  refine ⟨dqc_diagCone f hf, fun A hA => ?_⟩
  set Δ := pullback.diagonal f
  have hK : Dbqc _ ((pull r).obj A) := dbqc_pull_of_isFlat r hr hA
  have hT := ((smallEtaleDerivedTensorProduct B S hS (pullback f f)).exact_left
    ((pull r).obj A)).map_distinguished _ (structureConeTriangle_distinguished Δ)
  refine Dbcoh.dbqc_obj₃ hT ?_ ?_
  · exact Perfectness.dbqc_of_iso ((tensorLeftUnitor _).app _).symm hK
  · have hpf : IsIso (projectionFormulaMap Δ (structureObj Y) ((pull r).obj A)) :=
      Spaces.BaseChange.isIso_projectionFormulaMap Δ (isQuasiCompact_diagonal f hf)
        (isQuasiSeparated_diagonal f) _ (Dqc_structureObj Y)
        _ hK.2
    have hA' : Dbqc Y ((pull Δ).obj ((pull r).obj A)) :=
      Perfectness.dbqc_of_iso ((diagPullIsoOf f r hΔr).app A).symm hA
    refine Perfectness.dbqc_of_iso
      ((asIso (projectionFormulaMap Δ (structureObj Y) ((pull r).obj A))) ≪≫
        (push Δ).mapIso ((tensorLeftUnitor Y).app _)).symm ?_
    obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (Perfectness.dbqc_iff _).1 hA'
    exact (Perfectness.dbqc_iff _).2 ⟨⟨a, b, isGE_push Δ _ a ha,
      isLE_push_of_isAffineHom Δ (isAffineHom_diagonal f hf) _ hq b hb⟩,
      AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS _
        (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) _ hq⟩

/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`).  Let `f : Y ⟶ X` be a proper flat
morphism of algebraic spaces and `C_f` the cone of the unit `𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y`.  Then
`C_f` is relatively perfect for both projections `p, q : Y ×_X Y ⟶ Y`.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of algebraic spaces with $Y$
quasi-compact and quasi-separated. Denote by $C_f$ the cone of the unit
$\mathcal{O}_{Y \times_{X} Y} \to \mathbf{R} (\Delta_f)_\ast \mathcal{O}_{Y}$ where
$\Delta_f\colon Y \to Y \times_{X} Y$ is the diagonal. Set $p,q\colon Y \times_{X} Y \to Y$ the
canonical morphisms. Then $C_f$ is relatively perfect for $p$ and $q$.

Holds without `Y` quasi-compact and quasi-separated; implies the printed statement.  Uses Stacks
06UQ, 08F4, 08FA, 08IN, 08F7/073H and the exactness of flat pullback. -/
@[paper GL26 "lem:ideal_sheaf_relatively_perfect"]
theorem isRelativelyPerfect_fst_snd_diagCone (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (diagCone f) ∧
      IsRelativelyPerfect (pullback.snd f f) (diagCone f) :=
  ⟨isRelativelyPerfect_diagCone f hf _
      (isFlat_of_isPullback' (IsPullback.of_hasPullback f f).flip hfl) (pullback.diagonal_fst f),
    isRelativelyPerfect_diagCone f hf _
      (isFlat_of_isPullback' (IsPullback.of_hasPullback f f) hfl) (pullback.diagonal_snd f)⟩

end RelativeFM.Spaces.Elliptic

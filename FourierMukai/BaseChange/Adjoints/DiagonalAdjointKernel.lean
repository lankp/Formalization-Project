/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.InternalHom.DirectSumShift
import FourierMukai.BaseChange.Adjoints.AdjointKernel
import FourierMukai.Duality.Independence
import FourierMukai.IntegralTransform.Kernels.Diagonal
import FourierMukai.RelativelyQuasiPerfect.UpperTimesIdentity
import FourierMukai.RelativelyQuasiPerfect.Bounded

/-!
# The right-adjoint kernel of `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧`

Let `f : Y ⟶ Z` be a proper morphism of Noetherian algebraic spaces, with diagonal
`Δ : Y ⟶ Y ×_Z Y` and second projection `p₂`. The right-adjoint kernel `𝐑𝓗om(K, p₂^!𝒪_Y)` of
`K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` is `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-n⟧`.

## Main definitions

* `FourierMukai.BaseChange.diagSumQc`: the kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧`, as an object of
  `D_qc(Y ×_Z Y)`.
* `FourierMukai.BaseChange.rightAdjointKernelDiagSumIso`: the isomorphism above.

## References

* [GL26] Example-Claim C.4 (`cmp:ex:unit`), Lemma 5.9 (`lem:neeman23lem5_3`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

open FourierMukai.Duality FourierMukai.IntegralTransform FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
-- AxiomMath's sheafification instances in every universe stop the search for the structure on
-- `D_qc`; those of the small étale site are preferred.
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y Z : AlgebraicSpaces B S hS} {f : Y ⟶ Z}

/-- `RΔ_*(𝒪_Y ⊕ 𝒪_Y⟦n⟧) ≅ RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧`. -/
def pushDiagSumIso (f : Y ⟶ Z) (n : ℤ) :
    (push (pullback.diagonal f)).obj (structureQcObj Y ⊞ (structureQcObj Y)⟦n⟧).obj ≅
      diagKernel f ⊞ (diagKernel f)⟦n⟧ :=
  let F := push (pullback.diagonal f)
  have := preservesBinaryBiproducts_of_preservesBiproducts (Dqc Y).ι
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  F.mapIso ((Dqc Y).ι.mapBiprod _ _) ≪≫ F.mapBiprod _ _ ≪≫
    biprod.mapIso (Iso.refl _) (F.mapIso (((Dqc Y).ι.commShiftIso n).app (structureQcObj Y)) ≪≫
      (F.commShiftIso n).app (structureObj Y))

/-- The kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` as an object of `D_qc(Y ×_Z Y)`, for `f : Y ⟶ Z` proper. -/
def diagSumQc (hf : IsProperHom f) (n : ℤ) : (Dqc (pullback f f)).FullSubcategory :=
  ⟨diagKernel f ⊞ (diagKernel f)⟦n⟧,
    Dqc_of_iso (pushDiagSumIso f n)
      ((pushQc (pullback.diagonal f) (isQuasiCompact_diagonal f hf)
        (isQuasiSeparated_diagonal f)).obj (structureQcObj Y ⊞ (structureQcObj Y)⟦n⟧)).property⟩

/-- `𝐑𝓗om(𝒪_Y ⊕ 𝒪_Y⟦n⟧, 𝒪_Y) ≅ 𝒪_Y ⊕ 𝒪_Y⟦-n⟧`. -/
def qcHomSumStructureIso {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) (n : ℤ) :
    (qcHom adjY (structureQcObj Y ⊞ (structureQcObj Y)⟦n⟧)).obj (structureQcObj Y) ≅
      structureQcObj Y ⊞ (structureQcObj Y)⟦-n⟧ :=
  qcHomBiprodIso adjY _ _ _ ≪≫ biprod.mapIso ((qcHomStructureIso adjY).app _)
    ((qcHomShiftIso adjY _ n).app _ ≪≫
      (shiftFunctor _ (-n)).mapIso ((qcHomStructureIso adjY).app _))

/-- `Δ^×p₂^×𝒪_Y ≅ 𝒪_Y`, as `p₂ ∘ Δ = 𝟙`. -/
def upperTimesDiagonalIso {hZ : B.Contains (⊤_ Scheme.{u})}
    (hΔ : IsQcqsHom hZ (pullback.diagonal f)) (hp : IsQcqsHom hZ (pullback.snd f f))
    (hid : IsQcqsHom hZ (𝟙 Y)) :
    upperTimes (pullback.snd f f) hp ⋙ upperTimes (pullback.diagonal f) hΔ ≅ 𝟭 _ :=
  have hc : IsQcqsHom hZ (pullback.diagonal f ≫ pullback.snd f f) :=
    (pullback.diagonal_snd f).symm ▸ hid
  (upperTimesCompIso _ _ hΔ hp hc).symm ≪≫
    upperTimesCongr (pullback.diagonal_snd f) hc hid ≪≫
      upperTimesIdIso Y hid

/-- **Example-Claim C.4** (`cmp:ex:unit`), the kernel `Kʳ`. Let `f : Y ⟶ Z` be a proper morphism to
a Noetherian algebraic space. The right-adjoint kernel `𝐑𝓗om(K, p₂^!𝒪_Y)` of
`K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` is isomorphic to `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-n⟧`: by Lemma 5.9 of [GL26] for the
diagonal, `𝐑𝓗om(RΔ_*(𝒪_Y ⊕ 𝒪_Y⟦n⟧), p₂^!𝒪_Y) ≅ RΔ_*𝐑𝓗om(𝒪_Y ⊕ 𝒪_Y⟦n⟧, Δ^!p₂^!𝒪_Y)`, and
`Δ^!p₂^!𝒪_Y ≅ 𝒪_Y`.

Source statement: "The kernel $K^r$ is isomorphic to the right-adjoint kernel of
\Cref{prop:right_adjoint_pullback1}."

In print `f` is the structure morphism of a smooth projective curve over a field, and `n = 1`. -/
@[paper GL26 "cmp:ex:unit" "(right-adjoint kernel)"]
def rightAdjointKernelDiagSumIso {hZ : B.Contains (⊤_ Scheme.{u})} (hN : IsNoetherianSpace hZ Z)
    (hf : IsProperHom f) (hp : IsQcqsHom hZ (pullback.snd f f))
    {Q : D B S hS (pullback f f) ⥤ (Dqc (pullback f f)).FullSubcategory}
    (adjZ : (Dqc (pullback f f)).ι ⊣ Q) (n : ℤ) :
    rightAdjointKernel f f hp adjZ (diagSumQc hf n) ≅ diagSumQc hf (-n) :=
  have hY := isNoetherianSpace_of_isProperHom hZ f hN hf
  have hΔ : IsQcqsHom hZ (pullback.diagonal f) :=
    ⟨hY.1, hY.2.1, hp.srcQs, isQuasiCompact_diagonal f hf, isQuasiSeparated_diagonal f⟩
  have hid := isQcqsHom_of_qcqs hZ (𝟙 Y) hY.1 hY.2.1 hY.2.1
  let adjY := coheratorAdj hZ Y hY.1 hY.2.1
  let P := pushQc (pullback.diagonal f) hΔ.qc hΔ.qs
  let M := structureQcObj Y ⊞ (structureQcObj Y)⟦n⟧
  (qcHomMapIso adjZ (ObjectProperty.isoMk _ (pushDiagSumIso f n) :
      P.obj M ≅ diagSumQc hf n)).symm.app _ ≪≫
    (pushQcQcHomUpperTimesIsoApp (pullback.diagonal f) hΔ adjZ adjY M _).symm ≪≫
      P.mapIso ((qcHom adjY M).mapIso ((upperTimesDiagonalIso hΔ hp hid).app _) ≪≫
        qcHomSumStructureIso adjY n) ≪≫
          ObjectProperty.isoMk _ (pushDiagSumIso f (-n))

end FourierMukai.BaseChange

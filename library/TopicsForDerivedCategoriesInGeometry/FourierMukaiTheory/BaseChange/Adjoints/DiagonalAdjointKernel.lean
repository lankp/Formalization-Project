/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.DirectSumShift
public import TopicsForDerivedCategoriesInGeometry.Duality.Independence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperTimesIdentity

/-!
# The right-adjoint kernel of `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧`

Let `f : Y ⟶ Z` be a proper morphism of Noetherian algebraic spaces, with diagonal
`Δ : Y ⟶ Y ×_Z Y` and second projection `p₂`. The right-adjoint kernel `𝐑𝓗om(K, p₂^!𝒪_Y)` of
`K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` is `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-n⟧`.

## Main definitions

* `DCAG.BaseChange.diagSumQc`: the kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧`, as an object of
  `D_qc(Y ×_Z Y)`.
* `DCAG.BaseChange.rightAdjointKernelDiagSumIso`: the isomorphism above.

## References

* [GL26] Example-Claim C.4 (`cmp:ex:unit`), Lemma 5.9 (`lem:neeman23lem5_3`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

open DCAG.Duality DCAG.IntegralTransform DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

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
def upperTimesDiagonalIso
    (hΔ : IsQcqsHom (pullback.diagonal f)) (hp : IsQcqsHom (pullback.snd f f))
    (hid : IsQcqsHom (𝟙 Y)) :
    upperTimes (pullback.snd f f) hp ⋙ upperTimes (pullback.diagonal f) hΔ ≅ 𝟭 _ :=
  have hc : IsQcqsHom (pullback.diagonal f ≫ pullback.snd f f) :=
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
def rightAdjointKernelDiagSumIso (hN : IsNoetherianSpace Z)
    (hf : IsProperHom f) (hp : IsQcqsHom (pullback.snd f f))
    {Q : D B S hS (pullback f f) ⥤ (Dqc (pullback f f)).FullSubcategory}
    (adjZ : (Dqc (pullback f f)).ι ⊣ Q) (n : ℤ) :
    rightAdjointKernel f f hp adjZ (diagSumQc hf n) ≅ diagSumQc hf (-n) :=
  have hY := isNoetherianSpace_of_isProperHom f hN hf
  have hΔ : IsQcqsHom (pullback.diagonal f) :=
    ⟨hY.1, hY.2.1, hp.srcQs, isQuasiCompact_diagonal f hf, isQuasiSeparated_diagonal f⟩
  have hid := isQcqsHom_of_qcqs (𝟙 Y) hY.1 hY.2.1 hY.2.1
  let adjY := coheratorAdj Y hY.1 hY.2.1
  let P := pushQc (pullback.diagonal f) hΔ.qc hΔ.qs
  let M := structureQcObj Y ⊞ (structureQcObj Y)⟦n⟧
  (qcHomMapIso adjZ (ObjectProperty.isoMk _ (pushDiagSumIso f n) :
      P.obj M ≅ diagSumQc hf n)).symm.app _ ≪≫
    (pushQcQcHomUpperTimesIsoApp (pullback.diagonal f) hΔ adjZ adjY M _).symm ≪≫
      P.mapIso ((qcHom adjY M).mapIso ((upperTimesDiagonalIso hΔ hp hid).app _) ≪≫
        qcHomSumStructureIso adjY n) ≪≫
          ObjectProperty.isoMk _ (pushDiagSumIso f (-n))

end DCAG.BaseChange

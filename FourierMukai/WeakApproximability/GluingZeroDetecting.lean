/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.GluingConverse

/-!
# LP Theorem 1.1 with zero-detection generation

The remaining parameter `h09SR` is the classical compact-generation theorem
(Ravenel--Neeman, Stacks Tag 09SR), stated with the paper's zero-detection
notion of generator. It is not a weak-approximability assumption. Everything
else in Setup 4.4 and in the two-stage construction is proved in the preceding
modules.

## Main definitions

* `RelativeWeakApprox.PaperM2.PaperSetupMainMinimal`: The setup for Theorem 1.1, without assuming
  the right-hand side.
* `RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.toGluingSetup`: Setup 4.4 from the data of
  Theorem 1.1, the eventual vanishing and Stacks 09SR.

## Main results

* `RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.hom_shift_eq_zero_of_satisfiesPaperWA`: the
  forward direction.
* `RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.satisfiesPaperWA_iff`: LP Theorem 1.1 with the
  paper's zero-detection generation throughout.
-/

@[expose] public section

namespace RelativeWeakApprox.PaperM2

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeWeakApprox

universe v uZ uD uU

section Declarations

variable (DZ : Type uZ) (D : Type uD) (DU : Type uU)
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- The setup for Theorem 1.1, without assuming the right-hand side. -/
structure PaperSetupMainMinimal where
  /-- The recollement. -/
  R : Recollement DZ D DU
  /-- The `t`-structure on `D`. -/
  tD : TStructure D
  /-- The `t`-structure on `D_Z`. -/
  tZ : TStructure DZ
  /-- The `t`-structure on `D_U`. -/
  tU : TStructure DU
  /-- Weak approximation data on `D_Z`. -/
  approxZ : PaperWeakApproximationData DZ
  /-- Weak approximation data on `D_U`. -/
  approxU : PaperWeakApproximationData DU
  /-- The chosen compact generator of `D_U`. -/
  GU : DU
  /-- The chosen compact generator of `D`. -/
  G' : D
  G'_compact : IsCompactAb G'
  G'_paperGenerates : IsPaperGenerator G'
  /-- The integer with `j^* G' ∈ D_U^{≤ m}`. -/
  m : ℤ
  jStar_G'_mem : tU.le m (R.jStar.obj G')
  [normalized_biproduct : HasBinaryBiproduct (G'⟦m⟧) (R.jShriek.obj GU)]
  tD_compactlyGenerated :
    tD.le 0 = Coprod (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0)
  tZ_compactlyGenerated :
    tZ.le 0 = Coprod (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0)
  tU_compactlyGenerated : tU.le 0 = Coprod (shiftTail GU 0)
  approxZ_t : approxZ.t = tZ
  approxU_t : approxU.t = tU
  approxZ_G : approxZ.G = R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)
  approxU_G : approxU.G = GU

end Declarations

namespace PaperSetupMainMinimal

variable {DZ D DU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

variable (S : PaperSetupMainMinimal DZ D DU)

/-- **Setup 4.4 from the hypotheses of Theorem 1.1.**  The data of `S`, the eventual vanishing
`Hom(G', G'[n]) = 0` for `n ≫ 0` and the classical generation of the compact objects by `G'`
(Stacks 09SR, the argument `hgen`) give Setup 4.4: the common bound `A` is the maximum of the
bounds of the weak approximation data and of a bound with `Hom(G, D^{≤-A}) = 0`, and the glued
`t`-structure is `D^{≤0}` by Lemma 4.3(3). -/
noncomputable def toGluingSetup
    (hG'e : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : S.G' ⟶ S.G'⟦n⟧, f = 0)
    (hgen : IsClassicalGeneratorOnCompacts S.G') :
    GluingSetup DZ D DU := by
  classical
  have hG' : EventuallyHomZero S.G' S.G' := hG'e
  have hGU : IsCompactAb S.GU := S.approxU_G ▸ S.approxU.G_compact
  let hex : ∃ A : ℤ, 0 < A ∧
      (∀ {Y : D}, S.tD.le (-A) Y →
        ∀ f : (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) ⟶ Y, f = 0) :=
    (exists_pos_eventuallyHomZero_and_eq_zero_of_le_neg S.R S.tD S.G' S.GU S.m S.G'_compact
      hGU hG'
      hgen S.tD_compactlyGenerated).imp fun A hA => ⟨hA.1, hA.2.2⟩
  let A₀ : ℤ := hex.choose
  have hA₀pos : 0 < A₀ := hex.choose_spec.1
  have hvan₀ : ∀ {Y : D}, S.tD.le (-A₀) Y →
      ∀ f : (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) ⟶ Y, f = 0 :=
    hex.choose_spec.2
  let A : ℤ := max A₀ (max S.approxZ.A S.approxU.A)
  have hA₀ : A₀ ≤ A := le_max_left _ _
  have hAZ : S.approxZ.A ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAU : S.approxU.A ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpos : 0 < A := lt_of_lt_of_le hA₀pos hA₀
  exact
    { R := S.R
      tD := S.tD
      tZ := S.tZ
      tU := S.tU
      approxZ := S.approxZ.monoBound hAZ
      approxU := S.approxU.monoBound hAU
      GU := S.GU
      G' := S.G'
      G'_compact := S.G'_compact
      G'_paperGenerates := S.G'_paperGenerates
      G'_eventual := hG'e
      m := S.m
      jStar_G'_mem := S.jStar_G'_mem
      tZ_compactlyGenerated := S.tZ_compactlyGenerated
      tU_compactlyGenerated := S.tU_compactlyGenerated
      tD_glued := le_zero_eq_gluedLe_of_le_zero_eq_coprod S.R S.tD S.tZ S.tU S.G' S.GU S.m
        S.jStar_G'_mem S.tD_compactlyGenerated S.tZ_compactlyGenerated
        S.tU_compactlyGenerated
      approxZ_t := S.approxZ_t
      approxU_t := S.approxU_t
      approxZ_G := S.approxZ_G
      approxU_G := S.approxU_G
      A := A
      A_pos := hpos
      approxZ_A := rfl
      approxU_A := rfl
      G_hom_vanishing := fun {Y} hY f =>
        hvan₀ (S.tD.le_monotone (by omega) Y hY) f }

variable [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]

omit [HasCoproducts DZ] [HasCoproducts D] [HasCoproducts DU] in
/-- Forward direction. The only use of generation is as an input to 09SR,
which places the compact `G'` in the finite thick envelope of `W.G`. -/
theorem hom_shift_eq_zero_of_satisfiesPaperWA
    (h09SR : ∀ (G : D), IsPaperGenerator G → IsCompactAb G →
      IsClassicalGeneratorOnCompacts G)
    (h : SatisfiesPaperWA D) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : S.G' ⟶ S.G'⟦n⟧, f = 0 := by
  obtain ⟨W⟩ := h
  have hgen : IsClassicalGeneratorOnCompacts W.G :=
    h09SR W.G W.G_paperGenerates W.G_compact
  have hmem : (ObjectProperty.singleton W.G).triangEnvelope S.G' :=
    hgen S.G' S.G'_compact
  exact eventuallyHomZero_self_of_mem_triangEnvelope W hmem

/-- LP Theorem 1.1 with the paper's zero-detection generation throughout. -/
theorem satisfiesPaperWA_iff
    (h09SR : ∀ (G : D), IsPaperGenerator G → IsCompactAb G →
      IsClassicalGeneratorOnCompacts G) :
    SatisfiesPaperWA D ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : S.G' ⟶ S.G'⟦n⟧, f = 0 :=
  ⟨S.hom_shift_eq_zero_of_satisfiesPaperWA h09SR,
    fun h => satisfiesPaperWA_of_setup
      (S.toGluingSetup h (h09SR S.G' S.G'_paperGenerates S.G'_compact))⟩

end PaperSetupMainMinimal

end RelativeWeakApprox.PaperM2

#print axioms RelativeWeakApprox.PaperM2.isPaperGenerator_biprod_shift_jShriek
#print axioms RelativeWeakApprox.PaperM2.isCompactAb_and_isPaperGenerator_biprod_shift_jShriek
#print axioms RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.toGluingSetup
#print axioms RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.hom_shift_eq_zero_of_satisfiesPaperWA
#print axioms RelativeWeakApprox.PaperM2.PaperSetupMainMinimal.satisfiesPaperWA_iff

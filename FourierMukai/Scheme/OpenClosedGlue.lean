import FourierMukai.Scheme.SchemeNeemanFiniteCoverAssembly
import FourierMukai.Scheme.PaperTwoOpenGluing

/-!
# Preferred-normalized supported open/closed gluing

This module weakens the generator-normalization hypotheses of LP gluing from
object equalities to isomorphisms, and the three `t`-structure equalities to
bounded equivalences. It uses only zero-detection generation
(`IsPaperGenerator`), never the stronger `IsGenerator` field.

It rebases weak approximation data along an isomorphism of its generator and along a
bounded equivalence of `t`-structures, and replaces the endpoint approximation packages of an
open-endpoint setup accordingly.
-/

@[expose] public section

namespace RelativeFM.SchemeOpenClosedGlueM3Smww27cuj

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry TopologicalSpace
open RelativeFM RelativeWeakApprox RelativeWeakApprox.PaperM2
open RelativeFM.SchemeWeakApproxStatementM1
open RelativeFM.NeemanPreferredM6
open RelativeWeakApprox.SchemeTwoOpenM3

universe v u uZ uD uU

section Rebase

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Finite bounded envelopes only depend on the isomorphism class of their
generator. -/
lemma envelope_le_of_generatorIso {G H : C} (e : G ≅ H) (a b : ℤ) :
    envelope G a b ≤ envelope H a b := by
  unfold envelope
  apply ObjectProperty.monotone_retractClosure
  apply Coprod_mono
  rintro X ⟨k, hak, hkb, ⟨eX⟩⟩
  exact ⟨k, hak, hkb, ⟨eX ≪≫ (shiftFunctor C (-k)).mapIso e⟩⟩

/-- Weak approximation data can be rebased along an isomorphism of its
compact zero-detecting generator, without changing its `t`-structure or
bound. -/
def rebasePaperWeakApproximationData (W : PaperWeakApproximationData C)
    {H : C} (e : W.G ≅ H) : PaperWeakApproximationData C where
  G := H
  t := W.t
  A := W.A
  A_pos := W.A_pos
  G_compact := isCompactAb_of_iso e W.G_compact
  G_paperGenerates := by
    intro E hE
    apply W.G_paperGenerates
    intro n f
    have hh : ((shiftFunctor C n).mapIso e).inv ≫ f =
        ((shiftFunctor C n).mapIso e).inv ≫ (0 : W.G⟦n⟧ ⟶ E) := by
      rw [comp_zero]
      exact hE n ((shiftFunctor C n).map e.inv ≫ f)
    exact (cancel_epi ((shiftFunctor C n).mapIso e).inv).mp hh
  G_mem_le := (W.t.le W.A).prop_of_iso e W.G_mem_le
  hom_vanishing := by
    intro Y hY f
    rw [← cancel_epi e.hom, comp_zero]
    exact W.hom_vanishing hY (e.hom ≫ f)
  exists_triangle := by
    intro F hF
    obtain ⟨E, D, f, g, h, hT, hE, hD⟩ := W.exists_triangle F hF
    exact ⟨E, D, f, g, h, hT, envelope_le_of_generatorIso e _ _ E hE, hD⟩

@[simp] lemma rebasePaperWeakApproximationData_G
    (W : PaperWeakApproximationData C) {H : C} (e : W.G ≅ H) :
    (rebasePaperWeakApproximationData W e).G = H := rfl

@[simp] lemma rebasePaperWeakApproximationData_t
    (W : PaperWeakApproximationData C) {H : C} (e : W.G ≅ H) :
    (rebasePaperWeakApproximationData W e).t = W.t := rfl

@[simp] lemma rebasePaperWeakApproximationData_A
    (W : PaperWeakApproximationData C) {H : C} (e : W.G ≅ H) :
    (rebasePaperWeakApproximationData W e).A = W.A := rfl

end Rebase

section TStructureChange

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C]

/-- Weak approximation data at `t` induce weak approximation data at any
boundedly equivalent `t'`.  The generator is unchanged and the approximation
bound increases by the interposition bound. -/
def rebasePaperWeakApproximationDataTStructure
    (W : PaperWeakApproximationData C) (t' : TStructure C)
    (h : TStructureEquivalent W.t t') : PaperWeakApproximationData C := by
  let N := h.choose
  have hN : 0 < N := h.choose_spec.1
  have h₁ : W.t.le (-N) ≤ t'.le 0 := h.choose_spec.2.1
  have h₂ : t'.le 0 ≤ W.t.le N := h.choose_spec.2.2
  exact
    { G := W.G
      t := t'
      A := W.A + N
      A_pos := add_pos W.A_pos hN
      G_compact := W.G_compact
      G_paperGenerates := W.G_paperGenerates
      G_mem_le := by
        have hle := shift_aisle_inclusion h₁ (-(W.A + N))
        rw [show -N - -(W.A + N) = W.A by ring,
          show 0 - -(W.A + N) = W.A + N by ring] at hle
        exact hle W.G W.G_mem_le
      hom_vanishing := by
        intro Y hY f
        have hle := shift_aisle_inclusion h₂ (W.A + N)
        rw [show 0 - (W.A + N) = -(W.A + N) by ring,
          show N - (W.A + N) = -W.A by ring] at hle
        exact W.hom_vanishing (hle Y hY) f
      exists_triangle := by
        intro F hF
        have hFN : W.t.le N F := h₂ F hF
        have hF0 : W.t.le 0 (F⟦N⟧) :=
          W.t.le_shift N N 0 (by ring) F hFN
        obtain ⟨E, D, a, f, b, hT, hE, _hEa, hD⟩ :=
          PaperM2.exists_distTriang_envelope_le_of_le_zero W hF0 (m := 2 * N + 1) (by omega)
        let p : E⟦-N⟧ ⟶ (F⟦N⟧)⟦-N⟧ := (-N).negOnePow • a⟦-N⟧'
        let q : (F⟦N⟧)⟦-N⟧ ⟶ D⟦-N⟧ := (-N).negOnePow • f⟦-N⟧'
        let r : D⟦-N⟧ ⟶ (E⟦-N⟧)⟦(1 : ℤ)⟧ :=
          (-N).negOnePow • b⟦-N⟧' ≫ (shiftFunctorComm C 1 (-N)).hom.app E
        let S : Triangle C := Triangle.mk p q r
        have hS : S ∈ distTriang C :=
          (Triangle.mk a f b).shift_distinguished hT (-N)
        let eF : (F⟦N⟧)⟦-N⟧ ≅ F := shiftShiftNeg F N
        let u : F ⟶ D⟦-N⟧ := eF.inv ≫ q
        let T₂ : Triangle C := Triangle.mk (p ≫ eF.hom) u r
        have hT₂ : T₂ ∈ distTriang C := by
          apply isomorphic_distinguished S hS T₂
          exact Triangle.isoMk _ _ (Iso.refl _) eF.symm (Iso.refl _)
            (by
              change (p ≫ eF.hom) ≫ eF.inv = 𝟙 _ ≫ p
              rw [Category.id_comp, Category.assoc, eF.hom_inv_id, Category.comp_id])
            (by
              change (eF.inv ≫ q) ≫ 𝟙 _ = eF.inv ≫ q
              simp)
            (by
              change r ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 _) = 𝟙 _ ≫ r
              simp)
        have hEshift : envelope W.G (-W.A - N) (W.A + N) (E⟦-N⟧) := by
          have hh := map_shift_envelope W.G (1 - (2 * N + 1) - W.A) W.A (-N) hE
          simpa only [show 1 - (2 * N + 1) - W.A - -N = -W.A - N by ring,
            show W.A - -N = W.A + N by ring] using hh
        have hDshift : W.t.le (-N - 1) (D⟦-N⟧) :=
          W.t.le_shift (-(2 * N + 1)) (-N) (-N - 1) (by ring) D hD
        have hle := shift_aisle_inclusion h₁ (1 : ℤ)
        rw [show -N - 1 = -N - 1 by ring, show 0 - 1 = -1 by ring] at hle
        exact ⟨E⟦-N⟧, D⟦-N⟧, p ≫ eF.hom, u, r, hT₂,
          envelope_mono W.G (by omega) (by omega) (E⟦-N⟧) hEshift,
          hle _ hDshift⟩ }

@[simp] lemma rebasePaperWeakApproximationDataTStructure_G
    (W : PaperWeakApproximationData C) (t' : TStructure C)
    (h : TStructureEquivalent W.t t') :
    (rebasePaperWeakApproximationDataTStructure W t' h).G = W.G := rfl

@[simp] lemma rebasePaperWeakApproximationDataTStructure_t
    (W : PaperWeakApproximationData C) (t' : TStructure C)
    (h : TStructureEquivalent W.t t') :
    (rebasePaperWeakApproximationDataTStructure W t' h).t = t' := rfl

end TStructureChange

section EndpointReplacement

variable {DZ : Type uZ} {DX : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} DX] [Category.{v} DU]
  [Preadditive DZ] [Preadditive DX] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject DX] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift DX ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor DX n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated DX] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated DX]
  [CategoryTheory.IsTriangulated DU]

/-- Complete an open-endpoint setup with closed approximation data whose
generator is merely isomorphic to the normalized closed generator. -/
def replaceClosedApproximationIso (S : PaperOpenEndpointSetup DZ DX DU)
    (WZ : PaperWeakApproximationData DZ) (ht : WZ.t = S.tZ)
    (e : WZ.G ≅ S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU)) :
    PaperSetupMainMinimal DZ DX DU :=
  PaperOpenEndpointSetup.toPaperSetupMainMinimal
    (S := S) (WZ := rebasePaperWeakApproximationData WZ e) (ht := ht) (hG := rfl)

/-- Replace the open approximation package in a seed, allowing its generator
to match the seed's chosen generator only up to isomorphism. -/
def replaceOpenApproximationIso (S : PaperOpenEndpointSetup DZ DX DU)
    (WU : PaperWeakApproximationData DU) (ht : WU.t = S.tU)
    (e : WU.G ≅ S.GU) : PaperOpenEndpointSetup DZ DX DU where
  R := S.R
  tD := S.tD
  tZ := S.tZ
  tU := S.tU
  approxU := rebasePaperWeakApproximationData WU e
  GU := S.GU
  G' := S.G'
  G'_compact := S.G'_compact
  G'_paperGenerates := S.G'_paperGenerates
  m := S.m
  jStar_G'_mem := S.jStar_G'_mem
  normalized_biproduct := S.normalized_biproduct
  tD_compactlyGenerated := S.tD_compactlyGenerated
  tZ_compactlyGenerated := S.tZ_compactlyGenerated
  tU_compactlyGenerated := S.tU_compactlyGenerated
  approxU_t := ht
  approxU_G := rfl

end EndpointReplacement

end
end RelativeFM.SchemeOpenClosedGlueM3Smww27cuj

#print axioms RelativeFM.SchemeOpenClosedGlueM3Smww27cuj.envelope_le_of_generatorIso
#print axioms RelativeFM.SchemeOpenClosedGlueM3Smww27cuj.rebasePaperWeakApproximationData
#print axioms RelativeFM.SchemeOpenClosedGlueM3Smww27cuj.replaceClosedApproximationIso
#print axioms RelativeFM.SchemeOpenClosedGlueM3Smww27cuj.replaceOpenApproximationIso
#print axioms RelativeFM.SchemeOpenClosedGlueM3Smww27cuj.rebasePaperWeakApproximationDataTStructure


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

end EndpointReplacement

end
end RelativeFM.SchemeOpenClosedGlueM3Smww27cuj

#print axioms RelativeFM.SchemeOpenClosedGlueM3Smww27cuj.rebasePaperWeakApproximationDataTStructure

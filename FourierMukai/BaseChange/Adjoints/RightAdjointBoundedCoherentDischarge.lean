/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherent
import FourierMukai.Reflexivity.InvolutionDischarge
import FourierMukai.BaseChange.Properness.CoherentTestObjects
import FourierMukai.BaseChange.Properness.PerfectViaCoherent
import FourierMukai.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
import FourierMukai.Perfectness.Locality.Discharge

/-!
# GL26 Corollary 9.4, unconditional

GL26 Corollary 9.4 with every input proved.

## Main results

* `rightAdjointPreservesDbCoh_unconditional`: **Corollary 9.4**
  (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), for every right adjoint of
  `Φ_K`.

## Implementation notes

`rightAdjointPreservesDbCoh_unconditional` is
`Spaces.BaseChangeAdjoints.dbCoh_obj_of_adjunction_transformOver` with the tagged input Stacks 0GFI
supplied (`tag0GFIQuasiPerfect`).  Non-vacuity: the hypotheses (Setup 2.20 with `K ∈ D_qc`
pseudo-coherent and relatively perfect over `Y₂`) hold for `S' = h_S` affine Noetherian,
`f₁ = f₂ = 𝟙` and `K = 0` (`setup_hypotheses_satisfiable_unconditional`).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Setup 2.20, Lemmas 5.3, 5.15, Proposition 6.2, Proposition 9.3,
  Corollary 9.4.

## Tags

Fourier–Mukai transform, right adjoint, relatively perfect, bounded coherent, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`),
unconditional, for every right adjoint of `Φ_K`.  Let `S'` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S'` proper morphisms and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively
perfect over `Y₂`.  Then every right adjoint of a functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing
`Φ_K` maps `D^b_coh(Y₂)` into `D^b_coh(Y₁)`.

Source statement: "Let `K ∈ D_qc(Y₁ ×_S Y₂)` be pseudocoherent and relatively perfect over each
`Y_i`.  Then the right adjoint `Φ_{K^r}` restricts to `D^b_coh`; therefore `Φ_K ⊣ Φ_{K^r}` on
`D^b_coh`."  In Setup 2.20 the `f_i` are moreover flat; neither flatness nor relative perfectness
over `Y₁` is needed.  Right adjoints are unique up to isomorphism, so the statement for every right
adjoint is the statement for `Φ_{K^r}` (`dbCoh_obj_of_rightAdjointKernel`); the adjunction on
`D^b_coh` is `exists_adjunction_dbCoh_rightAdjointKernel`. -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "for every right adjoint of Φ_K"]
theorem rightAdjointPreservesDbCoh_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K)
    (hKpc : IsPseudoCoherent _ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
    (e : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K)
    (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory) (adj : F ⊣ R)
    (A : (Dqc Y₂).FullSubcategory) (hA : DbCoh Y₂ A.obj) : DbCoh Y₁ (R.obj A).obj :=
  Spaces.BaseChangeAdjoints.dbCoh_obj_of_adjunction_transformOver (tag0GFIQuasiPerfect B S hS) hZ
    f₁ f₂ hS' hf₁ hf₂ K hKq hKpc h2 F e R adj A hA

end RelativeFM.SpacesVerified.BaseChangeAdjoints

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AffineBlowUpComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.ReesTransport

/-!
# The blowup of an affine scheme

Let `K` be an ideal of a ring `R`. The scheme `Proj` of the Rees algebra of `K` is, over `Spec R`,
the blowup of `Spec R` in the ideal sheaf given by `K`.

## Main results

* `DCAG.Blowup.nonempty_over_iso_blowUpToBase`

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Blowup

variable (R : Type u) [CommRing R] (K : Ideal R)

/-- The global sections of the ideal sheaf given by an ideal `L` of the global functions are `L`. -/
theorem ideal_ofIdealTop_top {X : Scheme.{u}} [IsAffine X] (L : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop L).ideal ⟨⊤, isAffineOpen_top X⟩ = L := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal,
    show (homOfLE (le_top (a := (⊤ : X.Opens)))) = 𝟙 _ from rfl]
  simp

/-- For an ideal sheaf `ℐ` on `Spec R`, the affine blowup in the ideal of its global sections is the
blowup in `ℐ`. -/
private lemma exists_isIso_comp_blowUpToBase_Spec
    (ℐ : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ c : blowUpSpec (ℐ.ideal ⟨⊤, isAffineOpen_top _⟩) ⟶ DCAG.Blowup.blowUp ℐ, IsIso c ∧
      c ≫ DCAG.Blowup.blowUpToBase ℐ =
        toSpec (ℐ.ideal ⟨⊤, isAffineOpen_top _⟩) ≫
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
  set U : (Spec (CommRingCat.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hκ : (DCAG.RelativeProj.isAffineOpen U).isoSpec.inv ≫ U.1.ι =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    change (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec = _
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have hι : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso _).hom)
  have h := DCAG.Blowup.isPullback_blowUpChart ℐ U
  refine ⟨DCAG.Blowup.blowUpChart ℐ U,
    MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) h hι, ?_⟩
  exact h.w.symm.trans ((congrArg (· ≫ U.1.ι) (chartToOpen_eq ℐ U)).trans
    ((Category.assoc _ _ _).trans (congrArg (toSpec (ℐ.ideal U) ≫ ·) hκ)))

/-- An isomorphism of rings that maps `K` to `L` gives an isomorphism of the blowups. -/
private lemma exists_isIso_comp_toSpec (A : CommRingCat.{u}) (e : A ≅ CommRingCat.of R)
    (L : Ideal A) (hL : Ideal.map e.inv.hom K = L) :
    ∃ θ : blowUpSpec K ⟶ blowUpSpec L, IsIso θ ∧
      θ ≫ toSpec L = toSpec K ≫ Spec.map (CommRingCat.ofHom e.hom.hom) := by
  have h₁ : e.inv.hom.comp e.hom.hom = RingHom.id A :=
    congrArg CommRingCat.Hom.hom e.hom_inv_id
  have h₂ : e.hom.hom.comp e.inv.hom = RingHom.id R :=
    congrArg CommRingCat.Hom.hom e.inv_hom_id
  have hK : Ideal.map e.hom.hom L = K := by rw [← hL, Ideal.map_map, h₂, Ideal.map_id]
  exact ⟨Proj.map (reesGradedHom e.hom.hom L K hK) (Proj.irrelevant_le_map_of_surjective _
      (surjective_reesGradedHom e.hom.hom L K hK e.inv.hom hL h₂)),
    isIso_map_reesGradedHom e.hom.hom L K hK e.inv.hom hL h₁ h₂,
    map_reesGradedHom_comp_toSpec e.hom.hom L K hK _⟩

/-- The blowup of `Spec R` in an ideal `K` is the blowup in the ideal sheaf given by `K`. -/
theorem nonempty_over_iso_blowUpToBase :
    Nonempty (Over.mk (toSpec K) ≅
      Over.mk (AlgebraicGeometry.blowUpToBase
        (Scheme.IdealSheafData.ofIdealTop
          (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom K)))) := by
  set e := Scheme.ΓSpecIso (CommRingCat.of R)
  set ℐ := Scheme.IdealSheafData.ofIdealTop (Ideal.map e.inv.hom K)
  obtain ⟨θ, _, hθ⟩ := exists_isIso_comp_toSpec R K _ e (ℐ.ideal ⟨⊤, isAffineOpen_top _⟩)
    (ideal_ofIdealTop_top _).symm
  obtain ⟨c, _, hc⟩ := exists_isIso_comp_blowUpToBase_Spec R ℐ
  have h : (θ ≫ c) ≫ DCAG.Blowup.blowUpToBase ℐ = toSpec K := by
    rw [Category.assoc, hc, ← Category.assoc, hθ, Category.assoc, ← Spec.map_comp,
      CommRingCat.ofHom_hom, e.inv_hom_id, Spec.map_id, Category.comp_id]
  have i : Over.mk (toSpec K) ≅ Over.mk (DCAG.Blowup.blowUpToBase ℐ) :=
    Over.isoMk (asIso θ ≪≫ asIso c) h
  exact ⟨i ≪≫ blowUpOverIso ℐ⟩

end DCAG.Blowup

end

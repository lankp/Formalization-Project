/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesSpecStructureHomogeneous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesComapHomogeneousSections
public import SchemeTheory.CohomologyOfSchemes.ReesSpecStructureSections

/-!
# Homogeneous elements as functions on the relative spectrum

Let `X` be a scheme over `Spec A`, `I` an ideal of `A` with Rees algebra `B`, and `X'` the relative
spectrum of `⨁ₙ (I 𝒪_X)ⁿ`.  A homogeneous element `b` of `B` of degree `k` defines a function on
`X'`: the global section of `(I 𝒪_X)ᵏ` given by `b`.

## Main results

* `specAlgebraRingHom_reesSpecStructure_reesGrading`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01LX, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.Blowup DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology

universe u

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- The isomorphism of the algebra `B` over `Spec A` with the direct image of `𝒪_{Spec B}` is that
of `B` on global sections. -/
theorem specReesAlgebraSheafIso_inv_right_app_top (b : ↥(reesAlgebra I)) :
    (specReesAlgebraSheafIso I).inv.right.hom.app (op ⊤)
        ((Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).inv.hom b) =
      specReesSectionsEquiv I b := by
  let := isQuasicoherent_pushforwardAlgebra (reesSpecToBase I)
  rw [show (specReesAlgebraSheafIso I).inv.right.hom.app (op ⊤) =
    CommRingCat.ofHom ((specReesPushforwardSectionsEquiv I).symm :
      ↥((pushforwardAlgebra (reesSpecToBase I)).sections ⊤) →+*
        ↥((specReesAlgebraSheaf I).sections ⊤)) from
    AlgebraSheaf.algebraHom_right_app_top _ _ _]
  have h2 : (Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).hom.hom
      ((Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).inv.hom b) = b :=
    congrArg (fun φ : CommRingCat.of ↥(reesAlgebra I) ⟶ CommRingCat.of ↥(reesAlgebra I) ↦
      φ.hom b) (Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).inv_hom_id
  exact congrArg (specReesSectionsEquiv I) h2

/-- The global function on `X` given by `a ∈ A` is the image of `a` under the structure morphism. -/
theorem ringSectionToGamma_baseRingToSections_top (a : A) :
    ringSectionToGamma (baseRingToSections A X (op (⊤ : X.left.Opens)) a) =
      (X.hom.app (⊤ : (Spec (.of A)).Opens)) (specTopEquiv a) := by
  exact congr($(X.left.ringCatSheaf.obj.map_id (op (⊤ : X.left.Opens))).hom
    (((Scheme.ΓSpecIso (.of A)).inv ≫ X.hom.appTop).hom a))

/-- The surjection to `⨁ₙ (I 𝒪_X)ⁿ` takes a homogeneous element `b` to the global section of
`(I 𝒪_X)ᵏ` given by `b`. -/
private theorem psi_app_unit_gen {K : X.left.IdealSheafData}
    (hK : K = (specIdealSheaf I).comap X.hom) (k : ℕ) (b : ↥(reesGrading I k))
    (σ : (reesPiece K (k : ℤ)).val.obj (op (⊤ : X.left.Opens)))
    (hσ : reesPieceAmbient K (k : ℤ) ⊤ σ =
      ringSectionToGamma (baseRingToSections A X (op ⊤) (reesElt I b))) :
    (hK ▸ reesComapPullbackHom X.hom (specIdealSheaf I) :
        (algebraPullback X.hom).obj (specReesAlgebraSheaf I) ⟶
          reesAlgebraSheaf K).right.hom.app (op ⊤)
        (((algebraPullbackPushforwardAdjunction X.hom).unit.app
          (specReesAlgebraSheaf I)).right.hom.app (op ⊤)
          (specReesSectionsEquiv I (b : ↥(reesAlgebra I)))) =
      (reesGradedAlgebra K).ungradedIncl (k : ℤ) σ := by
  subst hK
  have hcomp : (reesComapPullbackHom X.hom (specIdealSheaf I)).right.hom.app (op ⊤)
      (((algebraPullbackPushforwardAdjunction X.hom).unit.app
        (specReesAlgebraSheaf I)).right.hom.app (op ⊤)
        (specReesSectionsEquiv I (b : ↥(reesAlgebra I)))) =
      (reesGradedAlgebra ((specIdealSheaf I).comap X.hom)).ungradedIncl (k : ℤ)
        ((reesPieceComap X.hom (specIdealSheaf I) (k : ℤ)).val.app (op ⊤)
          (specReesSection I k b)) :=
    (reesComapPullbackHom_app_unit X.hom (specIdealSheaf I)
      (specReesSectionsEquiv I (b : ↥(reesAlgebra I)))).trans
      (reesComapSections_specReesSectionsEquiv I X.hom k b)
  refine hcomp.trans (congrArg ((reesGradedAlgebra ((specIdealSheaf I).comap X.hom)).ungradedIncl
    (k : ℤ)) ?_)
  refine reesPieceAmbient_injective ((specIdealSheaf I).comap X.hom) (k : ℤ)
    (Int.natCast_nonneg k) ⊤ ?_
  refine Eq.trans (reesPieceAmbient_comap X.hom (specIdealSheaf I) (k : ℤ) ⊤
    (specReesSection I k b)) ?_
  refine Eq.trans (congrArg (fun z ↦ (X.hom.app (⊤ : (Spec (.of A)).Opens)) z)
    (reesPieceAmbient_specReesSection I k b)) ?_
  exact (hσ.trans (ringSectionToGamma_baseRingToSections_top X (reesElt I b))).symm

/-- The homomorphism from `B` to the functions on `X'` takes a homogeneous element of degree `k` to
the global section of `(I 𝒪_X)ᵏ` that it defines. -/
theorem specAlgebraRingHom_reesSpecStructure_reesGrading (k : ℕ)
    (b : ↥(reesGrading I k)) :
    specAlgebraRingHom ↥(reesAlgebra I)
        (reesClosedImmersion I X ≫ pullback.fst (Over.mk (reesSpecToBase I)).hom X.hom)
        (b : ↥(reesAlgebra I)) =
      (pushforwardAlgebraIso
            (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.right.hom.app (op ⊤)
        ((reesGradedAlgebra (baseIdealSheaf A I X.hom)).ungradedIncl (k : ℤ)
          ((gradedReesSection I X b).eval (op (⊤ : X.left.Opens)))) := by
  have hψ := psi_app_unit_gen I X (baseIdealSheaf_eq_comap_specIdealSheaf I X) k b
    ((gradedReesSection I X b).eval (op (⊤ : X.left.Opens)))
    (reesPieceAmbient_gradedReesSection I X b (op (⊤ : X.left.Opens)))
  have happ := congrArg (fun φ : Γ(Spec (.of ↥(reesAlgebra I)), ⊤) ⟶
      Γ((reesRelativeSpec I X).left, ⊤) ↦ φ.hom
    ((Scheme.ΓSpecIso (.of ↥(reesAlgebra I))).inv.hom b)) (appTop_reesSpecStructure I X)
  refine happ.trans ?_
  refine Eq.trans (congrArg (fun z ↦
    (pushforwardAlgebraIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.right.hom.app
        (op ⊤)
      ((baseReesComapPullbackHom I X).right.hom.app (op ⊤)
        (((algebraPullbackPushforwardAdjunction X.hom).unit.app
          (specReesAlgebraSheaf I)).right.hom.app (op ⊤) z)))
    (specReesAlgebraSheafIso_inv_right_app_top I b)) ?_
  exact congrArg (fun z ↦
    (pushforwardAlgebraIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.right.hom.app
      (op ⊤) z) hψ

end DCAG.Cohomology.FormalFunctions

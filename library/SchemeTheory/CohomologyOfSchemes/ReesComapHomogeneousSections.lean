/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesComapHomogeneousSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesComapLocallySurjective

/-!
# Inverse images of homogeneous elements of a Rees algebra

Let `I` be an ideal of a ring `A` with Rees algebra `B = ⨁ₙ Iⁿ`, and `g : Z ⟶ Spec A` a morphism of
schemes.  The homomorphism `B ⟶ Γ(Z, ⨁ₙ (I 𝒪_Z)ⁿ)` sends an element of `Iᵏ` to its inverse image in
degree `k`.

## Main definitions

* `specReesSection`: the global section of `Ĩᵏ` given by a homogeneous element of degree `k`.

## Main results

* `specReesSectionsEquiv_reesGrading`: the isomorphism of `B` with the global sections of `⨁ₙ Ĩⁿ` on
  homogeneous elements.
* `reesComapSections_specReesSectionsEquiv`: the inverse image of a homogeneous element.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01OG, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Blowup DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology
open DCAG.RelativeProj

universe u

namespace DCAG.Blowup

/-! ### Homogeneous elements and isomorphisms of rings -/

variable {R R' : Type*} [CommRing R] [CommRing R'] (e : R ≃+* R')

/-- The isomorphism of Rees algebras given by an isomorphism of rings preserves degrees. -/
theorem reesAlgebraCongr_mem_reesGrading {I : Ideal R} {J : Ideal R'}
    (h : J = I.map (e : R →+* R')) {k : ℕ} (b : ↥(reesGrading I k)) :
    reesAlgebraCongr e h (b : ↥(reesAlgebra I)) ∈ reesGrading J k := by
  intro i hi
  change (((b : ↥(reesAlgebra I)) : Polynomial R).map (e : R →+* R')).coeff i = 0
  rw [Polynomial.coeff_map, b.2 i hi, map_zero]

/-- On the elements of degree `k` the isomorphism of Rees algebras is the isomorphism of rings. -/
theorem coe_reesGradingEquivPow_symm_reesAlgebraCongr {I : Ideal R} {J : Ideal R'}
    (h : J = I.map (e : R →+* R')) {k : ℕ} (b : ↥(reesGrading I k)) :
    ((reesGradingEquivPow J k).symm
        ⟨reesAlgebraCongr e h (b : ↥(reesAlgebra I)),
          reesAlgebraCongr_mem_reesGrading e h b⟩ : R') =
      e ((reesGradingEquivPow I k).symm b : R) := by
  rw [coe_reesGradingEquivPow_symm, coe_reesGradingEquivPow_symm]
  exact Polynomial.coeff_map _ _

/-! ### Homogeneous sections over an affine open -/

/-- The section of `Jᵏ` over an affine open with the same underlying function as `c`. -/
private theorem eq_compare_symm_reesGradedPieceEquiv_symm {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (k : ℕ) (c : ↥(reesGrading (J.ideal U) k))
    (σ : (reesPiece J (k : ℤ)).val.obj (op U.1))
    (hσ : reesPieceAmbient J (k : ℤ) U.1 σ =
      ((reesGradingEquivPow (J.ideal U) k).symm c : Γ(X, U.1))) :
    σ = ((reesSituationModel J).compare U k).symm
      ((AlgebraicGeometry.reesGradedPieceEquiv J U k).symm c) := by
  have hpe : ((AlgebraicGeometry.reesPieceEquiv J U k)
        ((AlgebraicGeometry.reesGradedPieceEquiv J U k).symm c) : Γ(X, U.1)) =
      ((reesGradingEquivPow (J.ideal U) k).symm c : Γ(X, U.1)) :=
    congrArg (fun z : ↥(J.ideal U ^ k) ↦ (z : Γ(X, U.1)))
      ((AlgebraicGeometry.reesPieceEquiv J U k).apply_symm_apply _)
  refine reesPieceAmbient_injective J (k : ℤ) (Int.natCast_nonneg k) U.1 (hσ.trans ?_)
  refine hpe.symm.trans (Eq.trans ?_
    (((reesSituationModel J).coe_reesPieceEquiv_compare U k _).trans
      (reesPieceAffineEquiv_coe J (k : ℤ) (Int.natCast_nonneg k) U _)))
  exact congrArg (fun z ↦ ((AlgebraicGeometry.reesPieceEquiv J U k z) : Γ(X, U.1)))
    (((reesSituationModel J).compare U k).apply_symm_apply _).symm

/-- On an affine open the isomorphism of the Rees algebra of the ideal with the sections of `⨁ₙ Jⁿ`
sends a homogeneous element of degree `k` to the section of degree `k` with the same underlying
function. -/
theorem reesSectionsRingEquiv_coe_reesGrading {X : Scheme.{u}} (J : X.IdealSheafData)
    (U : X.affineOpens) (k : ℕ) (c : ↥(reesGrading (J.ideal U) k))
    (σ : (reesPiece J (k : ℤ)).val.obj (op U.1))
    (hσ : reesPieceAmbient J (k : ℤ) U.1 σ =
      ((reesGradingEquivPow (J.ideal U) k).symm c : Γ(X, U.1))) :
    reesSectionsRingEquiv J U (c : ↥(reesAlgebra (J.ideal U))) =
      (reesGradedAlgebra J).ungradedIncl (k : ℤ) σ := by
  have h1 : (AlgebraicGeometry.reesSectionRingEquiv J U) (DirectSum.of
        ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) k
        ((AlgebraicGeometry.reesGradedPieceEquiv J U k).symm c)) =
      (c : ↥(reesAlgebra (J.ideal U))) :=
    (AlgebraicGeometry.reesSectionToAddHom_of J U k _).trans
      (congrArg (fun z : ↥(reesGrading (J.ideal U) k) ↦ (z : ↥(reesAlgebra (J.ideal U))))
        ((AlgebraicGeometry.reesGradedPieceEquiv J U k).apply_symm_apply c))
  have h1' : (AlgebraicGeometry.reesSectionRingEquiv J U).symm
        (c : ↥(reesAlgebra (J.ideal U))) =
      DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) k
        ((AlgebraicGeometry.reesGradedPieceEquiv J U k).symm c) := by
    rw [← h1, RingEquiv.symm_apply_apply]
  have hs : ((reesSituationModel J).sectionRingEquiv U).symm
        (DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) k
          ((AlgebraicGeometry.reesGradedPieceEquiv J U k).symm c)) =
      DirectSum.of ((reesSituation J).sectionPieces U.1) k
        (((reesSituationModel J).compare U k).symm
          ((AlgebraicGeometry.reesGradedPieceEquiv J U k).symm c)) :=
    (reesSituationModel J).sectionInv_of U k _
  refine Eq.trans ?_ (congrArg ((reesGradedAlgebra J).ungradedIncl (k : ℤ))
    (eq_compare_symm_reesGradedPieceEquiv_symm J U k c σ hσ)).symm
  change DCAG.RelativeSpec.totalSectionsRingEquiv X (reesGradedAlgebra J)
      (fun i j W a b ↦ reesMultiplication_comm J i j W a b) U.2
      (Situation.sectionRingTotalEquiv (reesSituation J) U.1
        (((reesSituationModel J).sectionRingEquiv U).symm
          ((AlgebraicGeometry.reesSectionRingEquiv J U).symm
            (c : ↥(reesAlgebra (J.ideal U)))))) = _
  rw [h1', hs]
  exact congrArg _ (Situation.sectionRingToTotal_of (reesSituation J) U.1 k _)

end DCAG.Blowup

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A)

/-! ### Homogeneous global sections -/

/-- The function given by a homogeneous element of degree `k` lies in the `k`-th power of the ideal.
-/
theorem specTopEquiv_reesElt_mem (k : ℕ) (b : ↥(reesGrading I k)) :
    specTopEquiv (reesElt I b) ∈
      (specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top (Spec (.of A))⟩ ^ k := by
  rw [specIdealSheaf_ideal_top, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (reesElt_mem I b)

/-- The global section of `Ĩᵏ` given by a homogeneous element of degree `k` of the Rees algebra. -/
def specReesSection (k : ℕ) (b : ↥(reesGrading I k)) :
    (reesPiece (specIdealSheaf I) (k : ℤ)).val.obj (op (⊤ : (Spec (.of A)).Opens)) :=
  (reesPieceAffineEquiv (specIdealSheaf I) (k : ℤ) (Int.natCast_nonneg k)
      ⟨⊤, isAffineOpen_top (Spec (.of A))⟩).symm
    ⟨specTopEquiv (reesElt I b), specTopEquiv_reesElt_mem I k b⟩

/-- The function underlying this section. -/
theorem reesPieceAmbient_specReesSection (k : ℕ) (b : ↥(reesGrading I k)) :
    reesPieceAmbient (specIdealSheaf I) (k : ℤ) ⊤ (specReesSection I k b) =
      specTopEquiv (reesElt I b) :=
  (reesPieceAffineEquiv_coe (specIdealSheaf I) (k : ℤ) (Int.natCast_nonneg k)
      ⟨⊤, isAffineOpen_top (Spec (.of A))⟩ _).symm.trans
    (congrArg (fun z : ↥((specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top (Spec (.of A))⟩ ^ k) ↦
        (z : Γ(Spec (.of A), ⊤)))
      ((reesPieceAffineEquiv (specIdealSheaf I) (k : ℤ) (Int.natCast_nonneg k)
        ⟨⊤, isAffineOpen_top (Spec (.of A))⟩).apply_symm_apply _))

/-- The isomorphism of the Rees algebra with the global sections of `⨁ₙ Ĩⁿ` sends a homogeneous
element of degree `k` to the section of degree `k` with the same underlying function. -/
theorem specReesSectionsEquiv_coe_reesGrading (k : ℕ) (b : ↥(reesGrading I k))
    (σ : (reesPiece (specIdealSheaf I) (k : ℤ)).val.obj (op (⊤ : (Spec (.of A)).Opens)))
    (hσ : reesPieceAmbient (specIdealSheaf I) (k : ℤ) ⊤ σ = specTopEquiv (reesElt I b)) :
    specReesSectionsEquiv I (b : ↥(reesAlgebra I)) =
      (reesGradedAlgebra (specIdealSheaf I)).ungradedIncl (k : ℤ) σ := by
  refine Eq.trans (show specReesSectionsEquiv I (b : ↥(reesAlgebra I)) =
    reesSectionsRingEquiv (specIdealSheaf I) ⟨⊤, isAffineOpen_top (Spec (.of A))⟩
      ((⟨reesAlgebraCongr (specTopEquiv (A := A)) (specIdealSheaf_ideal_top I)
            (b : ↥(reesAlgebra I)),
          reesAlgebraCongr_mem_reesGrading (specTopEquiv (A := A))
            (specIdealSheaf_ideal_top I) b⟩ :
        ↥(reesGrading ((specIdealSheaf I).ideal
          ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) k)) :
      ↥(reesAlgebra ((specIdealSheaf I).ideal
        ⟨⊤, isAffineOpen_top (Spec (.of A))⟩))) from rfl) ?_
  refine reesSectionsRingEquiv_coe_reesGrading (specIdealSheaf I)
    ⟨⊤, isAffineOpen_top (Spec (.of A))⟩ k _ σ (hσ.trans ?_)
  exact (coe_reesGradingEquivPow_symm_reesAlgebraCongr (specTopEquiv (A := A))
    (specIdealSheaf_ideal_top I) b).symm

/-- The same statement for the section given by the element. -/
theorem specReesSectionsEquiv_reesGrading (k : ℕ) (b : ↥(reesGrading I k)) :
    specReesSectionsEquiv I (b : ↥(reesAlgebra I)) =
      (reesGradedAlgebra (specIdealSheaf I)).ungradedIncl (k : ℤ) (specReesSection I k b) :=
  specReesSectionsEquiv_coe_reesGrading I k b _ (reesPieceAmbient_specReesSection I k b)

/-! ### The inverse image -/

/-- The inverse image of a homogeneous element of degree `k` of the Rees algebra is the inverse
image of its section, in degree `k`. -/
theorem reesComapSections_specReesSectionsEquiv {Z : Scheme.{u}} (g : Z ⟶ Spec (.of A)) (k : ℕ)
    (b : ↥(reesGrading I k)) :
    reesComapSections g (specIdealSheaf I) (specReesSectionsEquiv I (b : ↥(reesAlgebra I))) =
      (reesGradedAlgebra ((specIdealSheaf I).comap g)).ungradedIncl (k : ℤ)
        ((reesPieceComap g (specIdealSheaf I) (k : ℤ)).val.app (op ⊤) (specReesSection I k b)) :=
  (congrArg (fun z ↦ reesComapSections g (specIdealSheaf I) z)
      (specReesSectionsEquiv_reesGrading I k b)).trans
    (reesComapSections_ungradedIncl g (specIdealSheaf I) (k : ℤ) (specReesSection I k b))

end DCAG.Cohomology.FormalFunctions

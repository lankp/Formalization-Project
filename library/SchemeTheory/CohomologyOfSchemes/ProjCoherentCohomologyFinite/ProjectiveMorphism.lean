/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjCoherentCohomologyFinite/ProjectiveMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionRelativeLeray.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpectrum.NoetherianModelClauses
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjOfPolynomialOneVariable
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective

/-!
# Higher direct images along projective morphisms to an affine scheme

Let `R` be a ring.

## Main results

* `DCAG.ProjCoherentCohomologyFinite.projCompare_inv_comp_projToSpecCoeff`: the isomorphism of the
  two forms of `ℙⁿ_R` is over `Spec R`.
* `DCAG.ProjCoherentCohomologyFinite.isIso_projToSpecCoeff_zero`: the morphism `ℙ⁰_R ⟶ Spec R` is an
  isomorphism.
* `DCAG.ProjCoherentCohomologyFinite.isCoherent_rightDerived_of_isProjectiveMorphism`: the higher
  direct images of a coherent module along an H-projective morphism to a Noetherian affine scheme
  are coherent.

## References

* [Stacks Project, Tag 02O4](https://stacks.math.columbia.edu/tag/02O4)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjPolyChart DCAG.AlgebraicGeometry.ProjBaseChange
open DCAG.AlgebraicGeometry.ClosedImmersionRelativeLeray

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjCoherentCohomologyFinite

variable (R : Type u) [CommRing R]

/-! ### The two models, and the degenerate degree -/

/-- The isomorphism of `Proj R[T₀, …, Tₙ]` with `ℙⁿ_R` is over `Spec R`. -/
theorem projCompare_inv_comp_projToSpecCoeff (n : ℕ) :
    (asIso (projCompare R n)).inv ≫ projToSpecCoeff R n
      = projectiveSpaceOver n (Spec (CommRingCat.of R)) ↘ Spec (CommRingCat.of R) :=
  Eq.trans
    (congrArg (fun m => (asIso (projCompare R n)).inv ≫ m) (projCompare_fst R n).symm)
    ((asIso (projCompare R n)).inv_hom_id_assoc _)

/-- The morphism `ℙ⁰_R ⟶ Spec R` is an isomorphism. -/
theorem isIso_projToSpecCoeff_zero : IsIso (projToSpecCoeff R 0) := by
  have hhom : CommRingCat.ofHom ((GradedRing.projZeroRingHom'
        (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R)).comp
      (algebraMap R (MvPolynomial (Fin (0 + 1)) R)))
      = DCAG.ProjectiveCohomology.polyDegreeZeroHom R 0 := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    change ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R)
        (MvPolynomial.C r)) 0 : MvPolynomial (Fin (0 + 1)) R) = MvPolynomial.C r
    exact DirectSum.decompose_of_mem_same _
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))
  have h : projToSpecCoeff R 0 = Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R) ≫
      Spec.map (DCAG.ProjectiveCohomology.polyDegreeZeroHom R 0) :=
    congrArg (fun φ => Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) R) ≫ Spec.map φ) hhom
  rw [h]
  have := AlgebraicGeometry.ProjectiveSpace.isIso_toSpecZero_oneVariable R
  infer_instance

/-! ### The affine-base projective case of [Stacks, Tag 02O4] -/

/-- For Noetherian `R` and an H-projective morphism `g : Y ⟶ Spec R`, the higher direct images `R^q
g_* 𝒢` of a coherent module `𝒢` are coherent. -/
theorem isCoherent_rightDerived_of_isProjectiveMorphism [IsNoetherianRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of R)) (hg : IsProjectiveMorphism g)
    (G : Y.Modules) (hG : G.IsCoherent) (q : ℕ) :
    (((Scheme.Modules.pushforward g).rightDerived q).obj G).IsCoherent := by
  obtain ⟨n, i, hi, hcomp⟩ := hg
  have hj : (i ≫ (asIso (projCompare R n)).inv) ≫ projToSpecCoeff R n = g := by
    rw [Category.assoc, projCompare_inv_comp_projToSpecCoeff R n]
    exact hcomp
  rw [← hj]
  refine (isCoherent_rightDerived_pushforward_iff
    (i ≫ (asIso (projCompare R n)).inv) (projToSpecCoeff R n) G q).1 ?_
  have hLN : IsLocallyNoetherian (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :=
    DCAG.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  have hjG : ((Scheme.Modules.pushforward
      (i ≫ (asIso (projCompare R n)).inv)).obj G).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion _ G
  cases n with
  | succ m => exact forall_isCoherent_rightDerived_projectiveSpace R m _ hjG q
  | zero =>
    have := isIso_projToSpecCoeff_zero R
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hc : ((Scheme.Modules.pushforward (projToSpecCoeff R 0)).obj
          ((Scheme.Modules.pushforward (i ≫ (asIso (projCompare R 0)).inv)).obj G)).IsCoherent :=
        isCoherent_pushforward_of_isClosedImmersion _ _
      exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
        (DCAG.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroObjIso
          (projToSpecCoeff R 0) _)
    · have hqc : ((Scheme.Modules.pushforward
          (i ≫ (asIso (projCompare R 0)).inv)).obj G).IsQuasicoherent :=
        SheafOfModules.isQuasicoherent_of_isCoherent _
      exact DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero
        (DCAG.Cohomology.Affine.HigherDirectImage.isZero_rightDerivedNat_pushforward_of_isAffineHom
          (projToSpecCoeff R 0) _ q hq)

end DCAG.ProjCoherentCohomologyFinite

end

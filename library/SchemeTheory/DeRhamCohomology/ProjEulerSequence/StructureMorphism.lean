/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/StructureMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison

/-!
# Functions pulled back along the structure morphism of `Proj`

Let `𝒜` be a graded ring. A function `z ∈ 𝒜₀` on `Spec 𝒜₀` pulls back to the function `z / 1` on
`Proj 𝒜`. For `Proj R[T₀, …, Tₙ] ⟶ Spec R` the function `r ∈ R` pulls back to `r / 1`.

## Main results

* `DCAG.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val`: a degree-zero element `z` of `𝒜`
  pulls back to the global section of `𝒪_{Proj 𝒜}` whose value at every homogeneous prime is the
  fraction `z / 1`.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.projToSpecCoeff_appTop_val`: a coefficient `r : R` pulls
  back along `Proj R[T] ⟶ Spec R` to the global section of `𝒪_X` whose value at every point is the
  fraction `C r / 1`.

## References

* [Stacks Project, Tag 0FMH](https://stacks.math.columbia.edu/tag/0FMH)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

universe u

section GradedRing

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

attribute [local instance] ProjectiveSpectrum.isPrime

/-- The homogeneous ideal of a point of `Proj 𝒜` is a prime ideal. -/
instance isPrime_toIdeal_of_point (x : ProjectiveSpectrum.top 𝒜) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- That standard open is all of `Proj 𝒜`, and there the structure morphism `Proj 𝒜 ⟶ Spec 𝒜₀` is
`Spec` of the inclusion of the degree-zero part into the degree-zero localization at the powers of
`1`. -/
theorem ι_basicOpen_one_comp_toSpecZero :
    (Proj.basicOpen 𝒜 1).ι ≫ Proj.toSpecZero 𝒜 =
      Proj.basicOpenToSpec 𝒜 1 ≫
        Spec.map (CommRingCat.ofHom (fromZeroRingHom 𝒜 (Submonoid.powers (1 : A)))) := by
  have key : (Proj.basicOpen 𝒜 1).ι ≫
      (AlgebraicGeometry.Proj 𝒜).topIso.inv ≫
        ((AlgebraicGeometry.Proj 𝒜).isoOfEq (Proj.basicOpen_one 𝒜)).inv = 𝟙 _ := by
    rw [← Scheme.isoOfEq_hom_ι (AlgebraicGeometry.Proj 𝒜) (Proj.basicOpen_one 𝒜), Category.assoc,
      Scheme.ι_toIso_inv_assoc, Iso.hom_inv_id]
  have hsplit : (Proj.basicOpen 𝒜 1).ι ≫ Proj.toSpecZero 𝒜 =
      ((Proj.basicOpen 𝒜 1).ι ≫ (AlgebraicGeometry.Proj 𝒜).topIso.inv ≫
          ((AlgebraicGeometry.Proj 𝒜).isoOfEq (Proj.basicOpen_one 𝒜)).inv) ≫
        (Proj.basicOpenToSpec 𝒜 1 ≫
          Spec.map (CommRingCat.ofHom (fromZeroRingHom 𝒜 (Submonoid.powers (1 : A))))) := by
    rw [Proj.toSpecZero]
    simp only [Category.assoc]
  rw [hsplit, key, Category.id_comp]

/-- A degree-zero element `z` of `𝒜` pulls back to the global section of `𝒪_{Proj 𝒜}` whose value at
every homogeneous prime is the fraction `z / 1`. -/
theorem toSpecZero_appTop_val (z : 𝒜 0) (x : ProjectiveSpectrum.top 𝒜) :
    HomogeneousLocalization.val
        (((Proj.toSpecZero 𝒜).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv z)).1 ⟨x, trivial⟩) =
      algebraMap A (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) (z : A) := by
  have h := Scheme.Hom.congr_app (ι_basicOpen_one_comp_toSpecZero 𝒜) ⊤
  simp only [Scheme.Hom.comp_app, Scheme.Hom.preimage_top, Proj.basicOpenToSpec_app_top,
    Scheme.Opens.ι_appTop] at h
  have h' := congrArg (fun φ ↦ (Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫ φ) h
  simp only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc] at h'
  have h2 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h') z
  have hx : x ∈ (Proj.basicOpen 𝒜 1).ι ''ᵁ ⊤ := by
    rw [Scheme.Opens.ι_image_top, Proj.basicOpen_one]; trivial
  refine (congrArg HomogeneousLocalization.val
    (congrFun (congrArg Subtype.val h2) ⟨x, hx⟩)).trans ?_
  have hx' : x ∈ ProjectiveSpectrum.basicOpen 𝒜 (1 : A) := by
    rw [ProjectiveSpectrum.basicOpen_one]; trivial
  refine Eq.trans (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 1
      (fromZeroRingHom 𝒜 (Submonoid.powers (1 : A)) z) ⟨x, hx'⟩) ?_
  rw [show ((fromZeroRingHom 𝒜 (Submonoid.powers (1 : A))) z).val =
      algebraMap A (Localization (Submonoid.powers (1 : A))) (z : A) from by
    rw [← Localization.mk_one_eq_algebraMap]; rfl]
  exact IsLocalization.map_eq _ _

end GradedRing

section Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The homogeneous ideal of a point of `Proj R[T]`, viewed as an ideal, is prime. -/
local instance (x : ProjectiveSpectrum.top (ProjPolyChart.polyGrading R n)) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- The identification of `R` with the degree-zero part of the total-degree grading, as it is
spelled in the structure morphism of projective space, sends `r` to the constant `C r`. -/
theorem coe_projZeroRingHom'_algebraMap (r : R) :
    (((GradedRing.projZeroRingHom' (ProjPolyChart.polyGrading R n)).comp
          (algebraMap R (MvPolynomial (Fin (n + 1)) R)) r :
        ProjPolyChart.polyGrading R n 0) : MvPolynomial (Fin (n + 1)) R) =
      MvPolynomial.C r := by
  rw [RingHom.comp_apply,
    show (algebraMap R (MvPolynomial (Fin (n + 1)) R)) r =
      ((algebraMap R (ProjPolyChart.polyGrading R n 0) r :
        ProjPolyChart.polyGrading R n 0) : MvPolynomial (Fin (n + 1)) R) from by
      rw [SetLike.GradeZero.coe_algebraMap],
    GradedRing.projZeroRingHom'_apply_coe, SetLike.GradeZero.coe_algebraMap]
  simp [MvPolynomial.algebraMap_eq]

/-- Composed with the identification of `R` with the global sections of `Spec R`, it is the
identification of `R` with the degree-zero part of the grading followed by the structure morphism of
`Proj`. -/
theorem ΓSpecIso_inv_comp_projToSpecCoeff_appTop :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (ProjPolyChart.projToSpecCoeff R n).appTop =
      CommRingCat.ofHom ((GradedRing.projZeroRingHom' (ProjPolyChart.polyGrading R n)).comp
          (algebraMap R (MvPolynomial (Fin (n + 1)) R))) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (ProjPolyChart.polyGrading R n 0))).inv ≫
          (Proj.toSpecZero (ProjPolyChart.polyGrading R n)).appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ProjPolyChart.projToSpecCoeff]
  simp only [Scheme.Hom.appTop, Scheme.Hom.comp_app, Scheme.Hom.preimage_top]

/-- A coefficient `r : R` pulls back along `Proj R[T] ⟶ Spec R` to the global section of `𝒪_X` whose
value at every point is the fraction `C r / 1`. -/
theorem projToSpecCoeff_appTop_val (r : R)
    (x : ProjectiveSpectrum.top (ProjPolyChart.polyGrading R n)) :
    HomogeneousLocalization.val
        (((ProjPolyChart.projToSpecCoeff R n).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)).1 ⟨x, trivial⟩) =
      algebraMap (MvPolynomial (Fin (n + 1)) R)
        (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) (MvPolynomial.C r) := by
  have h := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (ΓSpecIso_inv_comp_projToSpecCoeff_appTop R n)) r
  rw [← coe_projZeroRingHom'_algebraMap R n r]
  refine Eq.trans (congrArg
    (fun s : Γ(AlgebraicGeometry.Proj (ProjPolyChart.polyGrading R n), ⊤) ↦
      HomogeneousLocalization.val (s.1 ⟨x, trivial⟩)) h) ?_
  exact toSpecZero_appTop_val (ProjPolyChart.polyGrading R n) _ x

end Polynomial

end DCAG.AlgebraicGeometry.ProjEulerSequence

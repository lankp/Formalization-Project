/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreProdIso/ChartPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.ConstructionsOfSchemes.SegreGlue.Glue
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.AwayGeom

/-!
# The standard chart of the Segre product is the product of the two standard charts

The two Segre projections exhibit the standard chart `D₊(x_i y_j)` as the product of `D₊(x_i)` and
`D₊(y_j)` over the terminal scheme.

## Main definitions

* `DCAG.AlgebraicGeometry.SegreProdIso.chartProjLeft` and
  `DCAG.AlgebraicGeometry.SegreProdIso.chartProjRight`: the Segre projections `D₊(x_i y_j) ⟶
  D₊(x_i)` and `D₊(x_i y_j) ⟶ D₊(y_j)`.

## Main results

* `DCAG.AlgebraicGeometry.SegreProdIso.chartProjLeft_ι` and
  `DCAG.AlgebraicGeometry.SegreProdIso.chartProjRight_ι`: these are the restrictions of the Segre
  projections.
* `DCAG.AlgebraicGeometry.SegreProdIso.isPullback_SpecMap_includeRingHom`: The spectrum of the
  tensor product of the two chart rings is the fibre product of their spectra over `Spec (ULift ℤ)`.
* `DCAG.AlgebraicGeometry.SegreProdIso.isPullback_chartProj`: The projections exhibit `D₊(x_i y_j)`
  as the fibre product of `D₊(x_i)` and `D₊(y_j)` over the terminal scheme.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open HomogeneousLocalization
open DCAG.RingTheory.SegreProduct DCAG.RingTheory.SegreProjection
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.SegreCharts DCAG.AlgebraicGeometry.SegreChartRing
open DCAG.AlgebraicGeometry.PolyChart DCAG.AlgebraicGeometry.SegreProjection
open DCAG.AlgebraicGeometry.SegreChartProduct DCAG.AlgebraicGeometry.SegreGlue

namespace DCAG.AlgebraicGeometry.SegreProdIso

universe u

section Chart

attribute [local instance] MvPolynomial.gradedAlgebra
  DCAG.RingTheory.SegreProduct.gradingGradedAlgebra

variable (n m : ℕ) (p : Fin (n + 1) × Fin (m + 1))

/-- The projection `D₊(x_i y_j) ⟶ D₊(x_i)` to the first factor on a standard chart, given by
`DCAG.AlgebraicGeometry.SegreChartProduct.chartMapLeft`. -/
def chartProjLeft :
    (AlgebraicGeometry.Proj.basicOpen (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
        (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)).toScheme ⟶
      (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.1)).toScheme :=
  (AlgebraicGeometry.Proj.basicOpenIsoSpec
      (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
      (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)
      (genSub_mem_grading_one (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p) one_pos).hom ≫
    Spec.map (CommRingCat.ofHom
      (chartMapLeft (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2)) ≫
    (AlgebraicGeometry.Proj.basicOpenIsoSpec
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.1)
      (X_mem (ULift.{u} ℤ) (Fin (n + 1)) p.1) one_pos).inv

/-- The projection to the second factor on a standard chart. -/
def chartProjRight :
    (AlgebraicGeometry.Proj.basicOpen (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
        (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)).toScheme ⟶
      (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.2)).toScheme :=
  (AlgebraicGeometry.Proj.basicOpenIsoSpec
      (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
      (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)
      (genSub_mem_grading_one (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p) one_pos).hom ≫
    Spec.map (CommRingCat.ofHom
      (chartMapRight (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2)) ≫
    (AlgebraicGeometry.Proj.basicOpenIsoSpec
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.2)
      (X_mem (ULift.{u} ℤ) (Fin (m + 1)) p.2) one_pos).inv

/-- The chart morphism `D₊(g) → Spec B_{(g)} → Spec A_{(f)} → D₊(f)` built from a graded ring
homomorphism `ψ` with `ψ f = g` is the glued morphism `G`, once `G` restricts to `mapAwayHom ψ`. -/
private theorem basicOpenIsoSpec_awayCongr_map_ι {A B : Type u} {σ τ : Type*}
    [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B]
    [AddSubgroupClass τ B] (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    (ψ : 𝒜 →+*ᵍ ℬ) {f : A} {g : B} (hf : f ∈ 𝒜 1) (hg : g ∈ ℬ 1) (hsub : ψ f = g)
    (G : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜)
    (hG : (AlgebraicGeometry.Proj.basicOpen ℬ (ψ f)).ι ≫ G = mapAwayHom 𝒜 ℬ ψ one_pos hf) :
    (AlgebraicGeometry.Proj.basicOpenIsoSpec ℬ g hg one_pos).hom ≫
        Spec.map (CommRingCat.ofHom
          ((awayCongr ℬ hsub).toRingHom.comp (HomogeneousLocalization.Away.map ψ f))) ≫
        (AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 f hf one_pos).inv ≫
          (AlgebraicGeometry.Proj.basicOpen 𝒜 f).ι =
      (AlgebraicGeometry.Proj.basicOpen ℬ g).ι ≫ G := by
  have hR : (AlgebraicGeometry.Proj.basicOpen ℬ g).ι ≫ G =
      ((AlgebraicGeometry.Proj ℬ).isoOfEq
          (congrArg (AlgebraicGeometry.Proj.basicOpen ℬ) hsub.symm)).hom ≫
        mapAwayHom 𝒜 ℬ ψ one_pos hf := by
    rw [← hG, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, AlgebraicGeometry.Proj.basicOpenIsoSpec_hom]
  simp only [Category.assoc]
  rw [AlgebraicGeometry.Proj.basicOpenIsoSpec_inv_ι, basicOpenToSpec_awayCongr_assoc ℬ hsub, hR,
    mapAwayHom]

/-- `chartProjLeft` is the glued projection on the chart. -/
theorem chartProjLeft_ι :
    chartProjLeft.{u} n m p ≫
        (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.1)).ι =
      (AlgebraicGeometry.Proj.basicOpen (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
          (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)).ι ≫
        projLeftGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) :=
  basicOpenIsoSpec_awayCongr_map_ι _ _ _ _ _
    (substLeftGraded_X (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.2 p.1) _
    (ι_projLeftGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)

/-- `chartProjRight` is the glued projection on the chart. -/
theorem chartProjRight_ι :
    chartProjRight.{u} n m p ≫
        (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
          (MvPolynomial.X p.2)).ι =
      (AlgebraicGeometry.Proj.basicOpen (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
          (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)).ι ≫
        projRightGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) :=
  basicOpenIsoSpec_awayCongr_map_ι _ _ _ _ _
    (substRightGraded_X (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2) _
    (ι_projRightGlued (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)

/-! ### The chart is the product of the two standard opens -/

/-- The spectrum of the tensor product of the two chart rings is the fibre product of their spectra
over `Spec (ULift ℤ)`. -/
theorem isPullback_SpecMap_includeRingHom :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := ULift.{u} ℤ)
        (A := MvPolynomial {k : Fin (n + 1) // k ≠ p.1} (ULift.{u} ℤ))
        (B := MvPolynomial {l : Fin (m + 1) // l ≠ p.2} (ULift.{u} ℤ)))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := ULift.{u} ℤ)
        (A := MvPolynomial {k : Fin (n + 1) // k ≠ p.1} (ULift.{u} ℤ))
        (B := MvPolynomial {l : Fin (m + 1) // l ≠ p.2} (ULift.{u} ℤ))).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
        (MvPolynomial {k : Fin (n + 1) // k ≠ p.1} (ULift.{u} ℤ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
        (MvPolynomial {l : Fin (m + 1) // l ≠ p.2} (ULift.{u} ℤ))))) :=
  IsPullback.of_iso_pullback ⟨specULiftZIsTerminal.hom_ext _ _⟩
    (AlgebraicGeometry.pullbackSpecIso (ULift.{u} ℤ)
      (MvPolynomial {k : Fin (n + 1) // k ≠ p.1} (ULift.{u} ℤ))
      (MvPolynomial {l : Fin (m + 1) // l ≠ p.2} (ULift.{u} ℤ))).symm
    (AlgebraicGeometry.pullbackSpecIso_inv_fst _ _ _)
    (AlgebraicGeometry.pullbackSpecIso_inv_snd _ _ _)

/-- In the chart coordinates the left chart map is the inclusion of the left tensor factor. -/
private theorem includeLeftRingHom_comp_chartIso :
    (Algebra.TensorProduct.includeLeftRingHom (R := ULift.{u} ℤ)
        (A := MvPolynomial {k : Fin (n + 1) // k ≠ p.1} (ULift.{u} ℤ))
        (B := MvPolynomial {l : Fin (m + 1) // l ≠ p.2} (ULift.{u} ℤ))).comp
        (chartIso (ULift.{u} ℤ) p.1).toRingHom =
      (segreChartTensorIso (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2).toRingHom.comp
        (chartMapLeft (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2) :=
  RingHom.ext fun z ↦ by
    simpa using
      (segreChartTensorIso_chartMapLeft (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2 z).symm

/-- In the chart coordinates the right chart map is the inclusion of the right tensor factor. -/
private theorem includeRight_comp_chartIso :
    (Algebra.TensorProduct.includeRight (R := ULift.{u} ℤ)
        (A := MvPolynomial {k : Fin (n + 1) // k ≠ p.1} (ULift.{u} ℤ))
        (B := MvPolynomial {l : Fin (m + 1) // l ≠ p.2} (ULift.{u} ℤ))).toRingHom.comp
        (chartIso (ULift.{u} ℤ) p.2).toRingHom =
      (segreChartTensorIso (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2).toRingHom.comp
        (chartMapRight (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2) :=
  RingHom.ext fun z ↦ by
    simpa using
      (segreChartTensorIso_chartMapRight (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2 z).symm

/-- The projections exhibit `D₊(x_i y_j)` as the fibre product of `D₊(x_i)` and `D₊(y_j)` over the
terminal scheme. -/
theorem isPullback_chartProj :
    IsPullback (chartProjLeft.{u} n m p) (chartProjRight.{u} n m p)
      (terminal.from (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.1)).toScheme)
      (terminal.from (AlgebraicGeometry.Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ))
        (MvPolynomial.X p.2)).toScheme) := by
  have hterm : IsIso (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  refine (isPullback_SpecMap_includeRingHom.{u} n m p).of_iso
    (specIsoOfRingEquiv (segreChartTensorIso (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p.1 p.2) ≪≫
      (AlgebraicGeometry.Proj.basicOpenIsoSpec
        (grading (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)))
        (genSub (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p)
        (genSub_mem_grading_one (ULift.{u} ℤ) (Fin (n + 1)) (Fin (m + 1)) p) one_pos).symm)
    (specIsoOfRingEquiv (chartIso (ULift.{u} ℤ) p.1) ≪≫
      (AlgebraicGeometry.Proj.basicOpenIsoSpec
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.1)
        (X_mem (ULift.{u} ℤ) (Fin (n + 1)) p.1) one_pos).symm)
    (specIsoOfRingEquiv (chartIso (ULift.{u} ℤ) p.2) ≪≫
      (AlgebraicGeometry.Proj.basicOpenIsoSpec
        (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{u} ℤ)) (MvPolynomial.X p.2)
        (X_mem (ULift.{u} ℤ) (Fin (m + 1)) p.2) one_pos).symm)
    (asIso (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ))))) ?_ ?_
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  · simp only [Iso.trans_hom, Iso.symm_hom, specIsoOfRingEquiv_hom, chartProjLeft,
      Category.assoc, Iso.inv_hom_id_assoc]
    simp only [← Category.assoc]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      includeLeftRingHom_comp_chartIso]
  · simp only [Iso.trans_hom, Iso.symm_hom, specIsoOfRingEquiv_hom, chartProjRight,
      Category.assoc, Iso.inv_hom_id_assoc]
    simp only [← Category.assoc]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      includeRight_comp_chartIso]

end Chart

end DCAG.AlgebraicGeometry.SegreProdIso

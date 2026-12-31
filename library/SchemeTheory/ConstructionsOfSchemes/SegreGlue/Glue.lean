/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreGlue/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreGlue.Minor

/-!
# The two Segre projections, glued

The two projections of `Proj` of the Segre product to the projective spaces of the factors, glued
over the standard charts `D₊(x_i y_j)`.

## Main definitions

* `DCAG.AlgebraicGeometry.SegreGlue.projLeftGlued`: The Segre projection to the first factor, glued
  from the morphisms of the substitutions over the standard charts.
* `DCAG.AlgebraicGeometry.SegreGlue.projRightGlued`: The Segre projection to the second factor.

## Main results

* `DCAG.AlgebraicGeometry.SegreGlue.mapAwayHom_substLeft_compat`: The local projections to the first
  factor agree on overlaps.
* `DCAG.AlgebraicGeometry.SegreGlue.ι_projLeftGlued` and
  `DCAG.AlgebraicGeometry.SegreGlue.ι_projRightGlued`: on the chart at `(i, j)` the glued morphism
  is the morphism of affine schemes attached to the map `R[x]_{(x_i)} → S_{(x_i y_j)}` of
  degree-zero homogeneous localisations.
* `DCAG.AlgebraicGeometry.SegreGlue.iSup_basicOpen_substLeftGraded_X_eq_top`: The loci where the
  image of `x_i` under the substitution at `y_j` is invertible cover `Proj` of the Segre product.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.RingTheory.SegreProduct DCAG.RingTheory.SegreProjection
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.SegreProjection

namespace DCAG.AlgebraicGeometry.SegreGlue

universe u v

variable (R : Type u) [CommRing R] (X Y : Type v) [GradedAlgebra (grading R X Y)]

/-! ### The standard charts, written through the substitutions -/

/-- The loci where the image of `x_i` under the substitution at `y_j` is invertible cover `Proj` of
the Segre product. -/
theorem iSup_basicOpen_substLeftGraded_X_eq_top :
    (⨆ p : X × Y, AlgebraicGeometry.Proj.basicOpen (grading R X Y)
      (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))) = ⊤ := by
  rw [← SegreCharts.iSup_basicOpen_genSub_eq_top R X Y]
  exact iSup_congr fun p ↦ by rw [substLeftGraded_X]

/-- The analogue of `DCAG.AlgebraicGeometry.SegreGlue.iSup_basicOpen_substLeftGraded_X_eq_top` for
the other factor. -/
theorem iSup_basicOpen_substRightGraded_X_eq_top :
    (⨆ p : X × Y, AlgebraicGeometry.Proj.basicOpen (grading R X Y)
      (substRightGraded R X Y p.1 (MvPolynomial.X p.2))) = ⊤ := by
  rw [← SegreCharts.iSup_basicOpen_genSub_eq_top R X Y]
  exact iSup_congr fun p ↦ by rw [substRightGraded_X]

/-! ### The overlap step -/

/-- On an open in `D₊(ψ f)`, `D₊(ψ' g)`, `D₊(ψ (f g))` and `D₊(ψ' (f g))`, the local morphisms to
`Proj 𝒜` given by `ψ` and `f` and by `ψ'` and `g` are equal. -/
private theorem homOfLE_mapAwayHom_eq_of_crossComm {A B : Type u} {σ τ : Type*} [CommRing A]
    [CommRing B] [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ] {ψ ψ' : 𝒜 →+*ᵍ ℬ}
    (H : CrossComm 𝒜 ℬ ψ ψ') {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hfg : f * g ∈ 𝒜 2)
    {W : (AlgebraicGeometry.Proj ℬ).Opens} (hWf : W ≤ Proj.basicOpen ℬ (ψ f))
    (hWg : W ≤ Proj.basicOpen ℬ (ψ' g)) (hW : W ≤ Proj.basicOpen ℬ (ψ (f * g)))
    (hW' : W ≤ Proj.basicOpen ℬ (ψ' (f * g))) :
    (AlgebraicGeometry.Proj ℬ).homOfLE hWf ≫ mapAwayHom 𝒜 ℬ ψ one_pos hf =
      (AlgebraicGeometry.Proj ℬ).homOfLE hWg ≫ mapAwayHom 𝒜 ℬ ψ' one_pos hg := by
  rw [homOfLE_mapAwayHom 𝒜 ℬ ψ one_pos two_pos hf hg hfg rfl hW hWf,
    homOfLE_mapAwayHom 𝒜 ℬ ψ' one_pos two_pos hg hf hfg (mul_comm _ _) hW' hWg]
  exact homOfLE_mapAwayHom_comm 𝒜 ℬ ψ ψ' H two_pos hfg rfl
    ((le_inf hW hW').trans (Proj.basicOpen_mul ..).ge) hW hW'

variable [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)]

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)] in
/-- The local projections to the first factor agree on overlaps. -/
theorem mapAwayHom_substLeft_compat (p q : X × Y) :
    (AlgebraicGeometry.Proj (grading R X Y)).homOfLE
        (inf_le_left : AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substLeftGraded R X Y p.2 (MvPolynomial.X p.1)) ⊓
            AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substLeftGraded R X Y q.2 (MvPolynomial.X q.1)) ≤ _) ≫
        mapAwayHom (MvPolynomial.homogeneousSubmodule X R) (grading R X Y)
          (substLeftGraded R X Y p.2) one_pos (X_mem R X p.1) =
      (AlgebraicGeometry.Proj (grading R X Y)).homOfLE
        (inf_le_right : AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substLeftGraded R X Y p.2 (MvPolynomial.X p.1)) ⊓
            AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substLeftGraded R X Y q.2 (MvPolynomial.X q.1)) ≤ _) ≫
        mapAwayHom (MvPolynomial.homogeneousSubmodule X R) (grading R X Y)
          (substLeftGraded R X Y q.2) one_pos (X_mem R X q.1) :=
  homOfLE_mapAwayHom_eq_of_crossComm _ _ (crossComm_substLeftGraded R X Y _ _) _ _
    (X_mul_X_mem R X _ _) _ _
    (by simpa only [substLeftGraded_X] using
      inf_basicOpen_genSub_le_substLeft R X Y p.1 q.1 p.2 q.2)
    (by simpa only [substLeftGraded_X] using
      inf_basicOpen_genSub_le_substLeft' R X Y p.1 q.1 p.2 q.2)

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)] in
/-- The local projections to the second factor agree on overlaps. -/
theorem mapAwayHom_substRight_compat (p q : X × Y) :
    (AlgebraicGeometry.Proj (grading R X Y)).homOfLE
        (inf_le_left : AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substRightGraded R X Y p.1 (MvPolynomial.X p.2)) ⊓
            AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substRightGraded R X Y q.1 (MvPolynomial.X q.2)) ≤ _) ≫
        mapAwayHom (MvPolynomial.homogeneousSubmodule Y R) (grading R X Y)
          (substRightGraded R X Y p.1) one_pos (X_mem R Y p.2) =
      (AlgebraicGeometry.Proj (grading R X Y)).homOfLE
        (inf_le_right : AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substRightGraded R X Y p.1 (MvPolynomial.X p.2)) ⊓
            AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substRightGraded R X Y q.1 (MvPolynomial.X q.2)) ≤ _) ≫
        mapAwayHom (MvPolynomial.homogeneousSubmodule Y R) (grading R X Y)
          (substRightGraded R X Y q.1) one_pos (X_mem R Y q.2) :=
  homOfLE_mapAwayHom_eq_of_crossComm _ _ (crossComm_substRightGraded R X Y _ _) _ _
    (X_mul_X_mem R Y _ _) _ _
    (by simpa only [substRightGraded_X] using
      inf_basicOpen_genSub_le_substRight R X Y p.1 q.1 p.2 q.2)
    (by simpa only [substRightGraded_X] using
      inf_basicOpen_genSub_le_substRight' R X Y p.1 q.1 p.2 q.2)

/-! ### The glued projections -/

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)] in
/-- The Segre projection to the first factor, glued from the morphisms of the substitutions over the
standard charts. -/
def projLeftGlued :
    AlgebraicGeometry.Proj (grading R X Y) ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule X R) :=
  (Scheme.topIso _).inv ≫
    ((AlgebraicGeometry.Proj (grading R X Y)).isoOfEq
      (iSup_basicOpen_substLeftGraded_X_eq_top R X Y).symm).hom ≫
    (Scheme.Opens.iSupOpenCover (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen
        (grading R X Y) (substLeftGraded R X Y p.2 (MvPolynomial.X p.1)))).glueMorphisms
      (fun p ↦ mapAwayHom (MvPolynomial.homogeneousSubmodule X R) (grading R X Y)
        (substLeftGraded R X Y p.2) one_pos (X_mem R X p.1))
      (fun p q ↦ by
        dsimp only [Scheme.Opens.iSupOpenCover]
        rw [← cancel_epi (AlgebraicGeometry.isPullback_opens_inf_le
            (le_iSup (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))) p)
            (le_iSup (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))) q)).isoPullback.hom,
          ← Category.assoc, CategoryTheory.IsPullback.isoPullback_hom_fst,
          ← Category.assoc, CategoryTheory.IsPullback.isoPullback_hom_snd]
        exact mapAwayHom_substLeft_compat R X Y p q)

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)] in
/-- The Segre projection to the second factor. -/
def projRightGlued :
    AlgebraicGeometry.Proj (grading R X Y) ⟶
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule Y R) :=
  (Scheme.topIso _).inv ≫
    ((AlgebraicGeometry.Proj (grading R X Y)).isoOfEq
      (iSup_basicOpen_substRightGraded_X_eq_top R X Y).symm).hom ≫
    (Scheme.Opens.iSupOpenCover (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen
        (grading R X Y) (substRightGraded R X Y p.1 (MvPolynomial.X p.2)))).glueMorphisms
      (fun p ↦ mapAwayHom (MvPolynomial.homogeneousSubmodule Y R) (grading R X Y)
        (substRightGraded R X Y p.1) one_pos (X_mem R Y p.2))
      (fun p q ↦ by
        dsimp only [Scheme.Opens.iSupOpenCover]
        rw [← cancel_epi (AlgebraicGeometry.isPullback_opens_inf_le
            (le_iSup (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substRightGraded R X Y p.1 (MvPolynomial.X p.2))) p)
            (le_iSup (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen (grading R X Y)
              (substRightGraded R X Y p.1 (MvPolynomial.X p.2))) q)).isoPullback.hom,
          ← Category.assoc, CategoryTheory.IsPullback.isoPullback_hom_fst,
          ← Category.assoc, CategoryTheory.IsPullback.isoPullback_hom_snd]
        exact mapAwayHom_substRight_compat R X Y p q)

/-! ### The glued projections on a standard chart -/

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)] in
/-- On `D₊(x_i y_j)` the projection to the first factor is the morphism of affine schemes given by
`R[x]_{(x_i)} → S_{(x_i y_j)}`. -/
@[reassoc]
theorem ι_projLeftGlued (p : X × Y) :
    (AlgebraicGeometry.Proj.basicOpen (grading R X Y)
        (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))).ι ≫ projLeftGlued R X Y =
      mapAwayHom (MvPolynomial.homogeneousSubmodule X R) (grading R X Y)
        (substLeftGraded R X Y p.2) one_pos (X_mem R X p.1) := by
  have h0 : (Scheme.topIso (AlgebraicGeometry.Proj (grading R X Y))).inv ≫
      ((AlgebraicGeometry.Proj (grading R X Y)).isoOfEq
        (iSup_basicOpen_substLeftGraded_X_eq_top R X Y).symm).hom ≫
        (⨆ p : X × Y, AlgebraicGeometry.Proj.basicOpen (grading R X Y)
          (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))).ι =
      𝟙 (AlgebraicGeometry.Proj (grading R X Y)) := by
    rw [Scheme.isoOfEq_hom_ι]
    simp
  have h1 : (AlgebraicGeometry.Proj.basicOpen (grading R X Y)
        (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))).ι ≫
      (Scheme.topIso (AlgebraicGeometry.Proj (grading R X Y))).inv ≫
      ((AlgebraicGeometry.Proj (grading R X Y)).isoOfEq
        (iSup_basicOpen_substLeftGraded_X_eq_top R X Y).symm).hom =
      (AlgebraicGeometry.Proj (grading R X Y)).homOfLE
        (le_iSup (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen (grading R X Y)
          (substLeftGraded R X Y p.2 (MvPolynomial.X p.1))) p) := by
    rw [← cancel_mono (Scheme.Opens.ι _), Scheme.homOfLE_ι, Category.assoc, Category.assoc, h0,
      Category.comp_id]
  rw [projLeftGlued, reassoc_of% h1]
  exact (Scheme.Opens.iSupOpenCover (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen
    (grading R X Y) (substLeftGraded R X Y p.2 (MvPolynomial.X p.1)))).ι_glueMorphisms _ _ p

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)] in
/-- The analogue of `DCAG.AlgebraicGeometry.SegreGlue.ι_projLeftGlued` for the other factor. -/
@[reassoc]
theorem ι_projRightGlued (p : X × Y) :
    (AlgebraicGeometry.Proj.basicOpen (grading R X Y)
        (substRightGraded R X Y p.1 (MvPolynomial.X p.2))).ι ≫ projRightGlued R X Y =
      mapAwayHom (MvPolynomial.homogeneousSubmodule Y R) (grading R X Y)
        (substRightGraded R X Y p.1) one_pos (X_mem R Y p.2) := by
  have h0 : (Scheme.topIso (AlgebraicGeometry.Proj (grading R X Y))).inv ≫
      ((AlgebraicGeometry.Proj (grading R X Y)).isoOfEq
        (iSup_basicOpen_substRightGraded_X_eq_top R X Y).symm).hom ≫
        (⨆ p : X × Y, AlgebraicGeometry.Proj.basicOpen (grading R X Y)
          (substRightGraded R X Y p.1 (MvPolynomial.X p.2))).ι =
      𝟙 (AlgebraicGeometry.Proj (grading R X Y)) := by
    rw [Scheme.isoOfEq_hom_ι]
    simp
  have h1 : (AlgebraicGeometry.Proj.basicOpen (grading R X Y)
        (substRightGraded R X Y p.1 (MvPolynomial.X p.2))).ι ≫
      (Scheme.topIso (AlgebraicGeometry.Proj (grading R X Y))).inv ≫
      ((AlgebraicGeometry.Proj (grading R X Y)).isoOfEq
        (iSup_basicOpen_substRightGraded_X_eq_top R X Y).symm).hom =
      (AlgebraicGeometry.Proj (grading R X Y)).homOfLE
        (le_iSup (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen (grading R X Y)
          (substRightGraded R X Y p.1 (MvPolynomial.X p.2))) p) := by
    rw [← cancel_mono (Scheme.Opens.ι _), Scheme.homOfLE_ι, Category.assoc, Category.assoc, h0,
      Category.comp_id]
  rw [projRightGlued, reassoc_of% h1]
  exact (Scheme.Opens.iSupOpenCover (fun p : X × Y ↦ AlgebraicGeometry.Proj.basicOpen
    (grading R X Y) (substRightGraded R X Y p.1 (MvPolynomial.X p.2)))).ι_glueMorphisms _ _ p

end DCAG.AlgebraicGeometry.SegreGlue

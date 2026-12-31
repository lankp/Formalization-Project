/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/VanishingPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.Divisors.ClosedPushforward.ChartUnit
public import SchemeTheory.Divisors.ProjQuotientChartIdeal.Graded
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedIdealMultiple
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedSubscheme

/-!
# A closed subscheme of a relative `Proj` as the relative `Proj` of a quotient

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S` with quasi-compact relative `Proj`, and
let `Z` be a closed subscheme of `Proj_S(𝒜)`. Then `Z` is `Proj_S(𝒜/ℐ)` for the graded ideal `ℐ` of
the homogeneous local sections that vanish on `Z` ([Stacks, Tag 0801]).

## Main definitions

* `…RelativeProjTwists.gradedQuotientPresentationOfTwistData`: the presentation of a closed
  subscheme `Z` of `Proj_S(𝒜)` by the quotient of `𝒜` by the vanishing ideal of `Z`, for given data
  of twists
* `…RelativeProjTwists.vanishingIdealPresentationOfTwistData`: the vanishing-ideal presentation of a
  closed subscheme of a quasi-compact relative `Proj`, for given data of twists
* `…RelativeProjTwists.vanishingIdealPresentation`: the vanishing-ideal presentation of a closed
  subscheme of a quasi-compact relative `Proj`

## Main results

* `…RelativeProjTwists.pullbackGlobalSections_degreeSection_eq_zero_iff`

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

namespace DCAG.AlgebraicGeometry.RelativeProjTwists

universe u

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-! ### Transport along an equality of opens -/

/-- Vanishing of a local section under a morphism of modules is unaffected by a transport along
an equality of opens: both sides say that the same element dies. -/
theorem app_eq_zero_iff_of_opens_eq {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {W W' : X.Opens} (h : W = W') (s : Γ(M, W')) (u : Γ(M, W)) (hu : u = h.symm ▸ s) :
    φ.app W u = 0 ↔ φ.app W' s = 0 := by
  subst h
  subst hu
  exact Iff.rfl

/-! ### The homomorphism to the twists on sections -/

variable (D : TwistData A) {Z : Scheme.{u}} (i : Z ⟶ (relativeProj A).scheme)
  [IsClosedImmersion i] [QuasiCompact (relativeProj A).toBase]

/-- The value of `𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))` on a homogeneous local section is the image of its
twisted section in the quotient of the twists by `ℐ_Z · 𝒪(n)`. -/
theorem psiClosedHom_app_app (U : S.Opens) (n : ℕ) (a : Γ(A.piece (n : ℤ), U)) :
    ((psiClosedHom D (closedIdealDegreeZero D i)
            (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)).app
          (n : ℤ)).app U a =
      ((restrictionHom D (closedIdealDegreeZero D i)
            (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)).app
          (n : ℤ)).app ((relativeProj A).toBase ⁻¹ᵁ U) ((D.ψ n).app U a) :=
  rfl

/-- The homomorphism `𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))` kills a homogeneous local section exactly when
its twisted section restricts to zero on the closed subscheme. -/
theorem psiClosedHom_app_eq_zero_iff (U : S.Opens) (n : ℕ) (a : Γ(A.piece (n : ℤ), U)) :
    ((psiClosedHom D (closedIdealDegreeZero D i)
            (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)).app
          (n : ℤ)).app U a = 0 ↔
      (restrictionToClosed i ((twistSheafGradedAlgebra D).piece (n : ℤ))).app
        ((relativeProj A).toBase ⁻¹ᵁ U) ((D.ψ n).app U a) = 0 := by
  rw [psiClosedHom_app_app]
  exact restrictionHom_app_eq_zero_iff_restrictionToClosed D i (n : ℤ) _ _

/-! ### The chart comparison -/

/-- The twisted section which a homogeneous local section over an affine open determines on the
chart restricts to zero on the closed subscheme exactly when `𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))` kills
it. -/
theorem restrictionToClosed_chartIso_eq_zero_iff (U : S.Opens) (hU : IsAffineOpen U) (n : ℕ)
    (a : Γ(A.piece (n : ℤ), U)) :
    letI := D.chartData.chart_isOpenImmersion U hU
    (restrictionToClosed i (D.algebra.piece (n : ℤ))).app
        ((relativeProj A).chart U hU ''ᵁ ⊤)
        ((D.chartData.chartIso U hU (n : ℤ)).inv.app ⊤
          (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection (A.grading U) n
            ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩)) = 0 ↔
      ((psiClosedHom D (closedIdealDegreeZero D i)
            (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)).app
          (n : ℤ)).app U a = 0 := by
  let := D.chartData.chart_isOpenImmersion U hU
  refine Iff.trans ?_ (psiClosedHom_app_eq_zero_iff D i U n a).symm
  exact app_eq_zero_iff_of_opens_eq (restrictionToClosed i (D.algebra.piece (n : ℤ)))
    (D.chartData.chart_range U hU) ((D.ψ n).app U a) _ (D.ψ_chart U hU n a)

/-- Over an affine open `U` of the base, the global section of `𝒪(n)` on the chart determined by a
local section `a` of `𝒜_n` pulls back to zero on the part of `Z` lying over the chart exactly when
`𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))` kills `a`. -/
theorem pullbackGlobalSections_degreeSection_eq_zero_iff (U : S.Opens) (hU : IsAffineOpen U)
    (n : ℕ) (a : Γ(A.piece (n : ℤ), U)) :
    pullbackGlobalSections (pullback.snd i ((relativeProj A).chart U hU))
        (twistingSheaf (A.grading U) (n : ℤ))
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩) = 0 ↔
      ((psiClosedHom D (closedIdealDegreeZero D i)
            (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)).app
          (n : ℤ)).app U a = 0 := by
  let := D.chartData.chart_isOpenImmersion U hU
  have hnat := DCAG.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality
    (pullback.snd i ((relativeProj A).chart U hU))
    (D.chartData.chartIso U hU (n : ℤ)).inv
    (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection (A.grading U) n
      ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩)
  have hiso := RestrictUnit.isIso_iso_hom_app
    ((Scheme.Modules.pullback (pullback.snd i ((relativeProj A).chart U hU))).mapIso
      (D.chartData.chartIso U hU (n : ℤ)).symm) ⊤
  refine Iff.trans ?_ (restrictionToClosed_chartIso_eq_zero_iff D i U hU n a)
  refine Iff.trans ?_ (ChartUnit.pullbackGlobalSections_restrict_eq_zero_iff i
    ((relativeProj A).chart U hU) (D.algebra.piece (n : ℤ))
    ((D.chartData.chartIso U hU (n : ℤ)).inv.app ⊤
      (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection (A.grading U) n
        ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩)))
  rw [hnat]
  exact (RestrictUnit.apply_eq_zero_iff_of_isIso _ hiso _).symm

/-! ### The chart comparison as an equality of ideals -/

/-- A homogeneous local section over an affine open of the base lies in the vanishing ideal of `Z`
exactly when the twisted section it determines on the chart pulls back to zero on the part of `Z`
lying over that chart. -/
theorem mem_closedVanishingIdeal_iff_chart (U : S.Opens) (hU : IsAffineOpen U) (n : ℕ)
    (a : Γ(A.piece (n : ℤ), U)) :
    a ∈ ((closedVanishingIdeal D (closedIdealDegreeZero D i)
          (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)).piece
        (n : ℤ)).toSubmodule.obj (op U) ↔
      pullbackGlobalSections (pullback.snd i ((relativeProj A).chart U hU))
        (twistingSheaf (A.grading U) (n : ℤ))
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩) = 0 :=
  (mem_closedVanishingIdeal_iff D (closedIdealDegreeZero D i)
      (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i) (n : ℤ) U a).trans
    (pullbackGlobalSections_degreeSection_eq_zero_iff D i U hU n a).symm

/-- Over an affine open `U` of the base, the homogeneous ideal of `Γ(U, 𝒜)` given by the vanishing
ideal of `Z` is the homogeneous ideal of the part of `Z` lying over the chart. -/
theorem sectionGradedIdeal_eq_idealOfClosedSubscheme (U : S.Opens) (hU : IsAffineOpen U) :
    (sectionGradedIdeal A
        (closedVanishingIdeal D (closedIdealDegreeZero D i)
          (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i))
        (isQuasicoherentQuotPieces_kernelGradedIdeal _) U).toIdeal =
      DCAG.AlgebraicGeometry.IdealOfClosedSubscheme.idealOfClosedSubscheme (A.grading U)
        (pullback.snd i ((relativeProj A).chart U hU)) := by
  classical
  refine le_antisymm (fun w hw => ?_) (Ideal.span_le.2 ?_)
  · replace hw := (mem_sectionGradedIdeal_iff A _ _ U w).1 hw
    rw [← DirectSum.sum_support_of w]
    refine Ideal.sum_mem _ fun m _ => Ideal.subset_span
      ⟨m, ⟨DirectSum.of (A.sectionPieces U) m (w m), A.of_mem_grading U (w m)⟩, rfl, ?_⟩
    exact (mem_closedVanishingIdeal_iff_chart D i U hU m (w m)).1 (hw m)
  · rintro x ⟨m, b, rfl, hb⟩
    obtain ⟨y, hy⟩ := b.2
    simp only [SetLike.mem_coe]
    refine (mem_sectionGradedIdeal_iff A _ _ U (b : A.sectionRing U)).2 fun k => ?_
    rcases eq_or_ne m k with rfl | hmk
    · rw [← hy, DirectSum.of_eq_same]
      refine (mem_closedVanishingIdeal_iff_chart D i U hU m y).2 ?_
      rw [show (⟨DirectSum.of (A.sectionPieces U) m y, A.of_mem_grading U y⟩ :
        A.grading U m) = b from Subtype.ext hy]
      exact hb
    · rw [← hy, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmk)]
      exact Submodule.zero_mem _

/-! ### The presentation of a closed subscheme -/

/-- Over an affine open of the base, the part of the closed subscheme lying over the chart and the
chart map of `𝒜 ⟶ 𝒜/ℐ` cut out the same ideal sheaf of the chart ([Stacks, Tag 0801]). -/
theorem ker_eq_chartMap_ker (U : S.Opens) (hU : IsAffineOpen U) :
    (pullback.snd i ((relativeProj A).chart U hU)).ker =
      (ProjBundleSurjection.chartMap
        (surjectiveOnAffineSections_quotMk A
          (closedVanishingIdeal D (closedIdealDegreeZero D i)
            (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i))
          (isQuasicoherentQuotPieces_kernelGradedIdeal _)
          (isQuasicoherent_kernelGradedIdeal_piece _))
        U hU).ker := by
  have : CompactSpace (AlgebraicGeometry.Proj (A.grading U)) :=
    compactSpace_proj_grading A U hU
  rw [chartMap_quotMk_eq A
      (closedVanishingIdeal D (closedIdealDegreeZero D i)
        (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i))
      (isQuasicoherentQuotPieces_kernelGradedIdeal _) (isQuasicoherent_kernelGradedIdeal_piece _)
      hU,
    Scheme.Hom.ker_comp_of_isIso]
  exact DCAG.ProjChartKerQuotient.ker_eq_ker_projMap_quotientMk (A.grading U)
    (pullback.snd i ((relativeProj A).chart U hU)) _
    (sectionGradedIdeal_eq_idealOfClosedSubscheme D i U hU) _

/-- The presentation of a closed subscheme `Z` of `Proj_S(𝒜)` by the quotient of `𝒜` by the
vanishing ideal of `Z`, for given data of twists ([Stacks, Tag 0801]). -/
def gradedQuotientPresentationOfTwistData : GradedQuotientPresentation A i :=
  gradedQuotientPresentationKernelOfForallChart A
    (psiClosedHom D (closedIdealDegreeZero D i)
      (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i))
    i fun U => ker_eq_chartMap_ker D i U.1 U.2

/-- The restriction of the degree-`n` twist to the closed subscheme, as a module on it. -/
def restrictedTwist (n : ℕ) : Z.Modules :=
  (Scheme.Modules.pullback i).obj ((twistSheafGradedAlgebra D).piece (n : ℤ))

/-- Restriction of the homogeneous sections of degree `n` to the closed subscheme: the
homogeneous-section map of the relative Proj followed by the restriction `𝒪(n) ⟶ i_*i^*𝒪(n)`, with
the two direct images composed. -/
def restrictionOfDegree (n : ℕ) :
    (A.piece (n : ℤ) : S.Modules) ⟶
      (Scheme.Modules.pushforward (i ≫ (relativeProj A).toBase)).obj (restrictedTwist D i n) :=
  D.ψ n ≫ (Scheme.Modules.pushforward (relativeProj A).toBase).map
      (restrictionToClosed i ((twistSheafGradedAlgebra D).piece (n : ℤ))) ≫
    (Scheme.Modules.pushforwardComp i (relativeProj A).toBase).hom.app (restrictedTwist D i n)

omit [IsClosedImmersion i] [QuasiCompact (relativeProj A).toBase] in
/-- The restriction map on sections is the restriction of the twisted section to the closed
subscheme: the comparison of the two direct images is the identity on sections. -/
theorem restrictionOfDegree_app (n : ℕ) (W : S.Opens) (a : Γ(A.piece (n : ℤ), W)) :
    (restrictionOfDegree D i n).app W a =
      (restrictionToClosed i ((twistSheafGradedAlgebra D).piece (n : ℤ))).app
        ((relativeProj A).toBase ⁻¹ᵁ W) ((D.ψ n).app W a) :=
  rfl

/-- The vanishing-ideal presentation of a closed subscheme of a quasi-compact relative `Proj`, for
given data of twists ([Stacks, Tag 0801]). -/
@[ega "II 3.6.2"]
def vanishingIdealPresentationOfTwistData : VanishingIdealPresentation A i where
  ideal :=
    closedVanishingIdeal D (closedIdealDegreeZero D i)
      (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)
  quotQc := isQuasicoherentQuotPieces_kernelGradedIdeal _
  surjective := (gradedQuotientPresentationOfTwistData D i).surjective
  iso := (gradedQuotientPresentationOfTwistData D i).iso
  iso_comp := (gradedQuotientPresentationOfTwistData D i).iso_comp
  restricted n := restrictedTwist D i n
  restriction n := restrictionOfDegree D i n
  mem_ideal n W a h := by
    refine (mem_closedVanishingIdeal_iff D (closedIdealDegreeZero D i)
      (isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero D i)
      (n : ℤ) W a).2 ?_
    refine (psiClosedHom_app_eq_zero_iff D i W n a).2 ?_
    rw [← restrictionOfDegree_app D i n W a]
    exact h

/-- The vanishing-ideal presentation of a closed subscheme of a quasi-compact relative `Proj`
([Stacks, Tag 0801]). -/
def vanishingIdealPresentation : VanishingIdealPresentation A i :=
  vanishingIdealPresentationOfTwistData (GluedTwistAlgebra.twistDataOfGradedAlgebra A) i

end DCAG.AlgebraicGeometry.RelativeProjTwists

end

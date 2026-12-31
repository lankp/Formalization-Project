/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartBaseClause.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineBaseHom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartConverse

/-!
# The morphism to the relative `Proj` given by quadruples is a morphism over the base

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `d ≥ 1` and `X` its relative `Proj`. For
an affine open `U` of `S`, the morphism `T ⟶ X` given by an element of `F_d(T)` for `𝒜|_U` is a
morphism over `S`. Elements for two affine opens that give the same morphism to `X` come from one
element for `𝒜`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartEquiv_comp_projInclusionToOpen`: the
  morphism `T ⟶ Proj 𝒜(U)` is a morphism over `U`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_comp_toBase`: the morphism `T ⟶ X` is a
  morphism over `S`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv_eq_of_chartHom_eq_of_eq`: elements
  with the same morphism to `X`.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismsIntoProj (toProj)
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u v

namespace AlgebraicGeometry.Proj

/-- For equal graded rings and corresponding ring homomorphisms from a ring `W` to the subrings of
degree `0`, the morphisms `Proj ⟶ Spec W` correspond. -/
theorem toSpecZero_comp_specMap_congr {σ₁ σ₂ : Type v} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [AddSubgroupClass σ₁ R₁] [AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) [i : GradedRing 𝒜] [j : GradedRing ℬ]
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    (hProj : AlgebraicGeometry.Proj 𝒜 = AlgebraicGeometry.Proj ℬ)
    {W : CommRingCat.{u}} (p : W ⟶ CommRingCat.of (𝒜 0)) (q : W ⟶ CommRingCat.of (ℬ 0))
    (hpq : ∀ w : W, HEq ((p.hom w : 𝒜 0) : R₁) ((q.hom w : ℬ 0) : R₂))
    {Y : Scheme.{u}} (e : Spec W ⟶ Y) :
    eqToHom hProj ≫ AlgebraicGeometry.Proj.toSpecZero ℬ ≫ Spec.map q ≫ e
      = AlgebraicGeometry.Proj.toSpecZero 𝒜 ≫ Spec.map p ≫ e := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := AlgebraicGeometry.Proj.gradedRing_eq i j
  obtain rfl : p = q :=
    CommRingCat.hom_ext (RingHom.ext fun w ↦ Subtype.ext (eq_of_heq (hpq w)))
  simp

end AlgebraicGeometry.Proj

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- The homomorphism from the global sections of `𝒪_U` to those of `𝒜|_U` is the homomorphism of `𝒜`
on the image of `U` in `S`. -/
theorem restrict_ι_strHom_top (r : Γ(U.toScheme, (⊤ : U.toScheme.Opens))) :
    (A.restrict U.ι).strHom (⊤ : U.toScheme.Opens) r
      = A.strHom (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) r := by
  have key : (A.restrict U.ι).strHom (⊤ : U.toScheme.Opens) r
      = A.strHom (U.ι ''ᵁ (⊤ : U.toScheme.Opens))
        ((U.ι.appIso (⊤ : U.toScheme.Opens)).inv r) := rfl
  exact key.trans (congrArg (fun e : Γ(S, U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ≅
    Γ(U.toScheme, (⊤ : U.toScheme.Opens)) ↦ A.strHom (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) (e.inv r))
      (AlgebraicGeometry.Scheme.Opens.ι_appIso U ⊤))

/-- The homomorphism from the global sections of `𝒪_U` to those of `𝒜|_U` corresponds to the
homomorphism `𝒪_S(U) ⟶ 𝒜(U)`. -/
theorem heq_restrict_ι_strHom_top (r : Γ(U.toScheme, (⊤ : U.toScheme.Opens))) :
    HEq ((A.restrict U.ι).strHom (⊤ : U.toScheme.Opens) r) (A.strHom U (U.topIso.hom r)) := by
  rw [A.restrict_ι_strHom_top U r]
  have key : ∀ (W : S.Opens) (hW : W = U) (r' : Γ(S, W)),
      HEq (A.strHom W r') (A.strHom U (S.presheaf.map (eqToHom hW.symm).op r')) := by
    rintro W rfl r'
    simp
  exact key (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) U.ι_image_top r

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-! ### The morphism `Proj 𝒜(U) ⟶ U` -/

/-- For an affine open `U`, the morphism `Proj 𝒜(U) ⟶ U` is the composite of
`Proj 𝒜(U) ⟶ Spec 𝒜_0(U)`, the morphism to the spectrum of the global sections of `𝒪_U` and the
isomorphism of this spectrum with `U`. -/
theorem projInclusionToOpen_eq (hU : IsAffineOpen U) :
    haveI : IsAffine U.toScheme := hU
    projInclusionToOpen A U hU
      = AlgebraicGeometry.Proj.toSpecZero (A.grading U)
        ≫ Spec.map (U.topIso.hom ≫ CommRingCat.ofHom (A.gradeZeroHom U))
        ≫ U.toScheme.isoSpec.inv := by
  have : IsAffine U.toScheme := hU
  have hz : A.toGradedAlgebra.strZero ⟨U, hU⟩ = CommRingCat.ofHom (A.gradeZeroHom U) :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext
      ((A.toGradedAlgebra.coe_strZero_apply ⟨U, hU⟩ r).trans (A.coe_gradeZeroHom U r).symm))
  have hiso : hU.isoSpec.inv = Spec.map U.topIso.hom ≫ U.toScheme.isoSpec.inv := by
    rw [AlgebraicGeometry.IsAffineOpen.isoSpec]
    exact Iso.trans_inv _ _
  change AlgebraicGeometry.Proj.toSpecZero (A.grading U)
      ≫ Spec.map (A.toGradedAlgebra.strZero ⟨U, hU⟩) ≫ hU.isoSpec.inv = _
  rw [hz, hiso, Spec.map_comp]
  exact congrArg (fun z ↦ AlgebraicGeometry.Proj.toSpecZero (A.grading U) ≫ z)
    (Category.assoc _ _ _).symm

/-- For an affine open `U`, the morphism `Proj 𝒜(U) ⟶ U` in terms of the graded ring of global
sections of `𝒜|_U`. -/
theorem eqToHom_restrict_ι_proj_comp_projInclusionToOpen (hU : IsAffineOpen U) :
    haveI : IsAffine U.toScheme := hU
    eqToHom (restrict_ι_proj A U) ≫ projInclusionToOpen A U hU
      = AlgebraicGeometry.Proj.toSpecZero
            ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens))
          ≫ Spec.map (AffineTripleSections.structureRingHom (A.restrict U.ι))
          ≫ U.toScheme.isoSpec.inv := by
  have : IsAffine U.toScheme := hU
  rw [projInclusionToOpen_eq A U hU]
  exact AlgebraicGeometry.Proj.toSpecZero_comp_specMap_congr
    ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) (A.grading U)
    (SheafGradedAlgebra.restrict_ι_sectionRing_top A U)
    (restrict_ι_addSubgroup_eq_top A U) (restrict_ι_commRing_heq_top A U)
    (restrict_ι_setLike_heq_top A U) (SheafGradedAlgebra.restrict_ι_grading_top A U)
    (restrict_ι_proj A U) (AffineTripleSections.structureRingHom (A.restrict U.ι))
    (U.topIso.hom ≫ CommRingCat.ofHom (A.gradeZeroHom U))
    (fun r ↦ A.heq_restrict_ι_strHom_top U r) _

/-! ### Morphisms over the base -/

/-- For an affine open `U`, the morphism `T ⟶ Proj 𝒜(U)` given by an element of `F_d(T)` for `𝒜|_U`
is a morphism over `U`. -/
theorem Fd.chartEquiv_comp_projInclusionToOpen (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k)
    (T : Scheme.{u}) (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartEquiv A U hU hk T ξ
        ≫ (degreeOpen (A.grading U) k).ι ≫ projInclusionToOpen A U hU
      = ξ.1 := by
  have : IsAffine U.toScheme := hU
  have hqc : ∀ n : ℤ, ((situationAlgebra (A.restrict U.ι)).piece n).IsQuasicoherent :=
    fun n ↦ (A.restrict U.ι).isQuasicoherent n
  have hbridge : toProj (A.grading U) (Fd.chartEquiv A U hU hk T ξ)
      = toProj ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens))
          (Quadruple.classifyingHomOfClass hk hqc ξ.2)
        ≫ eqToHom (restrict_ι_proj A U) := by
    change (Quadruple.classifyingHomOfClass hk hqc ξ.2
        ≫ eqToHom (SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme A U k))
        ≫ (degreeOpen (A.grading U) k).ι = _
    rw [Category.assoc, eqToHom_comp_ι (restrict_ι_proj A U)
      (restrict_ι_degreeOpen_heq A U k)
      (SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme A U k)]
    exact (Category.assoc _ _ _).symm
  have hgoal : Fd.chartEquiv A U hU hk T ξ
        ≫ (degreeOpen (A.grading U) k).ι ≫ projInclusionToOpen A U hU
      = toProj (A.grading U) (Fd.chartEquiv A U hU hk T ξ) ≫ projInclusionToOpen A U hU :=
    (Category.assoc _ _ _).symm
  rw [hgoal, hbridge, Category.assoc,
    eqToHom_restrict_ι_proj_comp_projInclusionToOpen A U hU]
  exact Quadruple.toProj_classifyingHomOfClass_comp_toSpecZero hk ξ

/-- For an affine open `U`, the morphism from the open `U_d` of `Proj 𝒜(U)` to `S` of the universal
element is the composite of the chart with `X ⟶ S`. -/
theorem Fd.chartBaseHom_comp_ι (P : RelativeProjData A) (hU : IsAffineOpen U) {k : ℕ}
    (hk : 0 < k) :
    Fd.chartBaseHom A U hU hk ≫ U.ι
      = (degreeOpen (A.grading U) k).ι ≫ P.chart U hU ≫ P.toBase := by
  have key : (degreeOpen (A.grading U) k).ι ≫ projInclusionToOpen A U hU
      = Fd.chartBaseHom A U hU hk := by
    have h := Fd.chartEquiv_comp_projInclusionToOpen A U hU hk
      (degreeOpen (A.grading U) k).toScheme
      ((Fd.chartEquiv A U hU hk (degreeOpen (A.grading U) k).toScheme).symm (𝟙 _))
    rw [Equiv.apply_symm_apply, Category.id_comp] at h
    exact h
  rw [(P.chart_isPullback U hU).w]
  exact (congrArg (fun z ↦ z ≫ U.ι) key.symm).trans (Category.assoc _ _ _)

/-- For an affine open `U`, the morphism `T ⟶ X` given by an element of `F_d(T)` for `𝒜|_U` is a
morphism over `S`. -/
theorem Fd.chartHom_comp_toBase (P : RelativeProjData A) (hU : IsAffineOpen U) {k : ℕ}
    (hk : 0 < k) (T : Scheme.{u}) (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartHom A U P hU hk T ξ ≫ P.toBase = ξ.1 ≫ U.ι := by
  have hξ : ξ.1 = Fd.chartEquiv A U hU hk T ξ ≫ Fd.chartBaseHom A U hU hk := by
    refine Eq.trans (congrArg (fun z : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T ↦ z.1)
      ((Fd.chartEquiv A U hU hk T).symm_apply_apply ξ).symm) ?_
    exact Fd.chartEquiv_symm_fst A U hU hk (Fd.chartEquiv A U hU hk T ξ)
  rw [hξ, Category.assoc, Fd.chartBaseHom_comp_ι A U P hU hk, Fd.chartHom_eq_comp A U P hU hk T,
    Category.assoc]
  exact congrArg (fun z ↦ Fd.chartEquiv A U hU hk T ξ ≫ z) (Category.assoc _ _ _)

/-! ### Elements with the same morphism -/

/-- Let `U` and `V` be affine opens. If elements of `F_d(T)` for `𝒜|_U` and `𝒜|_V` give the same
morphism to `X`, then they have the same image in `F_d(T)` for `𝒜`. -/
theorem Fd.chartClassInv_eq_of_chartHom_eq_of_eq (V : S.Opens) (P : RelativeProjData A)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (ηU : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)
    (ηV : Fd (situationAlgebra (A.restrict V.ι)) (k : ℤ) T)
    (h : Fd.chartHom A U P hU hk T ηU = Fd.chartHom A V P hV hk T ηV) :
    Fd.chartClassInv A U ηU = Fd.chartClassInv A V ηV :=
  Fd.chartClassInv_eq_of_chartHom_eq A U V P hU hV hk ηU ηV
    (((Fd.chartHom_comp_toBase A U P hU hk T ηU).symm.trans
      (congrArg (fun z ↦ z ≫ P.toBase) h)).trans
      (Fd.chartHom_comp_toBase A V P hV hk T ηV)) h

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

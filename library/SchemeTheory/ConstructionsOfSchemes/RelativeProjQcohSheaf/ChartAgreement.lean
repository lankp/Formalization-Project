/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassComap
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassInverse
public import SchemeTheory.Schemes.OpensCoverHom

/-!
# The morphisms to the relative `Proj` given by two affine opens agree

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `d ≥ 1` and `X` its relative `Proj`. For
an affine open `U` of `S` an element of `F_d(T)` for the restriction `𝒜|_U` gives a morphism
`T ⟶ X`. If elements for two affine opens come from one element of `F_d(T)` for `𝒜`, then their
morphisms are equal.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.congrBaseStrict`: a quadruple as a
  quadruple over an equal morphism.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.toProj_chartEquiv_chartClass_comp_projMap`: the
  compatibility of the morphisms to `Proj 𝒜(U)` with homomorphisms of graded rings.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.`
  `Fd.toProj_chartEquiv_chartClass_comp_projInclusionMap`:
  the compatibility with `Proj 𝒜(Z) ⟶ Proj 𝒜(U)` for `Z ⊆ U`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_eq_of_le`: the morphisms to `X` agree
  for `Z ⊆ U`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_eq_of_chartClassInv_eq`: the morphisms
  to `X` agree for any two affine opens.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTripleClassifying
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u v w

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Generating sections for equal graded rings -/

/-- For equal graded rings and corresponding triples, the sections of `L` given by the elements of
degree `d` generate `L` for one triple if they do for the other. -/
theorem iSup_nonvanishingOpen_psiSection_heq {σ₁ σ₂ : Type w} {R₁ R₂ : Type u}
    [cr₁ : CommRing R₁] [cr₂ : CommRing R₂] [sl₁ : SetLike σ₁ R₁] [sl₂ : SetLike σ₂ R₂]
    [asc₁ : AddSubgroupClass σ₁ R₁] [asc₂ : AddSubgroupClass σ₂ R₂]
    (𝒜 : ℕ → σ₁) (ℬ : ℕ → σ₂) (i : GradedRing 𝒜) (j : GradedRing ℬ)
    (hR : R₁ = R₂) (hσ : σ₁ = σ₂) (hcr : HEq cr₁ cr₂) (hsl : HEq sl₁ sl₂) (h𝒜 : HEq 𝒜 ℬ)
    {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules} [DCAG.Ample.IsInvertibleModule Y L]
    (ψ : @VeroneseSections σ₁ R₁ cr₁ sl₁ asc₁ 𝒜 i d Y L)
    (ψ' : @VeroneseSections σ₂ R₂ cr₂ sl₂ asc₂ ℬ j d Y L) (hψ : HEq ψ ψ')
    (hgen : (⨆ g : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ g)) = ⊤) :
    (⨆ g : ℬ d, nonvanishingOpen Y L (psiSection ℬ ψ' g)) = ⊤ := by
  subst hR
  subst hσ
  obtain rfl := eq_of_heq hcr
  obtain rfl := eq_of_heq hsl
  obtain rfl := eq_of_heq h𝒜
  obtain rfl := AlgebraicGeometry.Proj.gradedRing_eq i j
  obtain rfl := eq_of_heq hψ
  exact hgen

section Restrict

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens) {U' : S.Opens} {k : ℕ}
  {T : Scheme.{u}} (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L]

/-- Let `U'` be the image of `U` in `S`. For corresponding triples for the graded ring of global
sections of `𝒜|_U` and for `𝒜(U')`, the sections given by the elements of degree `d` generate `L`
for `𝒜(U')` if they do for `𝒜|_U`. -/
theorem iSup_nonvanishingOpen_psiSection_restrict_heq
    (hU' : U.ι ''ᵁ (⊤ : Opens U.toScheme.toRingedSpace.carrier) = U')
    (ψ : VeroneseSections ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) k L)
    (ψ' : VeroneseSections (A.grading U') k L) (hψ : HEq ψ ψ')
    (hgen : (⨆ g : (A.restrict U.ι).grading (⊤ : U.toScheme.Opens) k,
      nonvanishingOpen T L
        (psiSection ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens)) ψ g)) = ⊤) :
    (⨆ g : A.grading U' k, nonvanishingOpen T L (psiSection (A.grading U') ψ' g)) = ⊤ := by
  subst hU'
  exact iSup_nonvanishingOpen_psiSection_heq _ _ _ _
    (SheafGradedAlgebra.restrict_ι_sectionRing_image A U)
    (SheafGradedAlgebra.restrict_ι_addSubgroup_eq A U)
    (SheafGradedAlgebra.restrict_ι_commRing_heq A U)
    (SheafGradedAlgebra.restrict_ι_setLike_heq A U)
    (SheafGradedAlgebra.restrict_ι_grading_heq A U) ψ ψ' hψ hgen

end Restrict

/-! ### Quadruples over equal morphisms -/

namespace Quadruple

variable {T S : Scheme.{u}}
  {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- A quadruple over `g`, as a quadruple over an equal morphism `g'` with the same invertible
sheaf. -/
def congrBaseStrict {g g' : T ⟶ S} (h : g = g') (P : Quadruple g B d) : Quadruple g' B d where
  L := P.L
  isInvertible := P.isInvertible
  twisting := Twisting.congrBase h P.twisting
  epi_app_one := by
    subst h
    exact P.epi_app_one

/-- The invertible sheaf of this quadruple is the given one. -/
@[simp] theorem congrBaseStrict_L {g g' : T ⟶ S} (h : g = g') (P : Quadruple g B d) :
    (congrBaseStrict h P).L = P.L := rfl

/-- The map of this quadruple is the given one, over the equal morphism. -/
@[simp] theorem congrBaseStrict_twisting {g g' : T ⟶ S} (h : g = g') (P : Quadruple g B d) :
    (congrBaseStrict h P).twisting = Twisting.congrBase h P.twisting := rfl

/-- For the same morphism this is the given quadruple. -/
@[simp] theorem congrBaseStrict_rfl {g : T ⟶ S} (P : Quadruple g B d) :
    congrBaseStrict (rfl : g = g) P = P := rfl

/-- Let `g = g'`. A class over `g'` that corresponds to the class of a quadruple `P` over `g` is the
class of `P`, taken over `g'`. -/
theorem eq_mk_congrBaseStrict_of_heq {g g' : T ⟶ S} (h : g = g') (P : Quadruple g B d)
    (q : Quotient (Quadruple.setoid g' B d))
    (hq : HEq q (Quotient.mk (Quadruple.setoid g B d) P)) :
    q = Quotient.mk (Quadruple.setoid g' B d) (congrBaseStrict h P) := by
  subst h
  rw [congrBaseStrict_rfl]
  exact eq_of_heq hq

end Quadruple

/-! ### Two affine opens, one contained in the other -/

section Nested

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) {Z : S.Opens} (U : S.Opens)

/-- The sections of the invertible sheaf of a quadruple given by the elements of degree `d` of
`𝒜(U)` generate it. -/
theorem Quadruple.iSup_nonvanishingOpen_psiSection_chartTwisting (hU : IsAffineOpen U) {k : ℕ}
    {T : Scheme.{u}}
    (gU : T ⟶ U.toScheme) (P : Quadruple (gU ≫ U.ι) (situationAlgebra A) (k : ℤ))
    {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L] (hL : P.L = L)
    (ψ : VeroneseSections (A.grading U) k L)
    (hψ : HEq (veroneseSections (chartTwisting A U gU P.twisting)) ψ) :
    ⨆ g : A.grading U k, nonvanishingOpen T L (psiSection (A.grading U) ψ g) = ⊤ := by
  subst hL
  have : IsAffine U.toScheme := hU
  exact iSup_nonvanishingOpen_psiSection_restrict_heq A U (L := P.L) U.ι_image_top _ _ hψ
    (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top (B := A.restrict U.ι) (d := k)
      (fun n ↦ (A.restrict U.ι).isQuasicoherent n)
      ((P.baseChangeDown U.ι gU (situationAlgebra A) (k : ℤ)).algebraTransport _
        (isIso_unitalHomInverse_app _ (isIso_restrictPullbackUnitalHom_app_forall A U.ι))))

/-- The morphism to `Proj 𝒜(U)` given by a quadruple for `𝒜` over a morphism `T ⟶ U ⟶ S` is the one
given by its triple for the graded ring `𝒜(U)`. -/
theorem Fd.toProj_chartEquiv_chartClass_mk (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k)
    {T : Scheme.{u}} (gU : T ⟶ U.toScheme)
    (P : Quadruple (gU ≫ U.ι) (situationAlgebra A) (k : ℤ))
    {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L] (hL : P.L = L)
    (ψ : VeroneseSections (A.grading U) k L)
    (hψ : HEq (veroneseSections (chartTwisting A U gU P.twisting)) ψ)
    (hgen : ⨆ g : A.grading U k, nonvanishingOpen T L (psiSection (A.grading U) ψ g) = ⊤) :
    toProj (A.grading U)
        (Fd.chartEquiv A U hU hk T (Fd.chartClass A U gU (Quotient.mk _ P))) =
      toProj (A.grading U) (classifyingHom (A.grading U) hk ψ hgen) :=
  Fd.toProj_chartEquiv_mk A U hU hk gU
    ((P.baseChangeDown U.ι gU (situationAlgebra A) (k : ℤ)).algebraTransport _
      (isIso_unitalHomInverse_app _ (isIso_restrictPullbackUnitalHom_app_forall A U.ι)))
    hL ψ hψ hgen

/-- Let `𝒜'` be a quasi-coherent graded algebra on a scheme `S'`, `V'` an affine open of `S'` and
`φ : 𝒜(U) ⟶ 𝒜'(V')` a homomorphism of graded rings such that the image of the irrelevant ideal
generates the irrelevant ideal. If the triple of a quadruple for `𝒜` is the composite of `φ` with
the triple of a quadruple for `𝒜'`, then the morphism to `Proj 𝒜(U)` is the composite of the
morphism to `Proj 𝒜'(V')` with `Proj φ`. -/
theorem Fd.toProj_chartEquiv_chartClass_comp_projMap {S' : Scheme.{u}}
    (A' : SheafGradedAlgebra S') (V' : S'.Opens) (hV' : IsAffineOpen V') (hU : IsAffineOpen U)
    {k : ℕ} (hk : 0 < k) {T : Scheme.{u}} (gV' : T ⟶ V'.toScheme) (gU : T ⟶ U.toScheme)
    (P' : Quadruple (gV' ≫ V'.ι) (situationAlgebra A') (k : ℤ))
    (P : Quadruple (gU ≫ U.ι) (situationAlgebra A) (k : ℤ))
    {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L] (hL' : P'.L = L) (hL : P.L = L)
    (φ : A.grading U →+*ᵍ A'.grading V')
    (hφ : HomogeneousIdeal.irrelevant (A'.grading V') ≤
      (HomogeneousIdeal.irrelevant (A.grading U)).map φ)
    (ψ : VeroneseSections (A'.grading V') k L)
    (hψ' : HEq (veroneseSections (chartTwisting A' V' gV' P'.twisting)) ψ)
    (hψ : HEq (veroneseSections (chartTwisting A U gU P.twisting))
      (ProjChartGradedClassifying.comapVeronese φ ψ)) :
    toProj (A'.grading V')
          (Fd.chartEquiv A' V' hV' hk T (Fd.chartClass A' V' gV' (Quotient.mk _ P')))
        ≫ AlgebraicGeometry.Proj.map φ hφ =
      toProj (A.grading U)
        (Fd.chartEquiv A U hU hk T (Fd.chartClass A U gU (Quotient.mk _ P))) := by
  have hgen := Quadruple.iSup_nonvanishingOpen_psiSection_chartTwisting A U hU gU P hL _ hψ
  rw [Fd.toProj_chartEquiv_chartClass_mk A' V' hV' hk gV' P' hL' ψ hψ'
      (ProjChartGradedClassifying.iSup_nonvanishingOpen_psiSection_comapVeronese φ ψ hgen),
    Fd.toProj_chartEquiv_chartClass_mk A U hU hk gU P hL _ hψ hgen]
  exact ProjChartGradedClassifying.toProj_classifyingHom_comp_projMap φ ψ hφ hk hgen

/-- Let `Z ⊆ U` be affine opens and let a quadruple for `𝒜` be given over a morphism `T ⟶ S` that
factors through `Z` and `U`. The morphism to `Proj 𝒜(Z)` that it gives, followed by
`Proj 𝒜(Z) ⟶ Proj 𝒜(U)`, is the morphism to `Proj 𝒜(U)` that it gives. -/
theorem Fd.toProj_chartEquiv_chartClass_comp_projInclusionMap (hZU : Z ≤ U)
    (hZ : IsAffineOpen Z) (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (gZ : T ⟶ Z.toScheme) (gU : T ⟶ U.toScheme) (hbase : gU ≫ U.ι = gZ ≫ Z.ι)
    (P : Quadruple (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ)) :
    toProj (A.grading Z)
          (Fd.chartEquiv A Z hZ hk T (Fd.chartClass A Z gZ (Quotient.mk _ P)))
        ≫ RelativeProj.projInclusionMap A Z U hZU hZ hU
      = toProj (A.grading U)
          (Fd.chartEquiv A U hU hk T
            (Fd.chartClass A U gU (Quotient.mk _ (Quadruple.congrBaseStrict hbase.symm P)))) := by
  have : IsAffine U.toScheme := hU
  obtain ⟨ψ, hψ⟩ := exists_veroneseSections_restrict A Z (L := P.L) Z.ι_image_top
    (veroneseSections (chartTwisting A Z gZ P.twisting))
  have hψU := heq_comapVeronese_chartTwisting A gZ gU hZU hbase
    (Twisting.congrBase hbase.symm P.twisting) P.twisting
    (Twisting.heq_congrBase hbase.symm P.twisting) ψ hψ
  have hgen := Quadruple.iSup_nonvanishingOpen_psiSection_chartTwisting A U hU gU
    (Quadruple.congrBaseStrict hbase.symm P) rfl _ hψU
  rw [Fd.toProj_chartEquiv_chartClass_mk A Z hZ hk gZ P rfl ψ hψ
      (ProjChartGradedClassifying.iSup_nonvanishingOpen_psiSection_comapVeronese
        (A.res hZU) ψ hgen),
    Fd.toProj_chartEquiv_chartClass_mk A U hU hk gU (Quadruple.congrBaseStrict hbase.symm P) rfl
      _ hψU hgen]
  exact ProjChartGradedClassifying.toProj_classifyingHom_comp_projInclusionMap A hZU hZ hU ψ hk
    hgen

/-! ### The morphisms to the relative `Proj` -/

/-- Every element of `F_d(T)` for `𝒜|_V` is given by a quadruple for `𝒜`. -/
theorem Fd.exists_eq_chartClass_mk (V : S.Opens) {k : ℤ} {T : Scheme.{u}}
    (η : Fd (situationAlgebra (A.restrict V.ι)) k T) :
    ∃ P : Quadruple (η.1 ≫ V.ι) (situationAlgebra A) k,
      η = Fd.chartClass A V η.1 (Quotient.mk _ P) := by
  obtain ⟨P, hP⟩ := Quotient.exists_rep
    (show Quotient (Quadruple.setoid (η.1 ≫ V.ι) (situationAlgebra A) k) from
      (Fd.chartClassInv A V η).2)
  refine ⟨P, ?_⟩
  rw [hP]
  exact (Fd.chartClass_chartClassInv A V η).symm

/-- If the morphism to `S` of an element of `F_d(T)` for `𝒜` factors through an open `V`, then the
element comes from one for `𝒜|_V`. -/
theorem Fd.exists_chartClassInv_eq (V : S.Opens) {k : ℤ} {T : Scheme.{u}}
    (ξ : Fd (situationAlgebra A) k T) (gV : T ⟶ V.toScheme) (hgV : gV ≫ V.ι = ξ.1) :
    ∃ η : Fd (situationAlgebra (A.restrict V.ι)) k T, Fd.chartClassInv A V η = ξ := by
  obtain ⟨g, q⟩ := ξ
  subst hgV
  exact ⟨Fd.chartClass A V gV q, Fd.chartClassInv_chartClass A V gV q⟩

/-- The morphism to `X` given by an element of `F_d(T)` for `𝒜|_U` is the composite of the morphism
to `Proj 𝒜(U)` with the chart. -/
theorem Fd.chartHom_eq_toProj_comp_chart (P : RelativeProjData A) (hU : IsAffineOpen U)
    {k : ℕ} (hk : 0 < k) (T : Scheme.{u})
    (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartHom A U P hU hk T ξ
      = toProj (A.grading U) (Fd.chartEquiv A U hU hk T ξ) ≫ P.chart U hU :=
  (Fd.chartHom_eq_comp A U P hU hk T ξ).trans (Category.assoc _ _ _).symm

/-- Let `Z ⊆ U` be affine opens. If elements of `F_d(T)` for `𝒜|_Z` and `𝒜|_U` have the same image
in `F_d(T)` for `𝒜`, then they give the same morphism to `X`. -/
theorem Fd.chartHom_eq_of_le (P : RelativeProjData A) (hZU : Z ≤ U)
    (hZ : IsAffineOpen Z) (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (ηZ : Fd (situationAlgebra (A.restrict Z.ι)) (k : ℤ) T)
    (ηU : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)
    (h : Fd.chartClassInv A Z ηZ = Fd.chartClassInv A U ηU) :
    Fd.chartHom A Z P hZ hk T ηZ = Fd.chartHom A U P hU hk T ηU := by
  obtain ⟨gZ, qZ⟩ := ηZ
  obtain ⟨gU, qU⟩ := ηU
  have hbase : gU ≫ U.ι = gZ ≫ Z.ι := (congrArg Sigma.fst h).symm
  -- one quadruple for `𝒜` on `S`, over the factorization through `Z`
  obtain ⟨Pq, hPq⟩ := Quotient.exists_rep
    (show Quotient (Quadruple.setoid (gZ ≫ Z.ι) (situationAlgebra A) (k : ℤ)) from
      (Fd.chartClassInv A Z (⟨gZ, qZ⟩ : Fd (situationAlgebra (A.restrict Z.ι)) (k : ℤ) T)).2)
  have hZclass : (⟨gZ, qZ⟩ : Fd (situationAlgebra (A.restrict Z.ι)) (k : ℤ) T)
      = Fd.chartClass A Z gZ (Quotient.mk _ Pq) := by
    rw [hPq]
    exact (Fd.chartClass_chartClassInv A Z _).symm
  have hq2 : (show Quotient (Quadruple.setoid (gU ≫ U.ι) (situationAlgebra A) (k : ℤ)) from
        (Fd.chartClassInv A U (⟨gU, qU⟩ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)).2)
      = Quotient.mk _ (Quadruple.congrBaseStrict hbase.symm Pq) :=
    Quadruple.eq_mk_congrBaseStrict_of_heq hbase.symm Pq _
      ((Fd.heq_snd h).symm.trans (heq_of_eq hPq.symm))
  have hUclass : (⟨gU, qU⟩ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)
      = Fd.chartClass A U gU (Quotient.mk _ (Quadruple.congrBaseStrict hbase.symm Pq)) := by
    rw [← hq2]
    exact (Fd.chartClass_chartClassInv A U _).symm
  rw [hZclass, hUclass, Fd.chartHom_eq_toProj_comp_chart A Z P hZ hk T,
    Fd.chartHom_eq_toProj_comp_chart A U P hU hk T,
    ← P.chart_transition Z U hZU hZ hU]
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun φ ↦ φ ≫ P.chart U hU)
    (Fd.toProj_chartEquiv_chartClass_comp_projInclusionMap A U hZU hZ hU hk gZ gU hbase Pq)

/-! ### Any two affine opens -/

/-- Let `U` and `V` be affine opens. If elements of `F_d(T)` for `𝒜|_U` and `𝒜|_V` have the same
image in `F_d(T)` for `𝒜`, then they give the same morphism to `X`. -/
theorem Fd.chartHom_eq_of_chartClassInv_eq (P : RelativeProjData A) {V : S.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (ηU : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)
    (ηV : Fd (situationAlgebra (A.restrict V.ι)) (k : ℤ) T)
    (h : Fd.chartClassInv A U ηU = Fd.chartClassInv A V ηV) :
    Fd.chartHom A U P hU hk T ηU = Fd.chartHom A V P hV hk T ηV := by
  have hgU : (Fd.chartClassInv A U ηU).1 = ηU.1 ≫ U.ι := rfl
  have hgV : (Fd.chartClassInv A U ηU).1 = ηV.1 ≫ V.ι :=
    (congrArg Sigma.fst h).trans (Fd.chartClassInv_fst A V ηV)
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  have hmem : (Fd.chartClassInv A U ηU).1.base x ∈ (U ⊓ V : S.Opens) := by
    refine ⟨?_, ?_⟩
    · rw [hgU, ← Scheme.Opens.range_ι U]
      exact ⟨ηU.1.base x, by simp⟩
    · rw [hgV, ← Scheme.Opens.range_ι V]
      exact ⟨ηV.1.base x, by simp⟩
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZUV⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hmem (U ⊓ V : S.Opens).isOpen
  have hZU : Z ≤ U := fun y hy ↦ (hZUV hy).1
  have hZV : Z ≤ V := fun y hy ↦ (hZUV hy).2
  refine ⟨(Fd.chartClassInv A U ηU).1 ⁻¹ᵁ Z, hxZ, ?_⟩
  set j := ((Fd.chartClassInv A U ηU).1 ⁻¹ᵁ Z).ι with hj
  obtain ⟨ηZ, hηZ⟩ := Fd.exists_chartClassInv_eq A Z
    (Fd.pullback j (Fd.chartClassInv A U ηU)) ((Fd.chartClassInv A U ηU).1 ∣_ Z)
    (by rw [Fd.pullback_fst]; exact morphismRestrict_ι _ Z)
  have hcU : Fd.chartClassInv A Z ηZ = Fd.chartClassInv A U (Fd.pullback j ηU) := by
    rw [hηZ, Fd.chartClassInv_pullback]
  have hcV : Fd.chartClassInv A Z ηZ = Fd.chartClassInv A V (Fd.pullback j ηV) := by
    rw [hηZ, Fd.chartClassInv_pullback]
    exact congrArg (Fd.pullback j) h
  refine Eq.trans (Fd.chartHom_pullback A U P hU hk j ηU).symm ?_
  refine Eq.trans (Fd.chartHom_eq_of_le A U P hZU hZ hU hk ηZ (Fd.pullback j ηU) hcU).symm ?_
  refine Eq.trans (Fd.chartHom_eq_of_le A V P hZV hZ hV hk ηZ (Fd.pullback j ηV) hcV) ?_
  exact Fd.chartHom_pullback A V P hV hk j ηV

end Nested

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

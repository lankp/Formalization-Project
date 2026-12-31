/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleSeparation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.AffineChart
public import SchemeTheory.Divisors.ReesRestrictDegOne
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafOfOpen
public import SchemeTheory.PropertiesOfSchemes.Sheaves.SectionsWithSupport.QuasiCompactOpenIdealSheaf
import Preliminaries.Tags.StacksAttribute

/-!
# Separating disjoint opens by a blowup

Let `U` and `V` be disjoint quasi-compact opens of a quasi-compact and quasi-separated scheme `X`.
After a `U ∪ V`-admissible blowup their inverse images lie in complementary open and closed
subschemes. The center is the sum of two ideal sheaves with supports the complements of `U` and `V`.

## Main results

* `DCAG.Blowup.exists_admissibleBlowup_disjoint_open_cover`

## References

* [Stacks Project, Tag 080P](https://stacks.math.columbia.edu/tag/080P)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PH](https://stacks.math.columbia.edu/tag/01PH)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Polynomial TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace DCAG.Blowup

/-! ### Basic opens of `Proj` -/

/-- The basic open of `a + b` in `Proj` lies in the union of those of `a` and `b`. -/
private theorem projBasicOpen_add_le_sup {R : Type*} [CommRing R] {σ : Type*} [SetLike σ R]
    [AddSubgroupClass σ R] (A : ℕ → σ) [GradedRing A] (a b : R) :
    Proj.basicOpen A (a + b) ≤ Proj.basicOpen A a ⊔ Proj.basicOpen A b := by
  intro x hx
  change x ∈ (Proj.basicOpen A a : Set (Proj A)) ∪ (Proj.basicOpen A b : Set (Proj A))
  by_cases ha : a ∈ x.asHomogeneousIdeal
  · by_cases hb : b ∈ x.asHomogeneousIdeal
    · exact absurd (add_mem ha hb) ((Proj.mem_basicOpen A (a + b) x).1 hx)
    · exact Or.inr ((Proj.mem_basicOpen A b x).2 hb)
  · exact Or.inl ((Proj.mem_basicOpen A a x).2 ha)

/-- The basic open of a nilpotent element of `Proj` is empty. -/
private theorem projBasicOpen_eq_bot_of_isNilpotent {R : Type*} [CommRing R] {σ : Type*}
    [SetLike σ R] [AddSubgroupClass σ R] (A : ℕ → σ) [GradedRing A] {a : R}
    (ha : IsNilpotent a) : Proj.basicOpen A a = ⊥ := by
  obtain ⟨n, hn⟩ := ha
  rw [← Proj.basicOpen_pow A a (n + 1) n.succ_pos, pow_succ, hn, zero_mul,
    Proj.basicOpen_zero]

/-! ### Degree-one elements of the Rees algebra -/

/-- The degree-one element of the Rees algebra given by `a + b` is the sum of those given by `a` and
`b`. -/
private theorem reesDegOne_add {R : Type u} [CommRing R] (I : Ideal R) (a b : I) :
    reesDegOne I (a + b).2 = reesDegOne I a.2 + reesDegOne I b.2 :=
  Subtype.ext (by
    change monomial 1 ((a : R) + (b : R)) = monomial 1 (a : R) + monomial 1 (b : R)
    rw [map_add])

/-- If `a * b` is nilpotent, then so is the product of the degree-one elements given by `a` and `b`.
-/
private theorem isNilpotent_reesDegOne_mul {R : Type u} [CommRing R] (I : Ideal R) (a b : I)
    (hab : IsNilpotent ((a : R) * b)) :
    IsNilpotent (reesDegOne I a.2 * reesDegOne I b.2) := by
  obtain ⟨n, hn⟩ := hab
  refine ⟨n + 1, Subtype.ext ?_⟩
  change (monomial 1 (a : R) * monomial 1 (b : R)) ^ (n + 1) = 0
  rw [monomial_mul_monomial, monomial_pow, pow_succ, hn, zero_mul, map_zero]

/-! ### The affine charts of a blowup, as opens of the blowup -/

variable {X : Scheme.{u}}

/-- The chart of the blowup given by an affine open `W` and a section `a` of the center over `W`. -/
private def chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) (a : ℐ.ideal W) :
    (blowUp ℐ).Opens :=
  blowUpChart ℐ W ''ᵁ Proj.basicOpen (reesGrading (ℐ.ideal W)) (reesDegOne (ℐ.ideal W) a.2)

/-- A point lies in the chart given by `a` if and only if it is the image of a point of the basic
open of `a t`. -/
private theorem mem_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) (a : ℐ.ideal W)
    (p : blowUp ℐ) :
    p ∈ chartOpen ℐ W a ↔ ∃ q, q ∈ Proj.basicOpen (reesGrading (ℐ.ideal W))
      (reesDegOne (ℐ.ideal W) a.2) ∧ blowUpChart ℐ W q = p :=
  Iff.rfl

/-- The chart given by `a` is the spectrum of the affine blowup algebra `Γ(X, W)[I(W)/a]`. -/
private theorem chartOpen_eq_opensRange (ℐ : X.IdealSheafData) (W : X.affineOpens)
    (a : ℐ.ideal W) : chartOpen ℐ W a = (blowUpAffineChart ℐ W a.2).opensRange := by
  rw [chartOpen, ← opensRange_specAffineBlowupι (ℐ.ideal W) (a : Γ(X, W.1)) a.2,
    ← Scheme.Hom.opensRange_comp]
  rfl

/-- The charts given by the sections over `W` cover the inverse image of `W`. -/
private theorem iSup_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) :
    ⨆ a : ℐ.ideal W, chartOpen ℐ W a = blowUpToBase ℐ ⁻¹ᵁ (W : X.Opens) := by
  rw [← iSup_opensRange_blowUpAffineChart ℐ W]
  exact iSup_congr fun a ↦ chartOpen_eq_opensRange ℐ W a

/-- The charts over `W` lie in the inverse image of `W`. -/
private theorem chartOpen_le_preimage (ℐ : X.IdealSheafData) (W : X.affineOpens)
    (a : ℐ.ideal W) : chartOpen ℐ W a ≤ blowUpToBase ℐ ⁻¹ᵁ (W : X.Opens) :=
  (iSup_chartOpen ℐ W) ▸ le_iSup (fun a : ℐ.ideal W ↦ chartOpen ℐ W a) a

/-- Every point over `W` lies in a chart over `W`. -/
private theorem exists_mem_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) {p : blowUp ℐ}
    (hp : blowUpToBase ℐ p ∈ (W : X.Opens)) : ∃ a : ℐ.ideal W, p ∈ chartOpen ℐ W a := by
  have hmem : p ∈ ⨆ a : ℐ.ideal W, chartOpen ℐ W a := by
    rw [iSup_chartOpen]; exact hp
  exact Opens.mem_iSup.mp hmem

/-- The chart given by `a + b` lies in the union of those given by `a` and `b`. -/
private theorem chartOpen_add_le (ℐ : X.IdealSheafData) (W : X.affineOpens)
    (a b : ℐ.ideal W) :
    chartOpen ℐ W (a + b) ≤ chartOpen ℐ W a ⊔ chartOpen ℐ W b := by
  intro p hp
  obtain ⟨q, hq, hqp⟩ := (mem_chartOpen ℐ W (a + b) p).mp hp
  rw [reesDegOne_add] at hq
  rcases projBasicOpen_add_le_sup _ _ _ hq with h | h
  · exact Or.inl ((mem_chartOpen ℐ W a p).mpr ⟨q, h, hqp⟩)
  · exact Or.inr ((mem_chartOpen ℐ W b p).mpr ⟨q, h, hqp⟩)

/-- If `a * b` is nilpotent, then the charts given by `a` and `b` are disjoint. -/
private theorem disjoint_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) (a b : ℐ.ideal W)
    (hab : IsNilpotent ((a : Γ(X, W.1)) * b)) :
    Disjoint (chartOpen ℐ W a) (chartOpen ℐ W b) := by
  refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun p hpa hpb ↦ ?_)
  obtain ⟨q, hq, hqp⟩ := (mem_chartOpen ℐ W a p).mp hpa
  obtain ⟨r, hr, hrp⟩ := (mem_chartOpen ℐ W b p).mp hpb
  obtain rfl : q = r :=
    (blowUpChart ℐ W).isOpenEmbedding.injective (hqp.trans hrp.symm)
  have hbot := projBasicOpen_eq_bot_of_isNilpotent (reesGrading (ℐ.ideal W))
    (isNilpotent_reesDegOne_mul (ℐ.ideal W) a b hab)
  have hmem : q ∈ Proj.basicOpen (reesGrading (ℐ.ideal W))
      (reesDegOne (ℐ.ideal W) a.2 * reesDegOne (ℐ.ideal W) b.2) := by
    rw [Proj.basicOpen_mul]; exact ⟨hq, hr⟩
  rw [hbot] at hmem
  exact hmem

/-! ### Comparing charts over different affine opens -/

/-- The chart over a smaller affine open factors through the chart over the larger one. -/
private theorem blowUpChart_transition (ℐ : X.IdealSheafData) {T W : X.affineOpens} (h : T ≤ W) :
    Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) ≫ blowUpChart ℐ W = blowUpChart ℐ T :=
  colimit.w (reesData ℐ).gluingData.functor (homOfLE h)

/-- A point over `T ≤ W` in the chart given by `a` lies in the chart given by the restriction of `a`
to `T`. -/
private theorem mem_chartOpen_of_le (ℐ : X.IdealSheafData) {T W : X.affineOpens} (h : T ≤ W)
    (a : ℐ.ideal W) {p : blowUp ℐ} (hp : p ∈ chartOpen ℐ W a)
    (hT : blowUpToBase ℐ p ∈ (T : X.Opens)) :
    p ∈ chartOpen ℐ T ⟨(sheafRestrict h).hom (a : Γ(X, W.1)), sheafRestrict_mem_ideal ℐ h a⟩ := by
  obtain ⟨q, hq, hqp⟩ := (mem_chartOpen ℐ W a p).mp hp
  have hpre : p ∈ (blowUpChart ℐ T).opensRange := by
    rw [← blowUpToBase_preimage_coe]; exact hT
  obtain ⟨r, hrp⟩ := hpre
  have hfac : blowUpChart ℐ W (Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) r)
      = blowUpChart ℐ T r :=
    congrArg (fun f : Proj (reesGrading (ℐ.ideal T)) ⟶ blowUp ℐ ↦ f.base r)
      (blowUpChart_transition ℐ h)
  obtain rfl : Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) r = q :=
    (blowUpChart ℐ W).isOpenEmbedding.injective (hfac.trans (hrp.trans hqp.symm))
  refine (mem_chartOpen ℐ T _ p).mpr ⟨r, ?_, hrp⟩
  have hmem : r ∈ Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) ⁻¹ᵁ
      Proj.basicOpen (reesGrading (ℐ.ideal W)) (reesDegOne (ℐ.ideal W) a.2) := hq
  rwa [Proj.map_preimage_basicOpen, reesRestrict_reesDegOne] at hmem

/-! ### The two halves of the blowup -/

/-- The union of the charts of the blowup in `K` given by the sections of an ideal sheaf `I ≤ K`. -/
private def chartsFromIdeal (I K : X.IdealSheafData) (hIK : I ≤ K) : (blowUp K).Opens :=
  ⨆ W : X.affineOpens, ⨆ a : I.ideal W, chartOpen K W ⟨a, le_def.mp hIK W a.2⟩

/-- The chart given by a section of `I` lies in `chartsFromIdeal`. -/
private theorem chartOpen_le_chartsFromIdeal (I K : X.IdealSheafData) (hIK : I ≤ K)
    (W : X.affineOpens) (a : I.ideal W) :
    chartOpen K W ⟨(a : Γ(X, W.1)), le_def.mp hIK W a.2⟩ ≤ chartsFromIdeal I K hIK :=
  le_iSup_of_le W (le_iSup_of_le a le_rfl)

/-- The charts given by `I` and by `J` cover the blowup in `I + J`. -/
private theorem chartsFromIdeal_sup (I J : X.IdealSheafData) :
    chartsFromIdeal I (I ⊔ J) le_sup_left ⊔ chartsFromIdeal J (I ⊔ J) le_sup_right = ⊤ := by
  refine top_le_iff.mp fun p _ ↦ ?_
  obtain ⟨W, hW, hpW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (Opens.mem_top (blowUpToBase (I ⊔ J) p))
  obtain ⟨c, hc⟩ := exists_mem_chartOpen (I ⊔ J) ⟨W, hW⟩ hpW
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp c.2
  have hc' : c = ⟨a, (le_sup_left : I ≤ I ⊔ J) ⟨W, hW⟩ ha⟩
      + ⟨b, (le_sup_right : J ≤ I ⊔ J) ⟨W, hW⟩ hb⟩ := Subtype.ext hab.symm
  rw [hc'] at hc
  rcases chartOpen_add_le (I ⊔ J) ⟨W, hW⟩ _ _ hc with h | h
  · exact Or.inl (chartOpen_le_chartsFromIdeal I (I ⊔ J) le_sup_left ⟨W, hW⟩ ⟨a, ha⟩ h)
  · exact Or.inr (chartOpen_le_chartsFromIdeal J (I ⊔ J) le_sup_right ⟨W, hW⟩ ⟨b, hb⟩ h)

/-- If `I * J` lies in the nilradical, then the charts given by `I` and by `J` are disjoint. -/
private theorem disjoint_chartsFromIdeal (I J K : X.IdealSheafData) (hIK : I ≤ K) (hJK : J ≤ K)
    (hIJ : I * J ≤ X.nilradical) :
    Disjoint (chartsFromIdeal I K hIK) (chartsFromIdeal J K hJK) := by
  rw [chartsFromIdeal, chartsFromIdeal]
  simp only [iSup_disjoint_iff, disjoint_iSup_iff]
  intro Z b W a
  refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun p hpW hpZ ↦ ?_)
  have hW := chartOpen_le_preimage K W ⟨a, le_def.mp hIK W a.2⟩ hpW
  have hZ := chartOpen_le_preimage K Z ⟨b, le_def.mp hJK Z b.2⟩ hpZ
  obtain ⟨T, hT, hpT, hTWZ⟩ :=
    exists_isAffineOpen_mem_and_subset (U := W.1 ⊓ Z.1) ⟨hW, hZ⟩
  have hTsub : T ≤ W.1 ⊓ Z.1 := hTWZ
  have hTW : (⟨T, hT⟩ : X.affineOpens) ≤ W := hTsub.trans inf_le_left
  have hTZ : (⟨T, hT⟩ : X.affineOpens) ≤ Z := hTsub.trans inf_le_right
  have haT := mem_chartOpen_of_le K hTW ⟨a, le_def.mp hIK W a.2⟩ hpW hpT
  have hbT := mem_chartOpen_of_le K hTZ ⟨b, le_def.mp hJK Z b.2⟩ hpZ hpT
  have hnil : IsNilpotent
      ((sheafRestrict hTW).hom (a : Γ(X, W.1)) * (sheafRestrict hTZ).hom (b : Γ(X, Z.1))) :=
    mem_nilradical.mp (hIJ ⟨T, hT⟩ (Ideal.mul_mem_mul (sheafRestrict_mem_ideal I hTW ⟨a, a.2⟩)
      (sheafRestrict_mem_ideal J hTZ ⟨b, b.2⟩)))
  exact Set.disjoint_left.mp
    (Opens.coe_disjoint.mpr (disjoint_chartOpen K ⟨T, hT⟩ _ _ hnil)) haT hbT

/-- If `U` does not meet the support of `I`, then its inverse image lies in the charts given by `I`.
-/
private theorem preimage_le_chartsFromIdeal (I K : X.IdealSheafData) (hIK : I ≤ K) (U : X.Opens)
    (hU : Disjoint (U : Set X) (I.support : Set X)) :
    blowUpToBase K ⁻¹ᵁ U ≤ chartsFromIdeal I K hIK := by
  intro p hp
  obtain ⟨W, hW, hpW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := U) hp
  have htop := AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support I
    ⟨W, hW⟩ (hU.mono_left hWU)
  obtain ⟨a, ha⟩ := exists_mem_chartOpen K ⟨W, hW⟩ hpW
  exact chartOpen_le_chartsFromIdeal I K hIK ⟨W, hW⟩ ⟨a, htop ▸ Submodule.mem_top⟩ ha

/-- If the supports of `I` and `J` are the complements of disjoint opens, then `I * J` lies in the
nilradical. -/
private theorem mul_le_nilradical_of_support_eq_compl {U V : X.Opens} {I J : X.IdealSheafData}
    (hI : ((I.support : Closeds X) : Set X) = (U : Set X)ᶜ)
    (hJ : ((J.support : Closeds X) : Set X) = (V : Set X)ᶜ) (hUV : Disjoint U V) :
    I * J ≤ X.nilradical := by
  have htop : (⊤ : Closeds X) ≤ (I * J).support := by
    rw [support_mul, ← SetLike.coe_subset_coe, Closeds.coe_sup, hI, hJ, ← Set.compl_inter,
      Set.disjoint_iff_inter_eq_empty.mp (Opens.coe_disjoint.mpr hUV), Set.compl_empty]
    exact Set.subset_univ _
  simpa using le_support_iff_le_vanishingIdeal.mp htop

/-! ### Separating two disjoint quasi-compact opens -/

/-- Let `U` and `V` be disjoint quasi-compact opens of a quasi-compact and quasi-separated scheme
`X`. There are a `U ∪ V`-admissible blowup `b` and disjoint opens `U₁` and `U₂` that cover its
source, with `b⁻¹ U ≤ U₁` and `b⁻¹ V ≤ U₂`. -/
@[stacks 080P]
theorem exists_admissibleBlowup_disjoint_open_cover
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (U V : X.Opens) (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X)) (hUV : Disjoint U V) :
    ∃ (X' : Scheme.{u}) (b : X' ⟶ X) (U₁ U₂ : X'.Opens),
      IsAdmissibleBlowup (U ⊔ V) b ∧
        Disjoint U₁ U₂ ∧ U₁ ⊔ U₂ = ⊤ ∧
          b ⁻¹ᵁ U ≤ U₁ ∧ b ⁻¹ᵁ V ≤ U₂ := by
  obtain ⟨I, hIft, hIsupp⟩ := AlgebraicGeometry.exists_isFiniteType_support_eq_compl X U hU
  obtain ⟨J, hJft, hJsupp⟩ := AlgebraicGeometry.exists_isFiniteType_support_eq_compl X V hV
  have hIJnil : I * J ≤ X.nilradical :=
    mul_le_nilradical_of_support_eq_compl hIsupp hJsupp hUV
  have hsuppK : (((I ⊔ J).support : Closeds X) : Set X) = ((U ⊔ V : X.Opens) : Set X)ᶜ := by
    rw [support_sup, Closeds.coe_inf, hIsupp, hJsupp, ← Set.compl_union, Opens.coe_sup]
  refine ⟨blowUp (I ⊔ J), blowUpToBase (I ⊔ J), chartsFromIdeal I (I ⊔ J) le_sup_left,
    chartsFromIdeal J (I ⊔ J) le_sup_right,
    isAdmissibleBlowup_blowUpToBase
      ((finitePresentation_subschemeι_iff_isFiniteType _).mpr (hIft.sup hJft))
      (by rw [hsuppK]; exact disjoint_compl_right),
    disjoint_chartsFromIdeal I J (I ⊔ J) le_sup_left le_sup_right hIJnil,
    chartsFromIdeal_sup I J, ?_, ?_⟩
  · exact preimage_le_chartsFromIdeal I (I ⊔ J) le_sup_left U
      (by rw [hIsupp]; exact disjoint_compl_right)
  · exact preimage_le_chartsFromIdeal J (I ⊔ J) le_sup_right V
      (by rw [hJsupp]; exact disjoint_compl_right)

end DCAG.Blowup

end

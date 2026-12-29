/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleSeparation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafOfOpen
public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.AffineChart
public import SchemeTheory.Divisors.ReesRestrictDegOne
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf

/-!
# Separating two disjoint quasi-compact opens by a blowup

Let `X` be a quasi-compact and quasi-separated scheme and let `U, V ⊆ X` be disjoint
quasi-compact open subschemes. There is a `U ∪ V`-admissible blowup `b : X' ⟶ X` whose source
splits as a disjoint union of two open subschemes `X' = X'₁ ⨿ X'₂` with `b⁻¹(U) ⊆ X'₁` and
`b⁻¹(V) ⊆ X'₂`.

The construction follows the source. Choose quasi-coherent sheaves of ideals `ℐ`, `𝒥` of finite
type with `X ∖ U = V(ℐ)` and `X ∖ V = V(𝒥)`. Since `U` and `V` are disjoint, `V(ℐ𝒥) = X` as a
set, so `ℐ𝒥` is contained in the nilradical. Blow up in `ℐ + 𝒥`: this is `U ∪ V`-admissible,
because `V(ℐ + 𝒥) = X ∖ (U ∪ V)`. Over an affine open `W` the blowup is covered by the spectra of
the affine blowup algebras `Γ(X, W)[(ℐ + 𝒥)(W)/c]`, `c ∈ (ℐ + 𝒥)(W)`
(`DCAG.Blowup.iSup_opensRange_blowUpAffineChart`, Stacks tag 0804), and it suffices to take the
charts with `c ∈ ℐ(W)` and those with `c ∈ 𝒥(W)`: writing `c = a + b` shows the two families
still cover, and for `a ∈ ℐ(W)`, `b ∈ 𝒥(W)` the two charts are disjoint, because `a⁽¹⁾b⁽¹⁾` is a
nilpotent element of the Rees algebra and so cuts out the empty basic open of its `Proj`.

Comparing charts over two *different* affine opens is done by restricting both to a common affine
open inside the intersection, along the transition morphism of the relative `Proj` the blowup is
glued from.

## Main results

* `DCAG.Blowup.exists_admissibleBlowup_disjoint_open_cover`: **Tag 080P**, the separation
  statement above.

## Implementation notes

"`X'` is the disjoint union of `X'₁` and `X'₂`" is recorded as two disjoint opens of `X'` whose
supremum is `⊤`, rather than as an isomorphism with a coproduct: an open subscheme of `X'` *is*
the data of an open of `X'`, and the two conditions say exactly that the two open subschemes are
disjoint and jointly cover.

The half of Stacks tag 01PH that the proof consumes — a quasi-compact open of a quasi-compact and
quasi-separated scheme is the complement of the support of a quasi-coherent sheaf of ideals of
finite type — is not available in the library, so it is proved here as
`AlgebraicGeometry.exists_isFiniteType_support_eq_compl`: the vanishing ideal of the complement is
everything on the affine opens inside the open, and `DCAG.IdealSheaf.exists_fg_le_of_mem`
(Stacks tag 01PF for sheaves of ideals) shrinks it to a finite type subsheaf retaining a unit
section on each member of a finite affine cover of the open.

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

/-- A basic open of `Proj` attached to a sum is covered by the two basic opens of the summands:
if a homogeneous prime contains both summands it contains the sum. -/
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

/-- A nilpotent element cuts out the empty basic open of `Proj`. -/
private theorem projBasicOpen_eq_bot_of_isNilpotent {R : Type*} [CommRing R] {σ : Type*}
    [SetLike σ R] [AddSubgroupClass σ R] (A : ℕ → σ) [GradedRing A] {a : R}
    (ha : IsNilpotent a) : Proj.basicOpen A a = ⊥ := by
  obtain ⟨n, hn⟩ := ha
  rw [← Proj.basicOpen_pow A a (n + 1) n.succ_pos, pow_succ, hn, zero_mul,
    Proj.basicOpen_zero]

/-! ### Degree-one elements of the Rees algebra -/

/-- The degree-one element attached to a sum of two sections of the ideal is the sum of the two
degree-one elements. -/
private theorem reesDegOne_add {R : Type u} [CommRing R] (I : Ideal R) (a b : I) :
    reesDegOne I (a + b).2 = reesDegOne I a.2 + reesDegOne I b.2 :=
  Subtype.ext (by
    change monomial 1 ((a : R) + (b : R)) = monomial 1 (a : R) + monomial 1 (b : R)
    rw [map_add])

/-- If the product of two sections of the ideal is nilpotent, so is the product of the two
degree-one elements of the Rees algebra: that product is the monomial `(ab)·t²`. -/
private theorem isNilpotent_reesDegOne_mul {R : Type u} [CommRing R] (I : Ideal R) (a b : I)
    (hab : IsNilpotent ((a : R) * b)) :
    IsNilpotent (reesDegOne I a.2 * reesDegOne I b.2) := by
  obtain ⟨n, hn⟩ := hab
  refine ⟨n + 1, Subtype.ext ?_⟩
  change (monomial 1 (a : R) * monomial 1 (b : R)) ^ (n + 1) = 0
  rw [monomial_mul_monomial, monomial_pow, pow_succ, hn, zero_mul, map_zero]

/-! ### The affine charts of a blowup, as opens of the blowup -/

variable {X : Scheme.{u}}

/-- The affine chart of the blowup of `X` in `ℐ` attached to an affine open `W` of `X` and a
section `a ∈ ℐ(W)`, as an open of the blowup: the image of the basic open `D₊(a⁽¹⁾)` of
`Proj (Γ(X, W)[ℐ(W)t])` under the chart of the blowup over `W`. By Stacks tag 0804 this is the
spectrum of the affine blowup algebra `Γ(X, W)[ℐ(W)/a]`. -/
private def chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) (a : ℐ.ideal W) :
    (blowUp ℐ).Opens :=
  blowUpChart ℐ W ''ᵁ Proj.basicOpen (reesGrading (ℐ.ideal W)) (reesDegOne (ℐ.ideal W) a.2)

/-- A point of the blowup lies in a chart exactly when it is the image of a point of the
corresponding basic open of `Proj` of the Rees algebra. -/
private theorem mem_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) (a : ℐ.ideal W)
    (p : blowUp ℐ) :
    p ∈ chartOpen ℐ W a ↔ ∃ q, q ∈ Proj.basicOpen (reesGrading (ℐ.ideal W))
      (reesDegOne (ℐ.ideal W) a.2) ∧ blowUpChart ℐ W q = p :=
  Iff.rfl

/-- The chart attached to `a ∈ ℐ(W)` is the spectrum of the affine blowup algebra
`Γ(X, W)[ℐ(W)/a]`. -/
private theorem chartOpen_eq_opensRange (ℐ : X.IdealSheafData) (W : X.affineOpens)
    (a : ℐ.ideal W) : chartOpen ℐ W a = (blowUpAffineChart ℐ W a.2).opensRange := by
  rw [chartOpen, ← opensRange_specAffineBlowupι (ℐ.ideal W) (a : Γ(X, W.1)) a.2,
    ← Scheme.Hom.opensRange_comp]
  rfl

/-- **Stacks Project, Tag 0804.** The charts attached to the sections of `ℐ(W)` cover the
preimage of `W` in the blowup. -/
private theorem iSup_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) :
    ⨆ a : ℐ.ideal W, chartOpen ℐ W a = blowUpToBase ℐ ⁻¹ᵁ (W : X.Opens) := by
  rw [← iSup_opensRange_blowUpAffineChart ℐ W]
  exact iSup_congr fun a => chartOpen_eq_opensRange ℐ W a

/-- Each chart over `W` lies over `W`. -/
private theorem chartOpen_le_preimage (ℐ : X.IdealSheafData) (W : X.affineOpens)
    (a : ℐ.ideal W) : chartOpen ℐ W a ≤ blowUpToBase ℐ ⁻¹ᵁ (W : X.Opens) :=
  (iSup_chartOpen ℐ W) ▸ le_iSup (fun a : ℐ.ideal W => chartOpen ℐ W a) a

/-- Every point over `W` lies in the chart of some section of `ℐ(W)`. -/
private theorem exists_mem_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) {p : blowUp ℐ}
    (hp : blowUpToBase ℐ p ∈ (W : X.Opens)) : ∃ a : ℐ.ideal W, p ∈ chartOpen ℐ W a := by
  have hmem : p ∈ ⨆ a : ℐ.ideal W, chartOpen ℐ W a := by
    rw [iSup_chartOpen]; exact hp
  exact Opens.mem_iSup.mp hmem

/-- The chart of a sum is covered by the charts of the two summands. -/
private theorem chartOpen_add_le (ℐ : X.IdealSheafData) (W : X.affineOpens)
    (a b : ℐ.ideal W) :
    chartOpen ℐ W (a + b) ≤ chartOpen ℐ W a ⊔ chartOpen ℐ W b := by
  intro p hp
  obtain ⟨q, hq, hqp⟩ := (mem_chartOpen ℐ W (a + b) p).mp hp
  rw [reesDegOne_add] at hq
  rcases projBasicOpen_add_le_sup _ _ _ hq with h | h
  · exact Or.inl ((mem_chartOpen ℐ W a p).mpr ⟨q, h, hqp⟩)
  · exact Or.inr ((mem_chartOpen ℐ W b p).mpr ⟨q, h, hqp⟩)

/-- Two charts over the same affine open are disjoint as soon as the product of the two sections
is nilpotent: the product of the two degree-one elements of the Rees algebra is then nilpotent,
and the basic open it cuts out — the intersection of the two — is empty. -/
private theorem disjoint_chartOpen (ℐ : X.IdealSheafData) (W : X.affineOpens) (a b : ℐ.ideal W)
    (hab : IsNilpotent ((a : Γ(X, W.1)) * b)) :
    Disjoint (chartOpen ℐ W a) (chartOpen ℐ W b) := by
  refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun p hpa hpb => ?_)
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

/-- The chart of the blowup over a smaller affine open factors through the chart over a bigger
one, along the transition morphism of the relative `Proj`. -/
private theorem blowUpChart_transition (ℐ : X.IdealSheafData) {T W : X.affineOpens} (h : T ≤ W) :
    Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) ≫ blowUpChart ℐ W = blowUpChart ℐ T :=
  colimit.w (reesData ℐ).gluingData.functor (homOfLE h)

/-- A point of a chart over `W` which lies over a smaller affine open `T` already lies in the
chart over `T` attached to the restricted section. -/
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
    congrArg (fun f : Proj (reesGrading (ℐ.ideal T)) ⟶ blowUp ℐ => f.base r)
      (blowUpChart_transition ℐ h)
  obtain rfl : Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) r = q :=
    (blowUpChart ℐ W).isOpenEmbedding.injective (hfac.trans (hrp.trans hqp.symm))
  refine (mem_chartOpen ℐ T _ p).mpr ⟨r, ?_, hrp⟩
  have hmem : r ∈ Proj.map (reesRestrict ℐ h) (reesIrrelevant_le ℐ h) ⁻¹ᵁ
      Proj.basicOpen (reesGrading (ℐ.ideal W)) (reesDegOne (ℐ.ideal W) a.2) := hq
  rwa [Proj.map_preimage_basicOpen, reesRestrict_reesDegOne] at hmem

/-! ### The two halves of the blowup -/

/-- The union of all charts of the blowup of `X` in `K` attached to sections of a smaller ideal
sheaf `I ≤ K`. -/
private def chartsFromIdeal (I K : X.IdealSheafData) (hIK : I ≤ K) : (blowUp K).Opens :=
  ⨆ W : X.affineOpens, ⨆ a : I.ideal W, chartOpen K W ⟨a, le_def.mp hIK W a.2⟩

/-- Each chart attached to a section of `I` lies in the union. -/
private theorem chartOpen_le_chartsFromIdeal (I K : X.IdealSheafData) (hIK : I ≤ K)
    (W : X.affineOpens) (a : I.ideal W) :
    chartOpen K W ⟨(a : Γ(X, W.1)), le_def.mp hIK W a.2⟩ ≤ chartsFromIdeal I K hIK :=
  le_iSup_of_le W (le_iSup_of_le a le_rfl)

/-- The charts attached to `I` together with those attached to `J` cover the blowup in `I + J`:
over an affine open every section of `(I + J)(W)` is a sum of a section of `I(W)` and one of
`J(W)`, and the chart of a sum is covered by the charts of the summands. -/
private theorem chartsFromIdeal_sup (I J : X.IdealSheafData) :
    chartsFromIdeal I (I ⊔ J) le_sup_left ⊔ chartsFromIdeal J (I ⊔ J) le_sup_right = ⊤ := by
  refine top_le_iff.mp fun p _ => ?_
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

/-- The charts attached to `I` are disjoint from those attached to `J` as soon as `IJ` is
contained in the nilradical: two such charts both lie over an affine open inside the intersection
of their bases, and there they are disjoint by `DCAG.Blowup.disjoint_chartOpen`. -/
private theorem disjoint_chartsFromIdeal (I J K : X.IdealSheafData) (hIK : I ≤ K) (hJK : J ≤ K)
    (hIJ : I * J ≤ X.nilradical) :
    Disjoint (chartsFromIdeal I K hIK) (chartsFromIdeal J K hJK) := by
  rw [chartsFromIdeal, chartsFromIdeal]
  simp only [iSup_disjoint_iff, disjoint_iSup_iff]
  intro Z b W a
  refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun p hpW hpZ => ?_)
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

/-- The preimage of an open disjoint from the support of `I` is covered by the charts attached to
`I`: on an affine open inside it `I` is everything, so every section of `K` there is a section of
`I`. -/
private theorem preimage_le_chartsFromIdeal (I K : X.IdealSheafData) (hIK : I ≤ K) (U : X.Opens)
    (hU : Disjoint (U : Set X) (I.support : Set X)) :
    blowUpToBase K ⁻¹ᵁ U ≤ chartsFromIdeal I K hIK := by
  intro p hp
  obtain ⟨W, hW, hpW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := U) hp
  have htop := AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support I
    ⟨W, hW⟩ (hU.mono_left hWU)
  obtain ⟨a, ha⟩ := exists_mem_chartOpen K ⟨W, hW⟩ hpW
  exact chartOpen_le_chartsFromIdeal I K hIK ⟨W, hW⟩ ⟨a, htop ▸ Submodule.mem_top⟩ ha

/-! ### Cutting out a quasi-compact open by an ideal sheaf of finite type -/

/-- If the supports of two ideal sheaves are the complements of disjoint opens, their product is
contained in the nilradical. -/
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

/-- **Stacks Project, Tag 080P.** Let `X` be a quasi-compact and quasi-separated scheme and let
`U, V` be disjoint quasi-compact open subschemes of `X`. Then there is a `U ∪ V`-admissible
blowup `b : X' ⟶ X` such that `X'` is the disjoint union of two open subschemes `X' = X'₁ ⨿ X'₂`
with `b⁻¹(U) ⊆ X'₁` and `b⁻¹(V) ⊆ X'₂`. -/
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

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleDominating.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.IdealPowerHomColimit.Restriction
public import SchemeTheory.Divisors.Admissible
public import SchemeTheory.Divisors.Transform.FlatBaseChange
public import SchemeTheory.Divisors.Transform.Product
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf

/-!
# An admissible blowup that dominates finitely many others

Let `U` be an open of a scheme `X`. For finitely many `U`-admissible blowups `f i : Y i ⟶ X` there
is a `U`-admissible blowup that factors through each `f i` by an `(f i)⁻¹ U`-admissible blowup. Its
center is the product of the centers.

The library has two constructions of the blowup: `DCAG.Blowup.blowUp`, glued from the `Proj` of the
Rees algebras over the affine opens, and `AlgebraicGeometry.blowUp`, the relative `Proj` of the Rees
algebra. Both have the universal property, so they are isomorphic.

## Main definitions

* `DCAG.Blowup.blowUpIso`: the isomorphism of the two blowups.

## Main results

* `DCAG.Blowup.isTerminal_blowUp_reesData`: the universal property of `DCAG.Blowup.blowUp`.
* `DCAG.Blowup.isAdmissibleBlowup_iff`: admissible blowups in terms of `AlgebraicGeometry.blowUp`.
* `DCAG.Blowup.exists_admissibleBlowup_dominating`

## Implementation notes

The suffix `reesData` marks statements on `DCAG.Blowup.blowUp` whose counterpart for
`AlgebraicGeometry.blowUp` has the name without it.

## References

* [Stacks Project, Tag 080N](https://stacks.math.columbia.edu/tag/080N)
* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Polynomial

universe u

namespace DCAG.Blowup

/-! ### The exceptional divisor is an effective Cartier divisor -/

/-- The exceptional divisor of a blowup is an effective Cartier divisor. -/
@[ega "IV 19.4.1", sga "6 XIII 7.1.4" "more general"]
theorem isEffectiveCartierDivisor_exceptionalIdeal_reesData {S : Scheme.{u}}
    (ℐ : S.IdealSheafData) :
    DCAG.Divisors.IsEffectiveCartierDivisor (DCAG.Blowup.exceptionalIdeal ℐ) := by
  refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x ↦ ?_
  obtain ⟨U, hU⟩ := DCAG.Divisors.exists_affineOpens_mem ((DCAG.Blowup.blowUpToBase ℐ).base x)
  have hmem : x ∈ DCAG.Blowup.blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens) := hU
  rw [← iSup_opensRange_blowUpAffineChart ℐ U, TopologicalSpace.Opens.mem_iSup] at hmem
  obtain ⟨r, hr⟩ := hmem
  obtain ⟨t, ht, hspan⟩ := exists_span_eq_ideal_exceptionalIdeal_blowUpAffineChart ℐ U r.2
  refine ⟨_, (isAffineOpen_top _).image_of_isOpenImmersion _, ?_, t,
    isRegular_iff_mem_nonZeroDivisors.mpr ht, hspan⟩
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact hr

/-! ### The blowup is an isomorphism outside its center -/

section Ring

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- If `1` lies in `I`, then the degree-one element given by `r` is `r` times the one given by `1`.
-/
theorem reesDegOne_eq_mul {r : R} (hr : r ∈ I) (h1 : (1 : R) ∈ I) :
    reesDegOne I hr = algebraMap R (reesAlgebra I) r * reesDegOne I h1 := by
  apply Subtype.ext
  change monomial 1 r = (algebraMap R R[X] r) * monomial 1 1
  rw [Polynomial.algebraMap_eq, C_mul_monomial, mul_one]

/-- If `1` lies in `I`, then the basic open of the degree-one element given by `1` is `Proj` of the
Rees algebra. -/
theorem basicOpen_reesDegOne_one_eq_top (h1 : (1 : R) ∈ I) :
    Proj.basicOpen (reesGrading I) (reesDegOne I h1) = ⊤ := by
  rw [eq_top_iff, ← iSup_basicOpen_reesDegOne_eq_top I]
  refine iSup_le fun r x hx ↦ ?_
  rw [Proj.mem_basicOpen] at hx ⊢
  intro hmem
  exact hx (by rw [reesDegOne_eq_mul I r.2 h1]; exact Ideal.mul_mem_left _ _ hmem)

/-- The affine blowup algebra `R[I/1]` is `R`. -/
theorem bijective_algebraMap_affineBlowup_one :
    Function.Bijective (algebraMap R (affineBlowup I (1 : R))) := by
  have hM : Submonoid.powers (1 : R) ≤ nonZeroDivisors R := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    simp
  have hinj : Function.Injective (algebraMap R (Localization.Away (1 : R))) :=
    IsLocalization.injective _ hM
  have hval : ∀ x : R, ((algebraMap R (affineBlowup I (1 : R)) x :
      affineBlowup I (1 : R)) : Localization.Away (1 : R)) =
      algebraMap R (Localization.Away (1 : R)) x := fun _ ↦ rfl
  have hle : affineBlowup I (1 : R) ≤ (⊥ : Subalgebra R (Localization.Away (1 : R))) := by
    refine Algebra.adjoin_le ?_
    rintro z ⟨y, -, rfl⟩
    refine Algebra.mem_bot.mpr ⟨y, ?_⟩
    rw [← Localization.mk_one_eq_algebraMap]
    congr 1
  refine ⟨fun p q hpq ↦ hinj ?_, fun z ↦ ?_⟩
  · rw [← hval p, ← hval q, hpq]
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (hle z.2)
    exact ⟨r, Subtype.ext ((hval r).trans hr)⟩

end Ring

variable {S : Scheme.{u}} (ℐ : S.IdealSheafData)

/-- If `1` lies in the ideal of the center over `U`, then the chart given by `1` is the inverse
image of `U`. -/
theorem opensRange_blowUpAffineChart_one (U : S.affineOpens) (h1 : (1 : Γ(S, U.1)) ∈ ℐ.ideal U) :
    (blowUpAffineChart ℐ U h1).opensRange =
      DCAG.Blowup.blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens) := by
  simp only [blowUpAffineChart, Scheme.Hom.opensRange_comp, opensRange_specAffineBlowupι,
    basicOpen_reesDegOne_one_eq_top, Scheme.Hom.image_top_eq_opensRange,
    ← blowUpToBase_preimage_coe]

/-- The blowup is an isomorphism over an affine open on which the center is the unit ideal. -/
theorem isIso_blowUpToBase_restrict_affine_reesData (U : S.affineOpens) (hI : ℐ.ideal U = ⊤) :
    IsIso (DCAG.Blowup.blowUpToBase ℐ ∣_ (U : S.Opens)) := by
  have h1 : (1 : Γ(S, U.1)) ∈ ℐ.ideal U := hI ▸ Submodule.mem_top
  have hset : Set.range (blowUpAffineChart ℐ U h1).base =
      Set.range (DCAG.Blowup.blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens)).ι.base :=
    (congrArg (fun V : (DCAG.Blowup.blowUp ℐ).Opens ↦ (V : Set (DCAG.Blowup.blowUp ℐ)))
      (opensRange_blowUpAffineChart_one ℐ U h1)).trans (Scheme.Opens.range_ι _).symm
  let e := IsOpenImmersion.isoOfRangeEq (blowUpAffineChart ℐ U h1)
    (DCAG.Blowup.blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens)).ι hset
  have hfac : e.hom ≫ (DCAG.Blowup.blowUpToBase ℐ ⁻¹ᵁ (U : S.Opens)).ι
      = blowUpAffineChart ℐ U h1 := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hset
  have : IsIso (CommRingCat.ofHom
      (algebraMap Γ(S, U.1) (affineBlowup (ℐ.ideal U) (1 : Γ(S, U.1))))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_algebraMap_affineBlowup_one (ℐ.ideal U))
  have key : e.hom ≫ (DCAG.Blowup.blowUpToBase ℐ ∣_ (U : S.Opens))
      = Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U.1)
          (affineBlowup (ℐ.ideal U) (1 : Γ(S, U.1)))))
        ≫ (DCAG.RelativeProj.isAffineOpen U).isoSpec.inv := by
    rw [← cancel_mono (U : S.Opens).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc e.hom, hfac, blowUpAffineChart_blowUpToBase,
      IsAffineOpen.isoSpec_inv_ι]
  have hiso : IsIso (e.hom ≫ (DCAG.Blowup.blowUpToBase ℐ ∣_ (U : S.Opens))) := by
    rw [key]
    infer_instance
  exact IsIso.of_isIso_comp_left e.hom _

/-- The blowup is an isomorphism over every open outside the support of the center. -/
theorem isIso_blowUpToBase_restrict_of_subset_compl_support_reesData (W : S.Opens)
    (hW : (W : Set S) ⊆ (ℐ.support : Set S)ᶜ) :
    IsIso (DCAG.Blowup.blowUpToBase ℐ ∣_ W) := by
  refine AlgebraicGeometry.isIso_morphismRestrict_of_iSup _ W (fun V : W.toScheme.affineOpens ↦ V.1)
    (iSup_affineOpens_eq_top _) fun V ↦ ?_
  have haff : IsAffineOpen (W.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion _
  exact isIso_blowUpToBase_restrict_affine_reesData ℐ ⟨_, haff⟩
    (AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_top_of_disjoint_support ℐ ⟨_, haff⟩
      (Set.subset_compl_iff_disjoint_right.mp
        fun z hz ↦ hW (Scheme.Opens.ι_image_le W V.1 hz)))

/-- The blowup is an isomorphism over the complement of the support of the center. -/
instance isIso_blowUpToBase_restrict_compl_support_reesData :
    IsIso (DCAG.Blowup.blowUpToBase ℐ ∣_ ℐ.support.compl) :=
  isIso_blowUpToBase_restrict_of_subset_compl_support_reesData ℐ _ fun _ hz ↦ hz

/-! ### The universal property -/

/-- The chart of the blowup over an affine open `U` is the blowup of `Spec Γ(S, U)`. -/
theorem chartToOpen_eq_toSpec_comp (U : S.affineOpens) :
    DCAG.RelativeProj.chartToOpen (fun V : S.affineOpens ↦ reesGrading (ℐ.ideal V)) U
        (reesBase ℐ U)
      = toSpec (ℐ.ideal U) ≫ (DCAG.RelativeProj.isAffineOpen U).isoSpec.inv :=
  (Category.assoc (Proj.toSpecZero (reesGrading (ℐ.ideal U))) (Spec.map (reesBase ℐ U))
    (DCAG.RelativeProj.isAffineOpen U).isoSpec.inv).symm

/-- Let `w` be a morphism to an affine open `U` of `S` along which the ideal of the center is
generated by an element that is not a zero divisor. Then `w` lifts to the blowup. -/
theorem exists_hom_blowUp_of_ideal_eq_span_reesData (U : S.affineOpens) {W : Scheme.{u}}
    (w : W ⟶ (U : S.Opens).toScheme) (t : Γ(W, ⊤)) (ht : t ∈ nonZeroDivisors Γ(W, ⊤))
    (hIt : (ℐ.ideal U).map (specHomRingHom
      (w ≫ (DCAG.RelativeProj.isAffineOpen U).isoSpec.hom)) = Ideal.span {t}) :
    ∃ g : W ⟶ DCAG.Blowup.blowUp ℐ,
      g ≫ DCAG.Blowup.blowUpToBase ℐ = w ≫ (U : S.Opens).ι := by
  obtain ⟨c, hc⟩ : ∃ c : W ⟶ Proj (reesGrading (ℐ.ideal U)),
      c ≫ DCAG.RelativeProj.chartToOpen (fun V : S.affineOpens ↦ reesGrading (ℐ.ideal V)) U
        (reesBase ℐ U) = w := by
    obtain ⟨g₀, hg₀⟩ := exists_hom_toSpec (ℐ.ideal U)
      (w ≫ (DCAG.RelativeProj.isAffineOpen U).isoSpec.hom) t hIt ht
    have key : g₀ ≫ toSpec (ℐ.ideal U) ≫
        (DCAG.RelativeProj.isAffineOpen U).isoSpec.inv = w := by
      rw [← Category.assoc, hg₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine ⟨g₀, ?_⟩
    rw [chartToOpen_eq_toSpec_comp]
    exact key
  refine ⟨c ≫ blowUpChart ℐ U, ?_⟩
  calc (c ≫ blowUpChart ℐ U) ≫ DCAG.Blowup.blowUpToBase ℐ
      = c ≫ blowUpChart ℐ U ≫ DCAG.Blowup.blowUpToBase ℐ := Category.assoc _ _ _
    _ = c ≫ DCAG.RelativeProj.chartToOpen (fun V : S.affineOpens ↦ reesGrading (ℐ.ideal V)) U
          (reesBase ℐ U) ≫ (U : S.Opens).ι := by rw [blowUpChart_blowUpToBase]
    _ = (c ≫ DCAG.RelativeProj.chartToOpen
          (fun V : S.affineOpens ↦ reesGrading (ℐ.ideal V)) U (reesBase ℐ U)) ≫
          (U : S.Opens).ι := (Category.assoc _ _ _).symm
    _ = w ≫ (U : S.Opens).ι := by rw [hc]

/-- A morphism to `S` lifts to the blowup if the inverse image of the center is an effective Cartier
divisor. -/
theorem exists_hom_blowUp_of_isEffectiveCartierDivisor_reesData {Y : Scheme.{u}} (f : Y ⟶ S)
    (hcartier : DCAG.Divisors.IsEffectiveCartierDivisor (ℐ.comap f)) :
    ∃ g : Y ⟶ DCAG.Blowup.blowUp ℐ, g ≫ DCAG.Blowup.blowUpToBase ℐ = f := by
  classical
  have hdense : ∀ (Z : Scheme.{u}) (p : Z ⟶ Y), IsOpenImmersion p →
      Scheme.Opens.IsSchemeTheoreticallyDense ((p ≫ f) ⁻¹ᵁ ℐ.support.compl) := by
    intro Z p hp
    have hpre : (p ≫ f) ⁻¹ᵁ ℐ.support.compl = p ⁻¹ᵁ (ℐ.comap f).support.compl := by
      rw [preimage_compl_support ℐ (p ≫ f), Scheme.IdealSheafData.comap_comp,
        ← preimage_compl_support (ℐ.comap f) p]
    rw [hpre]
    exact Scheme.Opens.isSchemeTheoreticallyDense_preimage_of_isOpenImmersion _
      (DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor _
        hcartier) p
  choose U hU using fun y : Y ↦ DCAG.Divisors.exists_affineOpens_mem (f.base y)
  choose V hyV hVU g hg hgen using fun y : Y ↦
    exists_affineOpens_ideal_eq_span_le (ℐ.comap f) hcartier y (f ⁻¹ᵁ (U y : S.Opens)) (hU y)
  refine exists_hom_of_isOpenCover (DCAG.Blowup.blowUpToBase ℐ) f hdense
    (fun y ↦ (V y : Y.Opens)) (TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun z _ ↦
      TopologicalSpace.Opens.mem_iSup.2 ⟨z, hyV z⟩)) fun y ↦ ?_
  obtain ⟨h, hh⟩ := exists_hom_blowUp_of_ideal_eq_span_reesData ℐ (U y)
    (f.resLE (U y : S.Opens) (V y : Y.Opens) (hVU y))
    ((V y : Y.Opens).topIso.inv.hom (g y))
    (mem_nonZeroDivisors_iso (V y : Y.Opens).topIso.symm
      (isRegular_iff_mem_nonZeroDivisors.mp (hg y)))
    (by
      rw [ideal_map_specHomRingHom_resLE ℐ f (U y) (V y) (hVU y), hgen y, Ideal.map_span,
        Set.image_singleton])
  exact ⟨h, by rw [hh, Scheme.Hom.resLE_comp_ι]⟩

/-- The blowup is the final object of the schemes over `S` on which the inverse image of the center
is an effective Cartier divisor. -/
@[ega "IV 19.4.1", sga "6 XIII 7.1.4" "more general"]
theorem isTerminal_blowUp_reesData :
    ∃ h : IsCartierOver ℐ (Over.mk (DCAG.Blowup.blowUpToBase ℐ)),
      Nonempty (IsTerminal (⟨Over.mk (DCAG.Blowup.blowUpToBase ℐ), h⟩ : CartierOver ℐ)) :=
  exists_nonempty_isTerminal ℐ (DCAG.Blowup.blowUpToBase ℐ)
    (isEffectiveCartierDivisor_exceptionalIdeal_reesData ℐ) inferInstance
    (fun _ J hJ ↦
      DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor J hJ)
    fun Y hY ↦ exists_hom_blowUp_of_isEffectiveCartierDivisor_reesData ℐ Y.hom hY

/-! ### Comparison of the two constructions of the blowup -/

/-- The two constructions of the blowup are isomorphic over `S`. -/
def blowUpOverIso : Over.mk (DCAG.Blowup.blowUpToBase ℐ) ≅
    Over.mk (AlgebraicGeometry.blowUpToBase ℐ) :=
  (ObjectProperty.ι (IsCartierOver ℐ)).mapIso
    ((Classical.choice (Classical.choose_spec (isTerminal_blowUp_reesData ℐ))).uniqueUpToIso
      (Classical.choice (Classical.choose_spec (isTerminal_blowUp ℐ))))

/-- `blowUpOverIso` is compatible with the morphisms to `S`. -/
theorem blowUpOverIso_hom_left_comp :
    (blowUpOverIso ℐ).hom.left ≫ AlgebraicGeometry.blowUpToBase ℐ =
      DCAG.Blowup.blowUpToBase ℐ :=
  Over.w (blowUpOverIso ℐ).hom

/-- The two constructions of the blowup are isomorphic. -/
def blowUpIso : DCAG.Blowup.blowUp ℐ ≅ AlgebraicGeometry.blowUp ℐ :=
  (Over.forget S).mapIso (blowUpOverIso ℐ)

/-- `blowUpIso` is an isomorphism over `S`. -/
@[simp]
theorem blowUpIso_hom_comp :
    (blowUpIso ℐ).hom ≫ AlgebraicGeometry.blowUpToBase ℐ = DCAG.Blowup.blowUpToBase ℐ :=
  blowUpOverIso_hom_left_comp ℐ

/-- A morphism is a `U`-admissible blowup if and only if it is `AlgebraicGeometry.blowUp I`, up to
an isomorphism, for a center `I` of finite presentation with support outside `U`. -/
theorem isAdmissibleBlowup_iff {X X' : Scheme.{u}} (U : X.Opens) (f : X' ⟶ X) :
    IsAdmissibleBlowup U f ↔ ∃ I : X.IdealSheafData,
      AlgebraicGeometry.FinitePresentation I.subschemeι ∧
        Disjoint (U : Set X) (I.support : Set X) ∧
          ∃ e : X' ≅ AlgebraicGeometry.blowUp I,
            e.hom ≫ AlgebraicGeometry.blowUpToBase I = f := by
  constructor
  · rintro ⟨I, hfp, hdisj, e, he⟩
    refine ⟨I, hfp, hdisj, e ≪≫ blowUpIso I, ?_⟩
    rw [Iso.trans_hom, Category.assoc, blowUpIso_hom_comp, he]
  · rintro ⟨I, hfp, hdisj, e, he⟩
    refine ⟨I, hfp, hdisj, e ≪≫ (blowUpIso I).symm, ?_⟩
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← blowUpIso_hom_comp I,
      Iso.inv_hom_id_assoc, he]

/-! ### Products of centers -/

/-- A finite product of ideal sheaves of finite type is of finite type. -/
theorem isFiniteType_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (hI : ∀ i, (I i).IsFiniteType) :
    (s.prod I).IsFiniteType := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V
    simpa using Ideal.fg_top Γ(X, V.1)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hI a).mul ih

/-- If the supports of finitely many ideal sheaves lie outside `U`, then so does the support of
their product. -/
theorem disjoint_support_prod {X : Scheme.{u}} (U : X.Opens) {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData)
    (hI : ∀ i ∈ s, Disjoint (U : Set X) ((I i).support : Set X)) :
    Disjoint (U : Set X) ((∏ i ∈ s, I i).support : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    refine Set.disjoint_left.mpr fun x hxU hx ↦ ?_
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul,
      TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact (Set.disjoint_left.mp (hI a (Finset.mem_insert_self ..))) hxU hx
    · exact (Set.disjoint_left.mp (ih fun j hj ↦ hI j (Finset.mem_insert_of_mem hj))) hxU hx

/-! ### The dominating admissible blowup -/

/-- If `K` is the inverse image of `Z` along an isomorphism `e`, then `e` lifts to an isomorphism of
the blowups. -/
theorem exists_iso_blowUp_of_comap_eq {Y Y' : Scheme.{u}} (e : Y' ≅ Y)
    (Z : Y.IdealSheafData) (K : Y'.IdealSheafData) (hK : Z.comap e.hom = K) :
    ∃ g : AlgebraicGeometry.blowUp K ≅ AlgebraicGeometry.blowUp Z,
      g.hom ≫ AlgebraicGeometry.blowUpToBase Z =
        AlgebraicGeometry.blowUpToBase K ≫ e.hom := by
  subst hK
  obtain ⟨g, hg⟩ := AlgebraicGeometry.exists_isPullback_blowUpToBase_comap e.hom Z
  have : IsIso g := hg.isIso_snd_of_isIso
  exact ⟨asIso g, hg.w.symm⟩

/-- Let `f` be the blowup in `I`, up to an isomorphism. The blowup in `I * J` is the composite of
`f` and a morphism `g`. If `J` is of finite presentation with support outside `U`, then `g` is an
`f⁻¹ U`-admissible blowup. -/
theorem exists_isAdmissibleBlowup_comp_eq_blowUpToBase_mul {X Y : Scheme.{u}} (U : X.Opens)
    (f : Y ⟶ X) (I J : X.IdealSheafData)
    (hJ : AlgebraicGeometry.FinitePresentation J.subschemeι)
    (hJU : Disjoint (U : Set X) (J.support : Set X)) (e : Y ≅ AlgebraicGeometry.blowUp I)
    (he : e.hom ≫ AlgebraicGeometry.blowUpToBase I = f) :
    ∃ g : AlgebraicGeometry.blowUp (I * J) ⟶ Y,
      g ≫ f = AlgebraicGeometry.blowUpToBase (I * J) ∧ IsAdmissibleBlowup (f ⁻¹ᵁ U) g := by
  obtain ⟨r, hr⟩ := exists_iso_blowUp_of_comap_eq e
    (J.comap (AlgebraicGeometry.blowUpToBase I)) (J.comap f)
    (by rw [← Scheme.IdealSheafData.comap_comp, he])
  let q := (AlgebraicGeometry.blowUpMulIso I J).symm
  have hq : q.hom.left ≫ AlgebraicGeometry.blowUpToBase
      (J.comap (AlgebraicGeometry.blowUpToBase I)) ≫ AlgebraicGeometry.blowUpToBase I =
        AlgebraicGeometry.blowUpToBase (I * J) := Over.w q.hom
  refine ⟨q.hom.left ≫ r.inv ≫ AlgebraicGeometry.blowUpToBase (J.comap f), ?_,
    (isAdmissibleBlowup_iff _ _).mpr ⟨J.comap f, finitePresentation_comap_subschemeι J f hJ, ?_,
      (Over.forget X).mapIso q ≪≫ r.symm, Category.assoc _ _ _⟩⟩
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (q.hom.left ≫ ·) ?_).trans hq
    calc r.inv ≫ AlgebraicGeometry.blowUpToBase (J.comap f) ≫ f
        = r.inv ≫ (AlgebraicGeometry.blowUpToBase (J.comap f) ≫ e.hom) ≫
            AlgebraicGeometry.blowUpToBase I := by rw [Category.assoc, he]
      _ = _ := by rw [← hr, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [Scheme.IdealSheafData.support_comap]
    exact hJU.preimage f.base

/-- For finitely many `U`-admissible blowups `f i` there is a `U`-admissible blowup that factors
through each `f i` by an `(f i)⁻¹ U`-admissible blowup. -/
@[stacks 080N]
theorem exists_admissibleBlowup_dominating {X : Scheme.{u}} (U : X.Opens)
    {ι : Type*} [Finite ι] (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X)
    (hf : ∀ i, IsAdmissibleBlowup U (f i)) :
    ∃ (X' : Scheme.{u}) (b : X' ⟶ X),
      IsAdmissibleBlowup U b ∧
        ∃ g : ∀ i, X' ⟶ Y i,
          (∀ i, g i ≫ f i = b) ∧
            (∀ i, IsAdmissibleBlowup (f i ⁻¹ᵁ U) (g i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose I hI hIU e he using fun i ↦ (isAdmissibleBlowup_iff U (f i)).mp (hf i)
  have hfp : ∀ s : Finset ι,
      AlgebraicGeometry.FinitePresentation (∏ i ∈ s, I i).subschemeι := fun s ↦
    (finitePresentation_subschemeι_iff_isFiniteType _).mpr (isFiniteType_prod s I fun i ↦
      (finitePresentation_subschemeι_iff_isFiniteType (I i)).mp (hI i))
  have hU : ∀ s : Finset ι, Disjoint (U : Set X) ((∏ i ∈ s, I i).support : Set X) :=
    fun s ↦ disjoint_support_prod U s I fun j _ ↦ hIU j
  have h : ∀ i, ∃ g : AlgebraicGeometry.blowUp (∏ i, I i) ⟶ Y i,
      g ≫ f i = AlgebraicGeometry.blowUpToBase (∏ i, I i) ∧
        IsAdmissibleBlowup (f i ⁻¹ᵁ U) g := fun i ↦ by
    rw [← Finset.mul_prod_erase Finset.univ I (Finset.mem_univ i)]
    exact exists_isAdmissibleBlowup_comp_eq_blowUpToBase_mul U (f i) (I i) _ (hfp _) (hU _)
      (e i) (he i)
  choose g hg hgU using h
  exact ⟨_, AlgebraicGeometry.blowUpToBase (∏ i, I i), (isAdmissibleBlowup_iff U _).mpr
    ⟨_, hfp _, hU _, Iso.refl _, Category.id_comp _⟩, g, hg, hgU⟩

end DCAG.Blowup

end

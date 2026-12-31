/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/DominatedByBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.MoreOnFlatness.Compactification.StrictTransformOpenSubscheme

/-!
# Admissible blowups dominate modifications

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_dominating_of_isCompact`: let `S` be a quasi-compact
  and quasi-separated scheme, `U` a quasi-compact open of `S` and `f : X ⟶ S` proper and an
  isomorphism over `U`. Then some `U`-admissible blowup of `S` factors through `f`.

## References

* [Stacks Project, Tag 080N](https://stacks.math.columbia.edu/tag/080N)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
* [Stacks Project, Tag 081S](https://stacks.math.columbia.edu/tag/081S)
* [Stacks Project, Tag 081T](https://stacks.math.columbia.edu/tag/081T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- Let `f : X ⟶ S` be proper and an isomorphism over `U`.  In every blowup of `S` the inverse image
of `U` is contained in the image of the strict transform of `X`. -/
private theorem preimage_subset_range_strictTransformToBlowUp (f : X ⟶ S) [IsProper f]
    (U : S.Opens) [IsIso (f ∣_ U)] (I : S.IdealSheafData) :
    ((blowUpToBase I ⁻¹ᵁ U : (blowUp I).Opens) : Set (blowUp I)) ⊆
      Set.range (strictTransformToBlowUp f I) := by
  have : IsProper (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι :=
    inferInstance
  have hf (s : S) (hs : s ∈ U) : s ∈ Set.range f := by
    obtain ⟨x, hx⟩ := (f ∣_ U).surjective ⟨s, hs⟩
    refine ⟨(f ⁻¹ᵁ U).ι x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact congrArg U.ι hx
  intro z hz
  by_contra hzr
  obtain ⟨w, hw, hwE⟩ := (dense_compl_support_of_isEffectiveCartierDivisor _
    (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)).inter_open_nonempty _
      ((strictTransformToBlowUp f I).isClosedMap.isClosed_range.isOpen_compl.inter
        (blowUpToBase I ⁻¹ᵁ U).2) ⟨z, hzr, hz⟩
  refine hw.1 (mem_range_strictTransformToBlowUp f I (hf _ hw.2) fun h ↦ hwE ?_)
  change w ∈ (I.comap (blowUpToBase I)).support
  rwa [Scheme.IdealSheafData.support_comap]

/-- Let `S` be quasi-compact and quasi-separated and `U` a quasi-compact open of `S`.  There is a
`U`-admissible blowup that maps to the blowup in a given centre with support outside `U` and in
which the inverse image of `U` is dense. -/
private theorem exists_isAdmissibleBlowup_dense_preimage [CompactSpace S] [QuasiSeparatedSpace S]
    (U : S.Opens) (hU : IsCompact (U : Set S)) (J : S.IdealSheafData)
    (hJ : FinitePresentation J.subschemeι) (hJU : Disjoint (U : Set S) (J.support : Set S)) :
    ∃ (S' : Scheme.{u}) (b : S' ⟶ S), DCAG.Blowup.IsAdmissibleBlowup U b ∧
      Dense ((b ⁻¹ᵁ U : S'.Opens) : Set S') ∧ ∃ c : S' ⟶ blowUp J, c ≫ blowUpToBase J = b := by
  obtain ⟨I, hI, hIU, hIE⟩ := exists_exceptionalIdeal_support_eq_compl U hU
  obtain ⟨S', b, hb, c, hc, hc'⟩ := DCAG.Blowup.exists_admissibleBlowup_dominating U
    (fun i : Bool ↦ blowUp (bif i then I else J)) (fun i ↦ blowUpToBase (bif i then I else J))
    fun i ↦ (DCAG.Blowup.isAdmissibleBlowup_iff U _).mpr
      ⟨_, by cases i <;> assumption, by cases i <;> assumption, Iso.refl _, Category.id_comp _⟩
  refine ⟨S', b, hb, ?_, c false, hc false⟩
  have h := dense_preimage_of_isAdmissibleBlowup _ (c true) (hc' true) (exceptionalIdeal I)
    (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)
    (TopologicalSpace.Opens.ext (compl_eq_comm.mp hIE.symm))
  rwa [← Scheme.Hom.comp_preimage, hc true] at h

/-- Let `S` be quasi-compact and quasi-separated, `U` a quasi-compact open of `S` and `f : X ⟶ S`
proper and an isomorphism over `U`.  Some `U`-admissible blowup of `S` factors through `f`. -/
@[stacks 081T]
theorem exists_isAdmissibleBlowup_dominating_of_isCompact (f : X ⟶ S) [IsProper f]
    [CompactSpace S] [QuasiSeparatedSpace S] (U : S.Opens) [IsIso (f ∣_ U)]
    (hU : IsCompact (U : Set S)) :
    ∃ (S' : Scheme.{u}) (b : S' ⟶ S),
      DCAG.Blowup.IsAdmissibleBlowup U b ∧ ∃ g : S' ⟶ X, g ≫ f = b := by
  obtain ⟨J, hJ, hJU, -, _⟩ := exists_isAdmissibleBlowup_isOpenImmersion_strictTransform f U hU
  obtain ⟨S', b, hb, hbU, c, hc⟩ := exists_isAdmissibleBlowup_dense_preimage U hU J hJ hJU
  have : IsProper (DCAG.StrictTransform.ideal f (blowUpToBase J) (exceptionalIdeal J)).subschemeι :=
    inferInstance
  let j := pullback.snd (strictTransformToBlowUp f J) c
  have hr : ((b ⁻¹ᵁ U : S'.Opens) : Set S') ⊆ Set.range j := fun z hz ↦ by
    rw [Scheme.Pullback.range_snd]
    refine preimage_subset_range_strictTransformToBlowUp f U J ?_
    change blowUpToBase J (c z) ∈ U
    rw [← Scheme.Hom.comp_apply, hc]
    exact hz
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j
    (TopologicalSpace.Opens.ext ((j.isClosedMap.isClosed_range.closure_eq.symm.trans
      (hbU.mono hr).closure_eq)))
  refine ⟨S', b, hb, inv j ≫ pullback.fst (strictTransformToBlowUp f J) c ≫
    (DCAG.StrictTransform.ideal f (blowUpToBase J) (exceptionalIdeal J)).subschemeι ≫
      pullback.fst f (blowUpToBase J), ?_⟩
  have h := pullback.condition (f := strictTransformToBlowUp f J) (g := c)
  rw [strictTransformToBlowUp] at h
  simp only [Category.assoc, pullback.condition (f := f), reassoc_of% h, hc]
  exact IsIso.inv_hom_id_assoc j b

end AlgebraicGeometry

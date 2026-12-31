/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/CompositionScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.Iterated
public import SchemeTheory.Divisors.Transform.InverseImageCentre
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen

/-!
# Iterated strict transforms of a scheme

Let `f : X ⟶ S` be a morphism of schemes. Let `b` be the blowup of `S` in `I`, `c` the blowup of the
result in `J`, and `K` a center on `S` whose blowup is the composite of `b` and `c` and whose
support is `Supp I ∪ b (Supp J)`. The strict transform along `c` of the strict transform of `X`
along `b` is the strict transform of `X` along the blowup in `K`: both are the closure of the part
of the base change outside the exceptional divisors.

## Main definitions

* `DCAG.StrictTransform.schemeToBase`: the morphism from the strict transform of `X` to `S'`.

## Main results

* `DCAG.StrictTransform.exists_scheme_iso_comp`
* `DCAG.StrictTransform.strictTransform_comp_blowUp`

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.StrictTransform

open DCAG.IteratedBaseChange DCAG.SchemeTheoreticImage

variable {X S S₁ S₂ T : Scheme.{u}}

/-- The morphism from the strict transform of `X` along `b : S₁ ⟶ S` to `S₁`. -/
@[sga "7 X 2.4" "more general"]
abbrev schemeToBase (f : X ⟶ S) (b : S₁ ⟶ S) (E : S₁.IdealSheafData) :
    scheme f b E ⟶ S₁ :=
  (ideal f b E).subschemeι ≫ pullback.snd f b

/-- A morphism whose image lies in an open factors through the open. -/
private theorem exists_comp_ι_eq_of_forall_mem {Y Z : Scheme.{u}} (U : Z.Opens) (φ : Y ⟶ Z)
    (h : ∀ y, φ y ∈ U) : ∃ l : Y ⟶ U.toScheme, l ≫ U.ι = φ :=
  ⟨IsOpenImmersion.lift U.ι φ (by simpa [Set.range_subset_iff] using h),
    IsOpenImmersion.lift_fac _ _ _⟩

/-- If the inverse image of the support of `E''` is the union of those of `E` and `E'`, then the
complement of the former is the intersection of the complements. -/
theorem iso_preimage_exceptionalComplement (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁)
    (d : T ⟶ S) (e : Over.mk (c ≫ b) ≅ Over.mk d) (E : S₁.IdealSheafData)
    (E' : S₂.IdealSheafData) (E'' : T.IdealSheafData)
    (hZ : (DCAG.IteratedBaseChange.iso f b c d e).hom.base ⁻¹' exceptionalPreimage f d E'' =
      (pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
        exceptionalPreimage (pullback.snd f b) c E') :
    (DCAG.IteratedBaseChange.iso f b c d e).hom ⁻¹ᵁ exceptionalComplement f d E'' =
      (pullback.fst (pullback.snd f b) c ⁻¹ᵁ exceptionalComplement f b E) ⊓
        exceptionalComplement (pullback.snd f b) c E' := by
  exact Opens.ext (Set.ext fun x ↦ (not_congr (Set.ext_iff.mp hZ x)).trans not_or)

section Lift

variable (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁) (E : S₁.IdealSheafData) (E' : S₂.IdealSheafData)

/-- The morphism from the base change along `c` of the strict transform of `X` to the iterated base
change of `X`. -/
private abbrev stSourceMap :
    baseChange (schemeToBase f b E) c ⟶ baseChange (pullback.snd f b) c :=
  sourceMap (ideal f b E).subschemeι (pullback.snd f b) c

/-- The part of the base change along `c` of the strict transform of `X` that lies outside both
exceptional divisors. -/
private abbrev outsideBoth :
    ((exceptionalComplement (schemeToBase f b E) c E').toScheme).Opens :=
  ((exceptionalComplement (schemeToBase f b E) c E').ι ≫ pullback.fst (schemeToBase f b E) c) ⁻¹ᵁ
    ((ideal f b E).subschemeι ⁻¹ᵁ exceptionalComplement f b E)

/-- A morphism to the iterated base change of `X` whose image lies outside the first exceptional
divisor lifts to the base change of the strict transform. -/
private lemma exists_comp_stSourceMap_eq
    {Y : Scheme.{u}} (φ : Y ⟶ baseChange (pullback.snd f b) c)
    (hφ : ∀ y, pullback.fst (pullback.snd f b) c (φ y) ∈ exceptionalComplement f b E) :
    ∃ l : Y ⟶ baseChange (schemeToBase f b E) c, l ≫ stSourceMap f b c E = φ := by
  have hker : (ideal f b E).subschemeι.ker ≤ (φ ≫ pullback.fst (pullback.snd f b) c).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ideal_eq_ker_ι]
    refine ker_ι_le_ker_of_range_le _ _ ?_
    rintro _ ⟨y, rfl⟩
    exact hφ y
  let a := IsClosedImmersion.lift (ideal f b E).subschemeι _ hker
  have ha : a ≫ (ideal f b E).subschemeι = φ ≫ pullback.fst (pullback.snd f b) c :=
    IsClosedImmersion.lift_fac _ _ _
  have hcomm : a ≫ schemeToBase f b E = (φ ≫ pullback.snd (pullback.snd f b) c) ≫ c := by
    rw [← Category.assoc, ha, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨pullback.lift a (φ ≫ pullback.snd (pullback.snd f b) c) hcomm, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, sourceMap_fst, ← Category.assoc, pullback.lift_fst, ha]
  · rw [Category.assoc, sourceMap_snd, pullback.lift_snd]

/-- A morphism whose image lies outside both exceptional divisors factors through `outsideBoth`. -/
private lemma exists_comp_outsideBoth_ι_eq {Y : Scheme.{u}}
    (l : Y ⟶ baseChange (schemeToBase f b E) c)
    (hl : ∀ y, (l ≫ stSourceMap f b c E) y ∈
      (pullback.fst (pullback.snd f b) c ⁻¹ᵁ exceptionalComplement f b E) ⊓
        exceptionalComplement (pullback.snd f b) c E') :
    ∃ w : Y ⟶ (outsideBoth f b c E E').toScheme, w ≫ (outsideBoth f b c E E').ι ≫
      (exceptionalComplement (schemeToBase f b E) c E').ι = l := by
  have hsnd : l ≫ pullback.snd (schemeToBase f b E) c =
      (l ≫ stSourceMap f b c E) ≫ pullback.snd (pullback.snd f b) c := by
    rw [Category.assoc, sourceMap_snd]
  obtain ⟨w₁, hw₁⟩ := exists_comp_ι_eq_of_forall_mem
    (exceptionalComplement (schemeToBase f b E) c E') l fun y ↦ by
      change (l ≫ pullback.snd (schemeToBase f b E) c) y ∈ (E'.support.compl : Set S₂)
      rw [hsnd]
      exact (hl y).2
  have hfst : ((w₁ ≫ (exceptionalComplement (schemeToBase f b E) c E').ι) ≫
      pullback.fst (schemeToBase f b E) c) ≫ (ideal f b E).subschemeι =
        (l ≫ stSourceMap f b c E) ≫ pullback.fst (pullback.snd f b) c := by
    rw [hw₁, Category.assoc, Category.assoc, sourceMap_fst]
  obtain ⟨w, hw⟩ := exists_comp_ι_eq_of_forall_mem (outsideBoth f b c E E') w₁ fun y ↦ by
    change (((w₁ ≫ (exceptionalComplement (schemeToBase f b E) c E').ι) ≫
      pullback.fst (schemeToBase f b E) c) ≫ (ideal f b E).subschemeι) y ∈
        (exceptionalComplement f b E : Set (baseChange f b))
    rw [hfst]
    exact (hl y).1
  exact ⟨w, by rw [← Category.assoc, hw, hw₁]⟩

/-- The image of `outsideBoth` lies outside both exceptional divisors. -/
private lemma outsideBoth_ι_comp_mem (x : (outsideBoth f b c E E').toScheme) :
    ((outsideBoth f b c E E').ι ≫ (exceptionalComplement (schemeToBase f b E) c E').ι ≫
      stSourceMap f b c E) x ∈
        (pullback.fst (pullback.snd f b) c ⁻¹ᵁ exceptionalComplement f b E) ⊓
          exceptionalComplement (pullback.snd f b) c E' := by
  constructor
  · change (((outsideBoth f b c E E').ι ≫ (exceptionalComplement (schemeToBase f b E) c E').ι ≫
      stSourceMap f b c E) ≫ pullback.fst (pullback.snd f b) c) x ∈
        (exceptionalComplement f b E : Set (baseChange f b))
    rw [Category.assoc, Category.assoc, sourceMap_fst]
    exact x.2
  · change (((outsideBoth f b c E E').ι ≫ (exceptionalComplement (schemeToBase f b E) c E').ι ≫
      stSourceMap f b c E) ≫ pullback.snd (pullback.snd f b) c) x ∈
        (E'.support.compl : Set S₂)
    rw [Category.assoc, Category.assoc, sourceMap_snd]
    exact ((outsideBoth f b c E E').ι x).2

end Lift

/-- Let `d` be the composite of `b` and `c`, and let the inverse image of the support of `E''` be
the union of those of `E` and `E'`. If the projection of the second base change to the first strict
transform is an open immersion outside the support of `E'`, then the strict transform along `c` of
the strict transform of `X` along `b` is its strict transform along `d`. -/
theorem exists_scheme_iso_comp (f : X ⟶ S) (b : S₁ ⟶ S) (c : S₂ ⟶ S₁) (d : T ⟶ S)
    (e : Over.mk (c ≫ b) ≅ Over.mk d) (E : S₁.IdealSheafData) (E' : S₂.IdealSheafData)
    (E'' : T.IdealSheafData)
    [QuasiCompact (exceptionalComplement f b E).ι]
    [QuasiCompact (exceptionalComplement (schemeToBase f b E) c E').ι]
    (hZ : (DCAG.IteratedBaseChange.iso f b c d e).hom.base ⁻¹' exceptionalPreimage f d E'' =
      (pullback.fst (pullback.snd f b) c).base ⁻¹' exceptionalPreimage f b E ∪
        exceptionalPreimage (pullback.snd f b) c E')
    (hOI : IsOpenImmersion ((exceptionalComplement (schemeToBase f b E) c E').ι ≫
      pullback.fst (schemeToBase f b E) c)) :
    ∃ g : scheme (schemeToBase f b E) c E' ≅ scheme f d E'',
      g.hom ≫ (ideal f d E'').subschemeι =
        (ideal (schemeToBase f b E) c E').subschemeι ≫
          sourceMap (ideal f b E).subschemeι (pullback.snd f b) c ≫
            (DCAG.IteratedBaseChange.iso f b c d e).hom := by
  have hW := iso_preimage_exceptionalComplement f b c d e E E' E'' hZ
  obtain ⟨l, hl⟩ := exists_comp_stSourceMap_eq f b c E
    ((DCAG.IteratedBaseChange.iso f b c d e).hom ⁻¹ᵁ exceptionalComplement f d E'').ι
    fun x ↦ (hW.le x.2).1
  obtain ⟨w, hw⟩ := exists_comp_outsideBoth_ι_eq f b c E E' l fun x ↦ by
    rw [hl]
    exact hW.le x.2
  obtain ⟨v, hv⟩ := exists_comp_ι_eq_of_forall_mem
    ((DCAG.IteratedBaseChange.iso f b c d e).hom ⁻¹ᵁ exceptionalComplement f d E'') _
    fun x ↦ hW.ge (outsideBoth_ι_comp_mem f b c E E' x)
  have h₁ := isSchemeTheoreticallyDominant_toSubscheme
    (ideal (schemeToBase f b E) c E') (exceptionalComplement (schemeToBase f b E) c E')
    (ideal_eq_ker_ι (schemeToBase f b E) c E')
  have h₂ := isSchemeTheoreticallyDominant_of_dense _
    (Scheme.Opens.isSchemeTheoreticallyDense_preimage_of_isOpenImmersion
      ((ideal f b E).subschemeι ⁻¹ᵁ exceptionalComplement f b E)
      (isSchemeTheoreticallyDense_preimage_subschemeι (ideal f b E)
        (exceptionalComplement f b E) (ideal_eq_ker_ι f b E))
      ((exceptionalComplement (schemeToBase f b E) c E').ι ≫
        pullback.fst (schemeToBase f b E) c))
  exact exists_iso_of_isSchemeTheoreticallyDense _ _ _ _ _ _ _
    (toSubscheme_subschemeι (ideal (schemeToBase f b E) c E')
      (exceptionalComplement (schemeToBase f b E) c E')
      (ideal_eq_ker_ι (schemeToBase f b E) c E')) _
    (by rw [Scheme.IdealSheafData.ker_subschemeι, ideal_eq_ker_ι]) l hl w hw v hv

variable {X S : Scheme.{u}}

/-- The strict transform along the blowup in `J` of the strict transform of `X` along that in `I` is
its strict transform along the blowup in `K`, compatibly with the projections. -/
@[stacks 080I "part (2): strict transform of a scheme"]
theorem strictTransform_comp_blowUp (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (AlgebraicGeometry.blowUp I).IdealSheafData)
    (hK : K.supportSet = I.supportSet ∪
      (AlgebraicGeometry.blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (AlgebraicGeometry.blowUpToBase J ≫ AlgebraicGeometry.blowUpToBase I) ≅
      Over.mk (AlgebraicGeometry.blowUpToBase K)) :
    let X₁ := scheme f (AlgebraicGeometry.blowUpToBase I) (AlgebraicGeometry.exceptionalIdeal I)
    let f₁ : X₁ ⟶ AlgebraicGeometry.blowUp I :=
      (ideal f (AlgebraicGeometry.blowUpToBase I)
          (AlgebraicGeometry.exceptionalIdeal I)).subschemeι ≫
        pullback.snd f (AlgebraicGeometry.blowUpToBase I)
    ∃ g : scheme f₁ (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.exceptionalIdeal J) ≅
        scheme f (AlgebraicGeometry.blowUpToBase K) (AlgebraicGeometry.exceptionalIdeal K),
      (g.hom ≫ (ideal f (AlgebraicGeometry.blowUpToBase K)
            (AlgebraicGeometry.exceptionalIdeal K)).subschemeι ≫
          pullback.fst f (AlgebraicGeometry.blowUpToBase K) =
        (ideal f₁ (AlgebraicGeometry.blowUpToBase J)
            (AlgebraicGeometry.exceptionalIdeal J)).subschemeι ≫
          pullback.fst f₁ (AlgebraicGeometry.blowUpToBase J) ≫
          (ideal f (AlgebraicGeometry.blowUpToBase I)
            (AlgebraicGeometry.exceptionalIdeal I)).subschemeι ≫
          pullback.fst f (AlgebraicGeometry.blowUpToBase I)) ∧
      (g.hom ≫ (ideal f (AlgebraicGeometry.blowUpToBase K)
            (AlgebraicGeometry.exceptionalIdeal K)).subschemeι ≫
          pullback.snd f (AlgebraicGeometry.blowUpToBase K) =
        (ideal f₁ (AlgebraicGeometry.blowUpToBase J)
            (AlgebraicGeometry.exceptionalIdeal J)).subschemeι ≫
          pullback.snd f₁ (AlgebraicGeometry.blowUpToBase J) ≫ e.hom.left) := by
  intro X₁ f₁
  obtain ⟨g, hg⟩ := exists_scheme_iso_comp f (AlgebraicGeometry.blowUpToBase I)
    (AlgebraicGeometry.blowUpToBase J) (AlgebraicGeometry.blowUpToBase K) e
    (AlgebraicGeometry.exceptionalIdeal I) (AlgebraicGeometry.exceptionalIdeal J)
    (AlgebraicGeometry.exceptionalIdeal K)
    (iso_preimage_exceptionalPreimage_blowUp f I K J hK e)
    (isOpenImmersion_exceptionalComplement_ι_comp_fst f₁ J)
  refine ⟨g, ?_, ?_⟩
  · rw [← Category.assoc, hg]
    simp only [Category.assoc]
    rw [DCAG.IteratedBaseChange.iso_hom_fst, ← Category.assoc (sourceMap _ _ _), sourceMap_fst]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  · rw [← Category.assoc, hg]
    simp only [Category.assoc]
    rw [DCAG.IteratedBaseChange.iso_hom_snd, ← Category.assoc (sourceMap _ _ _), sourceMap_snd]

end DCAG.StrictTransform

end

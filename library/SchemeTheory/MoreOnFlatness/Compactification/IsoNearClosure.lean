/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/IsoNearClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.AdmissibleExtension
public import SchemeTheory.Divisors.CompositeCentre
import SchemeTheory.Divisors.StrictTransformIsoNearClosure
public import SchemeTheory.Divisors.Transform.Flat
public import SchemeTheory.MoreOnFlatness.Blowup.Separation
public import SchemeTheory.MoreOnFlatness.Blowup.StrictTransformImage
public import SchemeTheory.MoreOnFlatness.Compactification.NagataInputs
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.IsomorphismAwayFromCenter

/-!
# A blowup making a strict transform an isomorphism near a closed set

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_strictTransform_isIso_near_closure`: let `f : X ⟶ Y`
  be a proper morphism of quasi-compact and quasi-separated schemes, `V` a quasi-compact open of `Y`
  and `T ⊆ V` closed in `V`. If `f` is an isomorphism over an open between `T` and `V`, then after
  some `V`-admissible blowup of `Y` the strict transform of `X` is isomorphic to the blowup over a
  neighbourhood of the closure of the inverse image of `T`.

## References

* [Stacks Project, Tag 080F](https://stacks.math.columbia.edu/tag/080F)
* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
* [Stacks Project, Tag 080M](https://stacks.math.columbia.edu/tag/080M)
* [Stacks Project, Tag 081T](https://stacks.math.columbia.edu/tag/081T)
* [Stacks Project, Tag 0F3V](https://stacks.math.columbia.edu/tag/0F3V)
* [Stacks Project, Tag 0F3W](https://stacks.math.columbia.edu/tag/0F3W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Compactification

/-- The complement of the exceptional divisor of a blowup is scheme-theoretically dense. -/
private theorem ker_ι_exceptional_compl_eq_bot {S : Scheme.{u}} (I : S.IdealSheafData) :
    (Scheme.Opens.ι (⟨(exceptionalIdeal I).supportᶜ,
      (exceptionalIdeal I).support.isClosed.isOpen_compl⟩ : (blowUp I).Opens)).ker = ⊥ := by
  let p : pullback (𝟙 S) (blowUpToBase I) ⟶ blowUp I := pullback.snd (𝟙 S) (blowUpToBase I)
  have : IsIso p := by
    change IsIso (pullback.snd (𝟙 S) (show blowUp I ⟶ S from blowUpToBase I))
    infer_instance
  let U : (blowUp I).Opens :=
    ⟨(exceptionalIdeal I).supportᶜ, (exceptionalIdeal I).support.isClosed.isOpen_compl⟩
  have hker : (p ⁻¹ᵁ U).ι.ker = ⊥ := (strictTransform_ideal_eq_ker (𝟙 S) I).symm.trans
    (strictTransformIdeal_eq_bot_of_flat_at_exceptional (𝟙 S) I
      fun x _ ↦ (Flat.iff_flat_stalkMap (𝟙 S)).mp inferInstance x)
  change U.ι.ker = ⊥
  rw [← Scheme.Hom.ker_comp_of_isIso (p ∣_ U) U.ι, morphismRestrict_ι, Scheme.Hom.ker_comp, hker,
    Scheme.IdealSheafData.map_bot]
  exact Scheme.Hom.ker_eq_bot_of_isIso p

/-- Let `U` be the complement of the exceptional divisor.  The strict transform is isomorphic to the
blowup over an open `W` if the base change of `f` has a section over `W` and is an isomorphism over
`U ∩ W`. -/
private theorem isIso_strictTransformToBlowUp_restrict_of_section
    {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (I : S.IdealSheafData) (U W : (blowUp I).Opens)
    (hU : (U : Set (blowUp I)) = ((exceptionalIdeal I).support : Set (blowUp I))ᶜ)
    [QuasiCompact U.ι] [QuasiCompact ((pullback.snd f (blowUpToBase I)) ⁻¹ᵁ U).ι]
    (g : W.toScheme ⟶ X) (hg : g ≫ f = W.ι ≫ blowUpToBase I)
    [IsIso (((pullback.snd f (blowUpToBase I)) ∣_ W) ∣_ (W.ι ⁻¹ᵁ U))] :
    IsIso (strictTransformToBlowUp f I ∣_ W) := by
  let p := pullback.snd f (blowUpToBase I)
  let j : W.toScheme ⟶ DCAG.StrictTransform.baseChange f (blowUpToBase I) :=
    pullback.lift g W.ι hg
  have hj : j ≫ p = W.ι := pullback.lift_snd _ _ _
  have hUeq : U = (⟨(exceptionalIdeal I).supportᶜ,
      (exceptionalIdeal I).support.isClosed.isOpen_compl⟩ : (blowUp I).Opens) :=
    SetLike.coe_injective hU
  have hker : U.ι.ker = ⊥ := by
    rw [hUeq]
    exact ker_ι_exceptional_compl_eq_bot I
  have hkerW : (W.ι ⁻¹ᵁ U).ι.ker = ⊥ := by
    rw [← ker_comap_opens_ι W.ι U, hker, Scheme.IdealSheafData.comap_bot]
  have hJ : DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I) =
      (p ⁻¹ᵁ U).ι.ker := by
    rw [hUeq]
    exact strictTransform_ideal_eq_ker f I
  change IsIso (((DCAG.StrictTransform.ideal f (blowUpToBase I)
    (exceptionalIdeal I)).subschemeι ≫ p) ∣_ W)
  rw [hJ]
  exact isIso_subschemeι_comp_morphismRestrict_of_section p U W j hj hkerW

/-- Let `T ⊆ W ⊆ V`, with `T` closed in the quasi-compact open `V` and `W` open.  Some
`V`-admissible blowup has a quasi-compact neighbourhood of the closure of the inverse image of `T`
whose points over `V` lie over `W`. -/
private theorem exists_isAdmissibleBlowup_isCompact {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] {V W : Y.Opens} (hV : IsCompact (V : Set Y)) (hWV : W ≤ V) {T : Set Y}
    (hTW : T ⊆ W) (hT : IsClosed (V.ι.base ⁻¹' T)) :
    ∃ (Y₁ : Scheme.{u}) (b : Y₁ ⟶ Y), DCAG.Blowup.IsAdmissibleBlowup V b ∧
      ∃ K : Y₁.Opens, IsCompact (K : Set Y₁) ∧ closure (b ⁻¹' T) ⊆ K ∧
        b ⁻¹ᵁ V ⊓ K ≤ b ⁻¹ᵁ W := by
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  have : PrespectralSpace V.toScheme := V.ι.isOpenEmbedding.prespectralSpace
  have : QuasiSeparatedSpace V.toScheme := V.ι.isOpenEmbedding.quasiSeparatedSpace
  obtain ⟨A, B, hA, hB, hA', hB', hA'', hB'', hAB⟩ :=
    exists_disjoint_isClosed_isConstructible_superset (V.ι.base ⁻¹' T) (V.ι.base ⁻¹' (W : Set Y))ᶜ
      hT (W.2.preimage V.ι.continuous).isClosed_compl
      (Set.disjoint_left.mpr fun x hx hx' ↦ hx' (hTW hx))
  obtain ⟨Y₁, b, hb, h⟩ :=
    exists_isAdmissibleBlowup_disjoint_closures V hV A B hA' hB' hA'' hB'' hAB
  have := isProper_of_isAdmissibleBlowup V b hb
  have : CompactSpace Y₁ := QuasiCompact.compactSpace_of_compactSpace b
  have : QuasiSeparatedSpace Y₁ := quasiSeparatedSpace_of_quasiSeparated b
  have hTA : T ⊆ V.ι.base '' A := fun y hy ↦ ⟨⟨y, hWV (hTW hy)⟩, hA hy, rfl⟩
  obtain ⟨K, hKo, hK, hTK, hKB⟩ := exists_isOpen_isCompact_between
    (isClosed_closure (s := b.base ⁻¹' T)).isCompact isClosed_closure.isOpen_compl
    fun x hx hx' ↦ Set.disjoint_left.mp h (closure_mono (Set.preimage_mono hTA) hx) hx'
  refine ⟨Y₁, b, hb, ⟨K, hKo⟩, hK, hTK, fun x hx ↦ ?_⟩
  by_contra hxW
  exact hKB hx.2 (subset_closure ⟨⟨b x, hx.1⟩, hB hxW, rfl⟩)

/-- Let `f : X ⟶ Y` be proper and an isomorphism over `W`, and `b : Y₁ ⟶ Y` a `V`-admissible blowup
with a quasi-compact open `K` whose points over `V` lie over `W`.  Some `V`-admissible blowup of `Y`
dominates `Y₁`, and `f` has a section over the inverse image of `K`. -/
private theorem exists_centre_section {X Y Y₁ : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [IsProper f] {V W : Y.Opens} (hV : IsCompact (V : Set Y)) [IsIso (f ∣_ W)]
    (b : Y₁ ⟶ Y) (hb : DCAG.Blowup.IsAdmissibleBlowup V b) (K : Y₁.Opens)
    (hK : IsCompact (K : Set Y₁)) (hKW : b ⁻¹ᵁ V ⊓ K ≤ b ⁻¹ᵁ W) :
    ∃ I : Y.IdealSheafData, FinitePresentation I.subschemeι ∧ (I.support : Set Y) = (V : Set Y)ᶜ ∧
      ∃ a : blowUp I ⟶ Y₁, a ≫ b = blowUpToBase I ∧
        ∃ g : (a ⁻¹ᵁ K).toScheme ⟶ X, g ≫ f = (a ⁻¹ᵁ K).ι ≫ blowUpToBase I := by
  have := isProper_of_isAdmissibleBlowup V b hb
  have := isIso_morphismRestrict_of_isAdmissibleBlowup V b hb
  have hV₁ := isCompact_preimage_of_isIso_morphismRestrict b V hV
  have : CompactSpace Y₁ := QuasiCompact.compactSpace_of_compactSpace b
  have : QuasiSeparatedSpace Y₁ := quasiSeparatedSpace_of_quasiSeparated b
  have : CompactSpace K.toScheme := isCompact_iff_compactSpace.mp hK
  have : QuasiSeparatedSpace K.toScheme := K.ι.isOpenEmbedding.quasiSeparatedSpace
  let V₀ := K.ι ⁻¹ᵁ (b ⁻¹ᵁ V)
  have hV₀ : IsCompact (V₀ : Set K.toScheme) := K.ι.isCompact_preimage hV₁
  let f₀ := pullback.snd f (K.ι ≫ b)
  have : IsIso (f₀ ∣_ ((K.ι ≫ b) ⁻¹ᵁ W)) := isIso_morphismRestrict_pullback_snd_preimage f _ W
  have : IsIso (f₀ ∣_ V₀) := DCAG.RestrictIso.isIso_morphismRestrict_of_le f₀
    (Ω := (K.ι ≫ b) ⁻¹ᵁ W) (fun x hx ↦ hKW ⟨hx, x.2⟩) inferInstance
  obtain ⟨Z, c, hc, g, hg⟩ := exists_isAdmissibleBlowup_dominating_of_isCompact f₀ V₀ hV₀
  obtain ⟨Y₂, b₂, hb₂, j, H⟩ := DCAG.Blowup.exists_admissibleBlowup_isPullback _ K hV₁ hK c hc
  obtain ⟨I, hI, hIV, a, ha⟩ := exists_centre_support_eq_compl_dominating V hV _
    (DCAG.Blowup.IsAdmissibleBlowup.comp V b b₂ hb hb₂)
  refine ⟨I, hI, hIV, a ≫ b₂, by rw [Category.assoc, ha],
    H.lift ((a ≫ b₂) ∣_ K) (((a ≫ b₂) ⁻¹ᵁ K).ι ≫ a) (by rw [morphismRestrict_ι, Category.assoc]) ≫
      g ≫ pullback.fst f (K.ι ≫ b), ?_⟩
  have hg : g ≫ pullback.snd f (K.ι ≫ b) = c := hg
  simp only [Category.assoc, pullback.condition, reassoc_of% hg, H.lift_fst_assoc,
    morphismRestrict_ι_assoc, ha]

end DCAG.Compactification

namespace AlgebraicGeometry

open DCAG.Compactification

/-- Let `f : X ⟶ Y` be a proper morphism of quasi-compact and quasi-separated schemes, `V` a
quasi-compact open of `Y` and `T ∩ V` closed in `V`.  If `f` is an isomorphism over an open between
`T` and `V`, then for some ideal of finite type with support outside `V` the strict transform of `X`
is isomorphic to the blowup of `Y` over a neighbourhood of the closure of the inverse image of `T`.
-/
@[stacks 0F3W]
theorem exists_isAdmissibleBlowup_strictTransform_isIso_near_closure
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (V : Y.Opens) (hV : IsCompact (V : Set Y))
    (T : Set Y) (hT : IsClosed (V.ι.base ⁻¹' T))
    (hiso : ∃ W : Y.Opens, W ≤ V ∧ T ⊆ (W : Set Y) ∧ IsIso (f ∣_ W)) :
    ∃ I : Y.IdealSheafData,
      FinitePresentation I.subschemeι ∧
      Disjoint (V : Set Y) (I.support : Set Y) ∧
      ∃ W : (blowUp I).Opens,
        closure ((blowUpToBase I).base ⁻¹' T) ⊆ (W : Set (blowUp I)) ∧
        IsIso (strictTransformToBlowUp f I ∣_ W) := by
  obtain ⟨W, hWV, hTW, _⟩ := hiso
  obtain ⟨Y₁, b, hb, K, hK, hTK, hKW⟩ := exists_isAdmissibleBlowup_isCompact hV hWV hTW hT
  obtain ⟨I, hI, hIV, a, hab, g, hg⟩ := exists_centre_section f hV b hb K hK hKW
  refine ⟨I, hI, hIV ▸ disjoint_compl_right, a ⁻¹ᵁ K, ?_, ?_⟩
  · rw [← hab]
    exact fun x hx ↦ hTK (a.continuous.closure_preimage_subset _ hx)
  have hU : ((blowUpToBase I ⁻¹ᵁ V : (blowUp I).Opens) : Set (blowUp I)) =
      ((exceptionalIdeal I).support : Set (blowUp I))ᶜ := by
    ext x
    change blowUpToBase I x ∈ V ↔ x ∉ (I.comap (blowUpToBase I)).support
    rw [Scheme.IdealSheafData.support_comap]
    change blowUpToBase I x ∈ V ↔ blowUpToBase I x ∉ (I.support : Set Y)
    simp [hIV]
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  have hq {Z : Scheme.{u}} (h : Z ⟶ Y) : QuasiCompact (h ⁻¹ᵁ V).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict h V) inferInstance
  have := hq (blowUpToBase I)
  have : QuasiCompact (pullback.snd f (blowUpToBase I) ⁻¹ᵁ blowUpToBase I ⁻¹ᵁ V).ι :=
    hq (pullback.snd f (blowUpToBase I) ≫ blowUpToBase I)
  have := isIso_morphismRestrict_pullback_snd_preimage f (blowUpToBase I) W
  have := isIso_morphismRestrict_morphismRestrict_of_inf_le (pullback.snd f (blowUpToBase I))
    (blowUpToBase I ⁻¹ᵁ V) (a ⁻¹ᵁ K) (blowUpToBase I ⁻¹ᵁ W)
    (by rw [← hab]; exact fun x hx ↦ hKW ⟨hx.2, hx.1⟩) this
  exact isIso_strictTransformToBlowUp_restrict_of_section f I _ _ hU g hg

end AlgebraicGeometry

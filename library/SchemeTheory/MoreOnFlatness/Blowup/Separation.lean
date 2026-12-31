/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Separation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AdmissibleSeparation
public import SchemeTheory.Divisors.IsomorphismOffCenter.Bijective
public import SchemeTheory.Divisors.Support
public import SchemeTheory.Divisors.Transform.InverseImageCentre
public import SchemeTheory.Schemes.IdealSheafComapMap

/-!
# Separating closed subschemes by admissible blowups

Let `X` be a quasi-compact and quasi-separated scheme and `U` an open of `X`.

## Main definitions

* `AlgebraicGeometry.strictTransformToBlowUp`: the morphism from the strict transform of a scheme
  over `X` to the blowup of `X`.

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_disjoint_strictTransforms`: for closed subschemes of
  finite presentation without a common point in `U` there is a `U`-admissible blowup in which their
  strict transforms are disjoint.
* `AlgebraicGeometry.exists_isAdmissibleBlowup_disjoint_closures`: for disjoint constructible closed
  subsets of a quasi-compact `U` there is a `U`-admissible blowup in which their closures are
  disjoint.

## References

* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 0F3V](https://stacks.math.columbia.edu/tag/0F3V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### The strict transform inside the blowup -/

/-- The morphism from the strict transform of a scheme `Y` over `X` to the blowup of `X` in `I`. -/
@[sga "5 VII 9.5"]
abbrev strictTransformToBlowUp {Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData) :
    DCAG.StrictTransform.scheme f (blowUpToBase I) (exceptionalIdeal I) ⟶ blowUp I :=
  (DCAG.StrictTransform.ideal f (blowUpToBase I) (exceptionalIdeal I)).subschemeι ≫
    pullback.snd f (blowUpToBase I)

/-- The strict transform of a closed subscheme of `X` is a closed subscheme of the blowup. -/
instance isClosedImmersion_strictTransformToBlowUp {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsClosedImmersion f] (I : X.IdealSheafData) :
    IsClosedImmersion (strictTransformToBlowUp f I) :=
  inferInstanceAs (IsClosedImmersion (_ ≫ pullback.snd f (blowUpToBase I)))

/-- Let `y` be a point of the blowup of `X` in `I`, outside the exceptional divisor.  If the image
of `y` in `X` is the image of a point of `Y`, then `y` is the image of a point of the strict
transform of `Y`. -/
theorem mem_range_strictTransformToBlowUp {Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
    {y : blowUp I} (hy : blowUpToBase I y ∈ Set.range f)
    (hyI : blowUpToBase I y ∉ (I.support : Set X)) :
    y ∈ Set.range (strictTransformToBlowUp f I) := by
  obtain ⟨p, rfl⟩ : y ∈ Set.range (pullback.snd f (blowUpToBase I)) := by
    rwa [Scheme.Pullback.range_snd]
  have hp : p ∉ DCAG.StrictTransform.exceptionalPreimage f (blowUpToBase I)
      (exceptionalIdeal I) := by
    change pullback.snd f (blowUpToBase I) p ∉ ((I.comap (blowUpToBase I)).support : Set (blowUp I))
    rwa [Scheme.IdealSheafData.support_comap]
  obtain ⟨q, rfl⟩ : p ∈ Set.range (DCAG.StrictTransform.ideal f (blowUpToBase I)
      (exceptionalIdeal I)).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact DCAG.StrictTransform.mem_support_ideal_of_notMem_exceptionalPreimage f
      (blowUpToBase I) (exceptionalIdeal I) hp
  exact ⟨q, Scheme.Hom.comp_apply _ _ _⟩

/-- A closed subset of the blowup that contains the image of every point of the base change of `Y`
outside the inverse image of the centre contains the image of the strict transform. -/
private theorem range_strictTransformToBlowUp_subset_of_isClosed {Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {C : Set (blowUp I)} (hC : IsClosed C)
    (h : ∀ p, blowUpToBase I (pullback.snd f (blowUpToBase I) p) ∉ (I.support : Set X) →
        pullback.snd f (blowUpToBase I) p ∈ C) :
    Set.range (strictTransformToBlowUp f I) ⊆ C := by
  rintro _ ⟨x, rfl⟩
  refine closure_minimal (t := pullback.snd f (blowUpToBase I) ⁻¹' C) ?_
    (hC.preimage (pullback.snd f (blowUpToBase I)).continuous)
    (DCAG.StrictTransform.support_ideal_subset_closure_compl_exceptionalPreimage f
      (blowUpToBase I) (exceptionalIdeal I)
      (by rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨x, rfl⟩))
  refine fun p hp ↦ h p fun hmem ↦ hp ?_
  change pullback.snd f (blowUpToBase I) p ∈ ((I.comap (blowUpToBase I)).support : Set (blowUp I))
  rwa [Scheme.IdealSheafData.support_comap]

/-! ### Two consequences of the universal property of the blowup -/

/-- The blowup of a closed subscheme `Z` in the inverse image of a centre is a closed subscheme of
the blowup of `X`. -/
private theorem exists_isClosedImmersion_blowUp_of_comap_eq {Z : Scheme.{u}} (z : Z ⟶ X)
    [IsClosedImmersion z] (I : X.IdealSheafData) (T : Z.IdealSheafData) (hT : I.comap z = T) :
    ∃ g : blowUp T ⟶ blowUp I, IsClosedImmersion g ∧
      g ≫ blowUpToBase I = blowUpToBase T ≫ z := by
  subst hT
  refine ⟨((Over.forget Z).mapIso (strictTransformBlowUpIso z I)).inv ≫
    strictTransformToBlowUp z I, inferInstance, ?_⟩
  have h : ((Over.forget Z).mapIso (strictTransformBlowUpIso z I)).inv ≫
      (DCAG.StrictTransform.ideal z (blowUpToBase I) (exceptionalIdeal I)).subschemeι ≫
        pullback.fst z (blowUpToBase I) = blowUpToBase (I.comap z) :=
    Over.w (strictTransformBlowUpIso z I).inv
  refine Eq.trans ?_ (congrArg (· ≫ z) h)
  simp only [strictTransformToBlowUp, Category.assoc, pullback.condition]

/-- The blowup in `L * M` maps to the blowup in `L`. -/
private theorem exists_hom_blowUp_mul {Y : Scheme.{u}} (L M : X.IdealSheafData) (b : Y ⟶ X)
    (e : Y ≅ blowUp L) (he : e.hom ≫ blowUpToBase L = b) :
    ∃ p : blowUp (L * M) ⟶ Y, p ≫ b = blowUpToBase (L * M) := by
  refine ⟨(blowUpMulIso L M).inv.left ≫ blowUpToBase (M.comap (blowUpToBase L)) ≫ e.inv, ?_⟩
  rw [Category.assoc, Category.assoc, ← he, e.inv_hom_id_assoc]
  exact (blowUpMulIso L M).inv.w

/-- The image of an ideal sheaf of finite type under a closed immersion of finite presentation is of
finite type. -/
private theorem isFiniteType_map {Z : Scheme.{u}} (z : Z ⟶ X) [IsClosedImmersion z]
    (hz : FinitePresentation z) (K : Z.IdealSheafData) (hK : K.IsFiniteType) :
    (K.map z).IsFiniteType := by
  have : LocallyOfFinitePresentation z := hz.1
  have : LocallyOfFinitePresentation K.subschemeι :=
    ((finitePresentation_subschemeι_iff_isFiniteType K).mpr hK).1
  rw [show K.map z = (K.subschemeι ≫ z).ker from rfl]
  exact isFiniteType_ker_of_finitePresentation (K.subschemeι ≫ z)
    ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### Separating strict transforms -/

/-- Let `Z` be the union of the closed subschemes of two ideals of finite type.  The blowup of `Z`
in some ideal of finite type, supported on the intersection of the two, is the disjoint union of two
opens that contain the points outside the second and outside the first. -/
private theorem exists_blowUp_disjoint_cover {Z : Scheme.{u}} [CompactSpace Z]
    [QuasiSeparatedSpace Z] {K₁ K₂ : Z.IdealSheafData} (h₁ : K₁.IsFiniteType)
    (h₂ : K₂.IsFiniteType) (h : ∀ z, z ∈ (K₁.support : Set Z) ∨ z ∈ (K₂.support : Set Z)) :
    ∃ T : Z.IdealSheafData, T.IsFiniteType ∧
      (T.support : Set Z) = (K₁.support : Set Z) ∩ (K₂.support : Set Z) ∧
        ∃ W₁ W₂ : Set (blowUp T), IsClosed W₁ ∧ IsClosed W₂ ∧ Disjoint W₁ W₂ ∧
          (∀ t, blowUpToBase T t ∉ (K₂.support : Set Z) → t ∈ W₁) ∧
            ∀ t, blowUpToBase T t ∉ (K₁.support : Set Z) → t ∈ W₂ := by
  have hO {K : Z.IdealSheafData} (hK : K.IsFiniteType) : IsCompact (K.support.compl : Set Z) :=
    isCompact_of_isFiniteType_of_support_eq_compl _ _ hK (compl_compl _).symm
  obtain ⟨Z', b, W₁, W₂, hb, hd, hc, hW₁, hW₂⟩ :=
    DCAG.Blowup.exists_admissibleBlowup_disjoint_open_cover Z K₂.support.compl K₁.support.compl
      (hO h₂) (hO h₁) (Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun z hz hz' ↦
        (h z).elim hz' hz))
  obtain ⟨L, hL, hLd, e, he⟩ := (DCAG.Blowup.isAdmissibleBlowup_iff _ b).mp hb
  obtain ⟨p, hp⟩ := exists_hom_blowUp_mul L (K₁ ⊔ K₂) b e he
  have hW : IsCompl (W₁ : Set Z') W₂ := ⟨Opens.coe_disjoint.mpr hd, codisjoint_iff.mpr
    ((Opens.coe_sup _ _).symm.trans (congrArg SetLike.coe hc))⟩
  have hpb (t) : b (p t) = blowUpToBase (L * (K₁ ⊔ K₂)) t := by
    rw [← Scheme.Hom.comp_apply, hp]
  refine ⟨L * (K₁ ⊔ K₂), ((finitePresentation_subschemeι_iff_isFiniteType L).mp hL).mul
    (h₁.sup h₂), ?_, p ⁻¹' W₁, p ⁻¹' W₂, ?_, ?_, hW.disjoint.preimage _, fun t ht ↦ hW₁ ?_,
    fun t ht ↦ hW₂ ?_⟩
  · rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Scheme.IdealSheafData.support_sup]
    refine Set.union_eq_self_of_subset_left fun z hz ↦ ⟨?_, ?_⟩ <;> by_contra hn
    · exact Set.disjoint_left.mp hLd (Or.inr hn) hz
    · exact Set.disjoint_left.mp hLd (Or.inl hn) hz
  · exact (hW.eq_compl ▸ W₂.2.isClosed_compl).preimage p.continuous
  · exact (hW.symm.eq_compl ▸ W₁.2.isClosed_compl).preimage p.continuous
  · change b (p t) ∉ (K₂.support : Set Z)
    rwa [hpb]
  · change b (p t) ∉ (K₁.support : Set Z)
    rwa [hpb]

/-- Let `Z` be a closed subscheme of `X` that contains the closed subscheme of `H`, `T` a centre on
`Z` and `W` a closed subset of the blowup of `Z` that contains all points outside the exceptional
divisor over the subscheme of `H`.  In the blowup of `X` in the image of `T`, the strict transform
of the subscheme of `H` is contained in the image of `W`. -/
private theorem range_strictTransformToBlowUp_subset_image {Z : Scheme.{u}} (z : Z ⟶ X)
    [IsClosedImmersion z] (H : X.IdealSheafData) (T : Z.IdealSheafData)
    (g : blowUp T ⟶ blowUp (T.map z)) [IsClosedImmersion g]
    (hg : g ≫ blowUpToBase (T.map z) = blowUpToBase T ≫ z) {W : Set (blowUp T)} (hW : IsClosed W)
    (hH : (H.support : Set X) ⊆ Set.range z)
    (h : ∀ t, z (blowUpToBase T t) ∈ (H.support : Set X) →
      blowUpToBase T t ∉ (T.support : Set Z) → t ∈ W) :
    Set.range (strictTransformToBlowUp H.subschemeι (T.map z)) ⊆ g '' W := by
  refine range_strictTransformToBlowUp_subset_of_isClosed _ _ (g.isClosedEmbedding.isClosedMap _ hW)
    fun y hy ↦ ?_
  have hyH : blowUpToBase (T.map z) (pullback.snd H.subschemeι (blowUpToBase (T.map z)) y) ∈
      (H.support : Set X) := by
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply,
      ← H.range_subschemeι]
    exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hH hyH
  have hwT : w ∉ (T.support : Set Z) := fun hwT ↦ hy <| by
    rw [Scheme.IdealSheafData.support_map]
    exact subset_closure ⟨w, hwT, hw⟩
  obtain ⟨t, rfl⟩ := exists_blowUpToBase_eq_of_notMem_support T hwT
  refine ⟨t, h t (hw ▸ hyH) hwT, (blowUpToBase_injective_of_notMem_support (T.map z) hy ?_).symm⟩
  exact hw.symm.trans (by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hg])

/-- Let `z : Z ⟶ X` be a quasi-compact morphism and `T` a closed subscheme of `Z` that `z` maps into
the closed subschemes of `I₁` and `I₂`.  If these do not meet in `U`, then `U` does not meet the
scheme theoretic image of `T`. -/
private theorem disjoint_support_map {Z X : Scheme.{u}} (z : Z ⟶ X) [QuasiCompact z] {U : Set X}
    {I₁ I₂ : X.IdealSheafData} (hdisj : Disjoint (U ∩ (I₁.support : Set X)) (I₂.support : Set X))
    (T : Z.IdealSheafData)
    (hT : ∀ w ∈ T.support, z w ∈ (I₁.support : Set X) ∧ z w ∈ (I₂.support : Set X)) :
    Disjoint U ((T.map z).support : Set X) := by
  refine Set.disjoint_left.mpr fun x hxU hx ↦ ?_
  rw [Scheme.IdealSheafData.support_map] at hx
  have hx := closure_minimal (t := (I₁.support : Set X) ∩ (I₂.support : Set X))
    (by rintro _ ⟨w, hw, rfl⟩; exact hT w hw)
    (I₁.support.isClosed.inter I₂.support.isClosed) hx
  exact Set.disjoint_left.mp hdisj ⟨hxU, hx.1⟩ hx.2

/-- Let `X` be a quasi-compact and quasi-separated scheme and `U` an open of `X`.  For closed
subschemes `Z₁` and `Z₂` of finite presentation without a common point in `U` there is a
`U`-admissible blowup in which their strict transforms are disjoint. -/
@[stacks 0F3V "separate_strict_transforms"]
theorem exists_isAdmissibleBlowup_disjoint_strictTransforms [CompactSpace X]
    [QuasiSeparatedSpace X] (U : X.Opens) (I₁ I₂ : X.IdealSheafData)
    (h₁ : FinitePresentation I₁.subschemeι) (h₂ : FinitePresentation I₂.subschemeι)
    (hdisj : Disjoint ((U : Set X) ∩ (I₁.support : Set X)) (I₂.support : Set X)) :
    ∃ I : X.IdealSheafData, DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
      Disjoint (U : Set X) (I.support : Set X) ∧
        Disjoint (Set.range (strictTransformToBlowUp I₁.subschemeι I).base)
          (Set.range (strictTransformToBlowUp I₂.subschemeι I).base) := by
  let z := (I₁ * I₂).subschemeι
  have hz : Set.range z = (I₁.support : Set X) ∪ (I₂.support : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_mul, Closeds.coe_sup]
  have hzfp : FinitePresentation z := (finitePresentation_subschemeι_iff_isFiniteType _).mpr
    (((finitePresentation_subschemeι_iff_isFiniteType I₁).mp h₁).mul
      ((finitePresentation_subschemeι_iff_isFiniteType I₂).mp h₂))
  have : CompactSpace (I₁ * I₂).subscheme := QuasiCompact.compactSpace_of_compactSpace z
  have : QuasiSeparatedSpace (I₁ * I₂).subscheme := quasiSeparatedSpace_of_quasiSeparated z
  have hK {K : X.IdealSheafData} (hK : FinitePresentation K.subschemeι) :
      (K.comap z).IsFiniteType := (finitePresentation_subschemeι_iff_isFiniteType _).mp
    (finitePresentation_comap_subschemeι K z hK)
  have hs (K : X.IdealSheafData) (w) : w ∈ ((K.comap z).support : Set _) ↔
      z w ∈ (K.support : Set X) :=
    SetLike.ext_iff.mp (Scheme.IdealSheafData.support_comap _ _) w
  obtain ⟨T, hT, hTs, W₁, W₂, hW₁, hW₂, hW, hc₁, hc₂⟩ :=
    exists_blowUp_disjoint_cover (hK h₁) (hK h₂) fun w ↦
      ((hs _ _).or (hs _ _)).mpr (hz.subset ⟨w, rfl⟩)
  have hI : Disjoint (U : Set X) ((T.map z).support : Set X) :=
    disjoint_support_map z hdisj T fun _ hw ↦ ((hs _ _).and (hs _ _)).mp (hTs.subset hw)
  obtain ⟨g, _, hg⟩ := exists_isClosedImmersion_blowUp_of_comap_eq z (T.map z) T
    (Scheme.IdealSheafData.comap_map_of_isClosedImmersion T z)
  refine ⟨T.map z, (DCAG.Blowup.isAdmissibleBlowup_iff U _).mpr ⟨T.map z,
    (finitePresentation_subschemeι_iff_isFiniteType _).mpr (isFiniteType_map z hzfp T hT), hI,
    Iso.refl _, Category.id_comp _⟩, hI, ?_⟩
  refine ((Set.disjoint_image_iff g.isClosedEmbedding.injective).mpr hW).mono
    (range_strictTransformToBlowUp_subset_image z I₁ T g hg hW₁ (hz ▸ Set.subset_union_left)
      fun t ht hn ↦ hc₁ t fun h ↦ hn (hTs ▸ ⟨(hs _ _).mpr ht, h⟩))
    (range_strictTransformToBlowUp_subset_image z I₂ T g hg hW₂ (hz ▸ Set.subset_union_right)
      fun t ht hn ↦ hc₂ t fun h ↦ hn (hTs ▸ ⟨h, (hs _ _).mpr ht⟩))

/-! ### Separating closures of constructible closed subsets -/

/-- A closed constructible subset of a quasi-compact open is the trace of a closed subscheme of
finite presentation. -/
private theorem exists_finitePresentation_preimage_support_eq [CompactSpace X]
    [QuasiSeparatedSpace X] (U : X.Opens) (hU : IsCompact (U : Set X)) {T : Set U.toScheme}
    (hT : IsClosed T) (hc : Topology.IsConstructible T) :
    ∃ J : X.IdealSheafData, FinitePresentation J.subschemeι ∧
      U.ι.base ⁻¹' (J.support : Set X) = T := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  obtain ⟨J, hJ, hJT⟩ := exists_isFiniteType_support_eq_compl X
    ⟨U.ι.base '' Tᶜ, U.ι.isOpenEmbedding.isOpenMap _ hT.isOpen_compl⟩
    (hc.compl.isRetrocompact.isCompact.image U.ι.continuous)
  refine ⟨J, (finitePresentation_subschemeι_iff_isFiniteType J).mpr hJ, ?_⟩
  rw [hJT, Set.preimage_compl]
  exact (congrArg _ (Set.preimage_image_eq _ U.ι.isOpenEmbedding.injective)).trans (compl_compl T)

/-- Let `X` be a quasi-compact and quasi-separated scheme, `U` a quasi-compact open and `T₁` and
`T₂` disjoint constructible closed subsets of `U`.  There is a `U`-admissible blowup in which the
closures of `T₁` and `T₂` are disjoint. -/
@[stacks 0F3V "separate_constructible_closures"]
theorem exists_isAdmissibleBlowup_disjoint_closures [CompactSpace X] [QuasiSeparatedSpace X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) (T₁ T₂ : Set U.toScheme)
    (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) (hc₁ : Topology.IsConstructible T₁)
    (hc₂ : Topology.IsConstructible T₂) (hdisj : Disjoint T₁ T₂) :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ X), DCAG.Blowup.IsAdmissibleBlowup U f ∧
      Disjoint (closure (f.base ⁻¹' (U.ι.base '' T₁)))
        (closure (f.base ⁻¹' (U.ι.base '' T₂))) := by
  obtain ⟨J₁, hJ₁, rfl⟩ := exists_finitePresentation_preimage_support_eq U hU hT₁ hc₁
  obtain ⟨J₂, hJ₂, rfl⟩ := exists_finitePresentation_preimage_support_eq U hU hT₂ hc₂
  obtain ⟨I, hI, hIU, h⟩ := exists_isAdmissibleBlowup_disjoint_strictTransforms U J₁ J₂ hJ₁ hJ₂
    (Set.disjoint_left.mpr fun x hx hx' ↦
      Set.disjoint_left.mp hdisj
        (show (⟨x, hx.1⟩ : U.toScheme) ∈ U.ι.base ⁻¹' (J₁.support : Set X) from hx.2) hx')
  have hr (K : X.IdealSheafData) :
      closure ((blowUpToBase I).base ⁻¹' (U.ι.base '' (U.ι.base ⁻¹' (K.support : Set X)))) ⊆
        Set.range (strictTransformToBlowUp K.subschemeι I).base := by
    refine closure_minimal ?_
      (strictTransformToBlowUp K.subschemeι I).isClosedEmbedding.isClosed_range
    rintro y ⟨t, ht, hty⟩
    refine mem_range_strictTransformToBlowUp _ I ?_ fun hy ↦ ?_
    · rw [K.range_subschemeι]
      exact hty ▸ ht
    · rw [← hty] at hy
      exact Set.disjoint_left.mp hIU t.2 hy
  exact ⟨blowUp I, blowUpToBase I, hI, h.mono (hr J₁) (hr J₂)⟩

end AlgebraicGeometry

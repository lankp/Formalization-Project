/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/TwoOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.Compactification.IsoNearClosure
public import SchemeTheory.MoreOnFlatness.Compactification.ProperExtension
public import SchemeTheory.MoreOnFlatness.Compactification.ProperSections
public import SchemeTheory.MoreOnFlatness.Compactification.ValuativeLifts
public import SchemeTheory.MoreOnFlatness.NagataCompactification.HasCompactification
public import SchemeTheory.Schemes.Glueing.PushoutOverBase

/-!
# Compactifications of a union of two opens

## Main results

* `AlgebraicGeometry.hasCompactification_of_two_opens`: let `U` be separated and of finite type over
  a Noetherian scheme `S` and the union of two opens with dense intersection. If both have a
  compactification over `S`, then so has `U`.

## Implementation notes

`ProperExtension f W` consists of a scheme proper over `S` and an open `V` of it, with a
proper morphism `V ⟶ U` that extends the inclusion of the open `W` of `U`.  Proper extensions `Y₁`
and `Y₂` of the two opens are blown up until the closures of their boundaries have no common point
in the image of the intersection in `Y₁ ×_S Y₂`.  Then `U` is glued to the complements of these
closures, and the two schemes have admissible blowups in a common scheme, for which the valuative
criterion holds.

## References

* [Stacks Project, Tag 0F3V](https://stacks.math.columbia.edu/tag/0F3V)
* [Stacks Project, Tag 0F3W](https://stacks.math.columbia.edu/tag/0F3W)
* [Stacks Project, Tag 0F3X](https://stacks.math.columbia.edu/tag/0F3X)
* [Stacks Project, Tag 0F3Z](https://stacks.math.columbia.edu/tag/0F3Z)
* [Stacks Project, Tag 0F40](https://stacks.math.columbia.edu/tag/0F40)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Compactification

universe u

namespace AlgebraicGeometry

variable {S U : Scheme.{u}}

/-- A scheme proper over `S` and an open `opens` of it, with a proper morphism `opens ⟶ U` over `S`
that extends the inclusion of the open `W` of `U`. -/
private structure ProperExtension (f : U ⟶ S) (W : U.Opens) where
  /-- The scheme proper over `S`. -/
  space : Scheme.{u}
  /-- The structure morphism. -/
  toBase : space ⟶ S
  [isProper_toBase : IsProper toBase]
  /-- The open on which the morphism to `U` is defined. -/
  opens : space.Opens
  /-- The inclusion of `W`. -/
  incl : W.toScheme ⟶ opens.toScheme
  [isOpenImmersion_incl : IsOpenImmersion incl]
  /-- The proper morphism to `U`. -/
  proj : opens.toScheme ⟶ U
  [isProper_proj : IsProper proj]
  incl_proj : incl ≫ proj = W.ι
  proj_comp : proj ≫ f = opens.ι ≫ toBase

namespace ProperExtension

attribute [instance] isProper_toBase isOpenImmersion_incl isProper_proj

variable {f : U ⟶ S} {W : U.Opens} (E : ProperExtension f W)

/-- The points of a proper extension over a subset of `U`. -/
private def pointsOver (C : Set U) : Set E.space := E.opens.ι '' (E.proj ⁻¹' C)

private theorem ι_mem_pointsOver {x : E.opens.toScheme} {C : Set U} :
    E.opens.ι x ∈ E.pointsOver C ↔ E.proj x ∈ C :=
  E.opens.ι.isOpenEmbedding.injective.mem_set_image

/-- The proper extension given by a blowup that is an isomorphism over `opens`. -/
private abbrev transport {Y : Scheme.{u}} (c : Y ⟶ E.space) [IsProper c] [IsIso (c ∣_ E.opens)] :
    ProperExtension f W where
  space := Y
  toBase := c ≫ E.toBase
  opens := c ⁻¹ᵁ E.opens
  incl := E.incl ≫ inv (c ∣_ E.opens)
  proj := (c ∣_ E.opens) ≫ E.proj
  incl_proj := by simp [E.incl_proj]
  proj_comp := by rw [Category.assoc, E.proj_comp, ← Category.assoc, morphismRestrict_ι,
    Category.assoc]

private theorem transport_pointsOver {Y : Scheme.{u}} (c : Y ⟶ E.space) [IsProper c]
    [IsIso (c ∣_ E.opens)] (C : Set U) : (E.transport c).pointsOver C = c ⁻¹' E.pointsOver C := by
  have h (x : (c ⁻¹ᵁ E.opens).toScheme) :
      E.opens.ι ((c ∣_ E.opens) x) = c ((c ⁻¹ᵁ E.opens).ι x) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, h x⟩
  · rintro ⟨v, hv, hvx⟩
    have hx : c x ∈ E.opens := hvx ▸ v.2
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change E.proj ((c ∣_ E.opens) ⟨x, hx⟩) ∈ C
    rwa [show (c ∣_ E.opens) ⟨x, hx⟩ = v from
      E.opens.ι.isOpenEmbedding.injective ((h _).trans hvx.symm)]

/-- The complement of the closure of the points that do not lie over `W`. -/
private def trim : E.space.Opens :=
  ⟨(closure (E.pointsOver (W : Set U)ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The inclusion of `W` in `trim`. -/
private def trimIncl : W.toScheme ⟶ E.trim.toScheme :=
  IsOpenImmersion.lift E.trim.ι (E.incl ≫ E.opens.ι) (by
    rw [Scheme.Opens.range_ι]
    exact Set.disjoint_left.mp (DCAG.Compactification.section_range_disjoint_boundary_closure W
      E.opens E.incl E.proj E.incl_proj))

private theorem trimIncl_ι : E.trimIncl ≫ E.trim.ι = E.incl ≫ E.opens.ι :=
  IsOpenImmersion.lift_fac _ _ _

private instance : IsOpenImmersion E.trimIncl :=
  inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift _ _ _))

/-- The scheme `U` and the complement of the closure of the boundary, glued along `W`, are separated
and of finite type over `S`. -/
private theorem exists_glued [IsNoetherian S] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f] :
    ∃ (X : Scheme.{u}) (F : X ⟶ S) (i : U ⟶ X) (t : E.trim.toScheme ⟶ X),
      LocallyOfFiniteType F ∧ QuasiCompact F ∧ IsSeparated F ∧ IsOpenImmersion i ∧ i ≫ F = f ∧
        t ≫ F = E.trim.ι ≫ E.toBase ∧ W.ι ≫ i = E.trimIncl ≫ t := by
  have := DCAG.Compactification.isNoetherian_of_isProper E.toBase
  have := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := (quasiCompact_iff_compactSpace E.trim.ι).mp inferInstance
  have h : W.ι ≫ f = E.trimIncl ≫ E.trim.ι ≫ E.toBase := by
    rw [← Category.assoc, E.trimIncl_ι, Category.assoc, ← E.proj_comp, ← Category.assoc,
      E.incl_proj]
  have hT : E.opens.ι ⁻¹ᵁ E.trim ≤ E.proj ⁻¹ᵁ W := fun x hx ↦ by
    by_contra hW
    exact hx (subset_closure (E.ι_mem_pointsOver.mpr hW))
  obtain ⟨X, i, t, F, hi, -, hF, hF', hF'', hit, hiF, htF⟩ :=
    exists_glued_of_isClosedImmersion_lift f (E.trim.ι ≫ E.toBase) W.ι E.trimIncl h
      (DCAG.Compactification.isClosedImmersion_lift_of_section f E.toBase W E.opens E.trim E.incl
        E.proj E.incl_proj E.proj_comp E.trimIncl E.trimIncl_ι h hT)
  exact ⟨X, F, i, t, hF, hF', hF'', hi, hiF, htF, hit⟩

/-- An open with a compactification has a proper extension. -/
private theorem nonempty_of_hasCompactification [CompactSpace S] [QuasiSeparatedSpace S]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [QuasiCompact W.ι]
    (h : HasCompactification (W.ι ≫ f)) : Nonempty (ProperExtension f W) := by
  obtain ⟨j, -⟩ := h
  obtain ⟨Y, b, V, e, p, hb, _, -, -, _, he, hp⟩ :=
    exists_isAdmissibleBlowup_properExtension f W j
  have := isProper_of_isAdmissibleBlowup _ b hb
  exact ⟨{ space := Y, toBase := b ≫ j.toBase, opens := V, incl := e, proj := p
           incl_proj := he, proj_comp := hp }⟩

include E in
/-- Let `U` be the union of the opens `U₁` and `U₂`.  Some blowup of a proper extension has disjoint
closures of the sets of points that do not lie over `U₁` and over `U₂`. -/
private theorem exists_disjoint_closure_pointsOver [IsNoetherian S] [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] {U₁ U₂ : U.Opens} (hU : U₁ ⊔ U₂ = ⊤) :
    ∃ E' : ProperExtension f W,
      Disjoint (closure (E'.pointsOver (U₁ : Set U)ᶜ)) (closure (E'.pointsOver (U₂ : Set U)ᶜ)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated f
  have := DCAG.Compactification.isNoetherian_of_isProper E.toBase
  obtain ⟨Y, c, hc, h⟩ :=
    DCAG.Compactification.blowup_separates_proper_preimages_of_open_complements (S := S)
      E.opens E.proj inferInstance U₁ U₂ hU
  have := isProper_of_isAdmissibleBlowup _ c hc
  have := isIso_morphismRestrict_of_isAdmissibleBlowup _ c hc
  refine ⟨E.transport c, ?_⟩
  rw [transport_pointsOver, transport_pointsOver]
  exact h

/-- The points of a proper extension over an open `O` of `U`, as an open subscheme. -/
private def overOpens (O : U.Opens) : E.space.Opens := E.opens.ι ''ᵁ (E.proj ⁻¹ᵁ O)

private theorem overOpens_le (O : U.Opens) : E.overOpens O ≤ E.opens := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- The morphism from the points over `O` to `O`. -/
private theorem exists_overOpens_hom (O : U.Opens) :
    ∃ r : (E.overOpens O).toScheme ⟶ O.toScheme,
      r ≫ O.ι = E.space.homOfLE (E.overOpens_le O) ≫ E.proj := by
  have h : Set.range (E.space.homOfLE (E.overOpens_le O) ≫ E.proj).base ⊆ Set.range O.ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨y, hy, hyx⟩ := x.2
    have : E.space.homOfLE (E.overOpens_le O) x = y :=
      E.opens.ι.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        exact hyx.symm)
    change E.proj (E.space.homOfLE (E.overOpens_le O) x) ∈ O
    rwa [this]
  exact ⟨IsOpenImmersion.lift O.ι _ h, IsOpenImmersion.lift_fac _ _ _⟩

end ProperExtension

/-- Let `I` be a centre on `Y₁` with support outside `V`, and let `s₀ : W ⟶ Y₁ ×_S Y₂` with first
component in `V` lift to `s : W ⟶ Bl_I Y₁ ×_S Y₂`.  If the strict transform of the image of `s₀` is
isomorphic to the blowup over `N`, then so is the image of `s`. -/
private theorem isIso_imageι_comp_fst_restrict {Y₁ Y₂ W : Scheme.{u}} (q₁ : Y₁ ⟶ S) (q₂ : Y₂ ⟶ S)
    (V : Y₁.Opens) (I : Y₁.IdealSheafData) (hI : Disjoint (V : Set Y₁) (I.support : Set Y₁))
    (s₀ : W ⟶ pullback q₁ q₂) [QuasiCompact s₀] (s : W ⟶ pullback (blowUpToBase I ≫ q₁) q₂)
    (hV : Set.range (s₀ ≫ pullback.fst q₁ q₂).base ⊆ (V : Set Y₁))
    (h₁ : s ≫ pullback.fst _ _ ≫ blowUpToBase I = s₀ ≫ pullback.fst _ _)
    (h₂ : s ≫ pullback.snd _ _ = s₀ ≫ pullback.snd _ _) (N : (blowUp I).Opens)
    [IsIso (strictTransformToBlowUp (s₀.imageι ≫ pullback.fst q₁ q₂) I ∣_ N)] :
    IsIso ((s.imageι ≫ pullback.fst (blowUpToBase I ≫ q₁) q₂) ∣_ N) := by
  obtain ⟨j, a, hj, -, ha⟩ := DCAG.Blowup.exists_iso_image_strictTransform_of_centre q₁ q₂ V
    (blowUpToBase I) s₀ s hV h₁ h₂ I (blowUpIso I) (blowUpIso_hom_blowUpToBase I) hI
  let P := s₀.imageι ≫ pullback.fst q₁ q₂
  have hP : strictTransformToBlowUp P I ≫ (blowUpIso I).hom =
      (DCAG.Blowup.strictTransformIso P I).hom ≫ DCAG.Blowup.strictTransformMap P I := by
    rw [DCAG.Blowup.strictTransformIso_hom_strictTransformMap]
    simp only [strictTransformToBlowUp, Category.assoc]
  have hj' : j ≫ pullback.fst (blowUpToBase I ≫ q₁) q₂ =
      (DCAG.Blowup.strictTransformIso P I).inv ≫ strictTransformToBlowUp P I := by
    rw [← cancel_mono (blowUpIso I).hom, Category.assoc, hj, Category.assoc, hP,
      Iso.inv_hom_id_assoc]
    rfl
  have h : s.imageι ≫ pullback.fst (blowUpToBase I ≫ q₁) q₂ =
      (a ≪≫ (DCAG.Blowup.strictTransformIso P I).symm).hom ≫ strictTransformToBlowUp P I := by
    rw [← ha, Category.assoc, hj', Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h]
  exact DCAG.Compactification.isIso_restrict_of_iso_over _ _ _

/-- Let `Y₁` and `Y₂` be proper over the Noetherian scheme `S`, `W ≤ V` opens of `Y₁`, `m : W ⟶ Y₂`
a morphism over `S` and `B ⊆ W` closed in `V`.  After a `V`-admissible blowup of `Y₁`, the image of
`W` in `Y₁ ×_S Y₂` is isomorphic to `Y₁` over a neighbourhood of the closure of `B`. -/
private theorem exists_isAdmissibleBlowup_isIso_image [IsNoetherian S] {Y₁ Y₂ : Scheme.{u}}
    (q₁ : Y₁ ⟶ S) (q₂ : Y₂ ⟶ S) [IsProper q₁] [IsProper q₂] {V W : Y₁.Opens} (hWV : W ≤ V)
    (m : W.toScheme ⟶ Y₂) (hm : W.ι ≫ q₁ = m ≫ q₂) {B : Set Y₁} (hBW : B ⊆ W)
    (hB : IsClosed (V.ι.base ⁻¹' B)) :
    ∃ (Y : Scheme.{u}) (d : Y ⟶ Y₁), DCAG.Blowup.IsAdmissibleBlowup V d ∧
      ∀ (l : W.toScheme ⟶ Y) (_ : l ≫ d = W.ι) (h : l ≫ d ≫ q₁ = m ≫ q₂), ∃ N : Y.Opens,
        closure (d ⁻¹' B) ⊆ N ∧
          IsIso (((pullback.lift l m h).imageι ≫ pullback.fst (d ≫ q₁) q₂) ∣_ N) := by
  have := DCAG.Compactification.isNoetherian_of_isProper q₁
  let s₀ := pullback.lift W.ι m hm
  have : QuasiCompact (s₀ ≫ pullback.fst q₁ q₂) := by
    rw [pullback.lift_fst]
    infer_instance
  have : QuasiCompact s₀ := QuasiCompact.of_comp s₀ (pullback.fst q₁ q₂)
  have : IsIso ((s₀.imageι ≫ pullback.fst q₁ q₂) ∣_ W) :=
    isIso_morphismRestrict_imageι_comp_of_section _ W
      ((TopologicalSpace.NoetherianSpace.isCompact _).isRetrocompact W.2) s₀
      (pullback.lift_fst _ _ _)
  have := (quasiCompact_iff_compactSpace (s₀.imageι ≫ pullback.fst q₁ q₂)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (s₀.imageι ≫ pullback.fst q₁ q₂)
  obtain ⟨I, hI, hIV, N, hN, _⟩ :=
    exists_isAdmissibleBlowup_strictTransform_isIso_near_closure (s₀.imageι ≫ pullback.fst q₁ q₂) V
      (TopologicalSpace.NoetherianSpace.isCompact _) B hB
      ⟨W, hWV, hBW, inferInstance⟩
  refine ⟨_, blowUpToBase I, (DCAG.Blowup.isAdmissibleBlowup_iff V _).mpr
    ⟨I, hI, hIV, Iso.refl _, Category.id_comp _⟩, fun l hl h ↦ ⟨N, hN, ?_⟩⟩
  refine isIso_imageι_comp_fst_restrict q₁ q₂ V I hIV s₀ _ ?_ ?_ ?_ N
  · rw [pullback.lift_fst]
    rintro _ ⟨x, rfl⟩
    exact hWV x.2
  · rw [pullback.lift_fst_assoc, pullback.lift_fst, hl]
  · rw [pullback.lift_snd, pullback.lift_snd]

namespace ProperExtension

variable {f : U ⟶ S} {U₁ U₂ : U.Opens}

/-- Let `E₁` and `E₂` be proper extensions of `U₁` and `U₂`.  A point of `U₁ ∩ U₂` with values in
the fraction field of a valuation ring extends to morphisms from the spectrum of the valuation ring
to `E₁` and `E₂`.  The two are compatible if one of these maps the closed point to `trim`. -/
private def Compatible (E₁ : ProperExtension f U₁) (E₂ : ProperExtension f U₂) : Prop :=
  ∀ (D : ValuativeCommSq E₁.toBase) (g₁ : Spec (.of D.K) ⟶ U₁.toScheme)
    (g₂ : Spec (.of D.K) ⟶ U₂.toScheme) (h₁ : Spec (.of D.R) ⟶ E₁.space)
    (h₂ : Spec (.of D.R) ⟶ E₂.space), g₁ ≫ U₁.ι = g₂ ≫ U₂.ι →
    Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h₁ = g₁ ≫ E₁.incl ≫ E₁.opens.ι →
    Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h₂ = g₂ ≫ E₂.incl ≫ E₂.opens.ι →
    h₁ ≫ E₁.toBase = h₂ ≫ E₂.toBase →
    h₁ (IsLocalRing.closedPoint D.R) ∈ E₁.trim ∨ h₂ (IsLocalRing.closedPoint D.R) ∈ E₂.trim

/-- The morphism from the points of `E₁` over `U₂` to a blowup of `E₁`. -/
private def blowUpSection (E₁ : ProperExtension f U₁) {Y : Scheme.{u}} (d : Y ⟶ E₁.space)
    [IsIso (d ∣_ E₁.opens)] : (E₁.overOpens U₂).toScheme ⟶ Y :=
  E₁.space.homOfLE (E₁.overOpens_le U₂) ≫ inv (d ∣_ E₁.opens) ≫ (d ⁻¹ᵁ E₁.opens).ι

private theorem blowUpSection_comp (E₁ : ProperExtension f U₁) {Y : Scheme.{u}}
    (d : Y ⟶ E₁.space) [IsIso (d ∣_ E₁.opens)] :
    E₁.blowUpSection (U₂ := U₂) d ≫ d = (E₁.overOpens U₂).ι := by
  simp only [blowUpSection, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    Scheme.homOfLE_ι]

private theorem ι_homOfLE (E : ProperExtension f U₁) (O : U.Opens) (w : (E.overOpens O).toScheme) :
    E.opens.ι (E.space.homOfLE (E.overOpens_le O) w) = (E.overOpens O).ι w := by
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]

private theorem pointsOver_compl_subset (E : ProperExtension f U₁) (hU : U₁ ⊔ U₂ = ⊤) :
    E.pointsOver (U₁ : Set U)ᶜ ⊆ E.overOpens U₂ := by
  rintro _ ⟨x, hx, rfl⟩
  have h : E.proj x ∈ U₁ ⊔ U₂ := hU ▸ trivial
  exact ⟨x, h.resolve_left hx, rfl⟩

/-- A point of `U₁ ∩ U₂` gives a point of `E₁` over `U₂`. -/
private theorem exists_lift_overOpens (E : ProperExtension f U₁) {T : Scheme.{u}}
    {r : (E.overOpens U₂).toScheme ⟶ U₂.toScheme}
    (hr : r ≫ U₂.ι = E.space.homOfLE (E.overOpens_le U₂) ≫ E.proj) (g₁ : T ⟶ U₁.toScheme)
    (g₂ : T ⟶ U₂.toScheme) (hg : g₁ ≫ U₁.ι = g₂ ≫ U₂.ι) :
    ∃ g : T ⟶ (E.overOpens U₂).toScheme,
      g ≫ E.space.homOfLE (E.overOpens_le U₂) = g₁ ≫ E.incl ∧ g ≫ r = g₂ := by
  have h : Set.range (g₁ ≫ E.incl ≫ E.opens.ι).base ⊆ Set.range (E.overOpens U₂).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨E.incl (g₁ x), ?_, rfl⟩
    change E.proj (E.incl (g₁ x)) ∈ U₂
    rw [← Scheme.Hom.comp_apply, E.incl_proj, ← Scheme.Hom.comp_apply, hg]
    exact (g₂ x).2
  have h₁ : IsOpenImmersion.lift (E.overOpens U₂).ι _ h ≫ E.space.homOfLE (E.overOpens_le U₂) =
      g₁ ≫ E.incl := by
    rw [← cancel_mono E.opens.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac,
      Category.assoc]
  refine ⟨_, h₁, ?_⟩
  rw [← cancel_mono U₂.ι, Category.assoc, hr, reassoc_of% h₁, E.incl_proj, hg]

/-- Suppose that the image of the points of `E₁` over `U₂` in the product of a blowup `Y` of `E₁`
with `E₂` is isomorphic to `Y` near the closure of the boundary of `E₁`.  If in `E₂` the closures of
the sets of points that do not lie over `U₁` and over `U₂` are disjoint, then in this image the
inverse images of the closures of the two boundaries are disjoint. -/
private theorem disjoint_preimage_closure (E₁ : ProperExtension f U₁) (E₂ : ProperExtension f U₂)
    (hU : U₁ ⊔ U₂ = ⊤) (hE₂ : Disjoint (closure (E₂.pointsOver (U₁ : Set U)ᶜ))
      (closure (E₂.pointsOver (U₂ : Set U)ᶜ))) {Y : Scheme.{u}} (d : Y ⟶ E₁.space)
    [IsIso (d ∣_ E₁.opens)] {r : (E₁.overOpens U₂).toScheme ⟶ U₂.toScheme}
    (hr : r ≫ U₂.ι = E₁.space.homOfLE (E₁.overOpens_le U₂) ≫ E₁.proj)
    (h : E₁.blowUpSection d ≫ d ≫ E₁.toBase = (r ≫ E₂.incl ≫ E₂.opens.ι) ≫ E₂.toBase)
    (N : Y.Opens) (hN : closure (d ⁻¹' E₁.pointsOver (U₁ : Set U)ᶜ) ⊆ N)
    [IsIso (((pullback.lift _ _ h).imageι ≫ pullback.fst _ _) ∣_ N)] :
    Disjoint (((pullback.lift _ _ h).imageι ≫ pullback.fst _ _) ⁻¹'
        closure (d ⁻¹' E₁.pointsOver (U₁ : Set U)ᶜ))
      (((pullback.lift _ _ h).imageι ≫ pullback.snd _ _) ⁻¹'
        closure (E₂.pointsOver (U₂ : Set U)ᶜ)) := by
  have hl (w) : ((pullback.lift _ _ h).imageι ≫ pullback.fst _ _)
      ((pullback.lift _ _ h).toImage w) = E₁.blowUpSection d w := by
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι_assoc, pullback.lift_fst]
  have hd (w) : d (E₁.blowUpSection (U₂ := U₂) d w) = (E₁.overOpens U₂).ι w := by
    rw [← Scheme.Hom.comp_apply, E₁.blowUpSection_comp]
  refine DCAG.Compactification.disjoint_image_boundaries_of_isIso_near_closure _ _
    (pullback.lift _ _ h).toImage N _ (E₂.pointsOver (U₁ : Set U)ᶜ) _ hN (fun x hx ↦ ?_)
    (fun w hw ↦ subset_closure ?_) hE₂
  · have hxW := E₁.pointsOver_compl_subset hU hx
    refine ⟨⟨d x, hxW⟩, (hl _).trans ?_⟩
    exact DCAG.Compactification.injOn_preimage_of_isIso_restrict d E₁.opens
      (E₁.overOpens_le U₂ ((hd ⟨d x, hxW⟩).symm ▸ hxW)) (E₁.overOpens_le U₂ hxW) (hd _)
  · have hw' : (E₁.overOpens U₂).ι w ∈ E₁.pointsOver (U₁ : Set U)ᶜ := by
      rw [← hd w, ← hl w]
      exact hw
    rw [← E₁.ι_homOfLE, E₁.ι_mem_pointsOver] at hw'
    change ((pullback.lift _ _ h).imageι ≫ pullback.snd _ _) ((pullback.lift _ _ h).toImage w) ∈ _
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι_assoc, pullback.lift_snd,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, E₂.ι_mem_pointsOver, ← Scheme.Hom.comp_apply,
      E₂.incl_proj, ← Scheme.Hom.comp_apply, hr]
    exact hw'

/-- Suppose that in `E₂` the closures of the sets of points that do not lie over `U₁` and over `U₂`
are disjoint.  Then some blowup of `E₁` is compatible with `E₂`. -/
private theorem exists_compatible [IsNoetherian S] (E₁ : ProperExtension f U₁)
    (E₂ : ProperExtension f U₂) (hU : U₁ ⊔ U₂ = ⊤)
    (hE₂ : Disjoint (closure (E₂.pointsOver (U₁ : Set U)ᶜ))
      (closure (E₂.pointsOver (U₂ : Set U)ᶜ))) :
    ∃ E : ProperExtension f U₁, E.Compatible E₂ := by
  obtain ⟨r, hr⟩ := E₁.exists_overOpens_hom U₂
  have hm : (E₁.overOpens U₂).ι ≫ E₁.toBase = (r ≫ E₂.incl ≫ E₂.opens.ι) ≫ E₂.toBase := by
    simp only [Category.assoc, ← E₂.proj_comp, reassoc_of% E₂.incl_proj, reassoc_of% hr,
      E₁.proj_comp, Scheme.homOfLE_ι_assoc]
  obtain ⟨Y, d, hd, hY⟩ := exists_isAdmissibleBlowup_isIso_image E₁.toBase E₂.toBase
    (E₁.overOpens_le U₂) _ hm (E₁.pointsOver_compl_subset hU) (by
      rw [pointsOver, Set.preimage_image_eq _ E₁.opens.ι.isOpenEmbedding.injective]
      exact U₁.isOpen.isClosed_compl.preimage E₁.proj.continuous)
  have := isProper_of_isAdmissibleBlowup _ d hd
  have := isIso_morphismRestrict_of_isAdmissibleBlowup _ d hd
  obtain ⟨N, hN, _⟩ := hY (E₁.blowUpSection d) (E₁.blowUpSection_comp d)
    (by rw [reassoc_of% E₁.blowUpSection_comp d, hm])
  refine ⟨E₁.transport d, fun D g₁ g₂ h₁ h₂ hg hg₁ hg₂ hb ↦ ?_⟩
  obtain ⟨g, hgi, hgr⟩ := E₁.exists_lift_overOpens hr g₁ g₂ hg
  by_contra hnot
  obtain ⟨hn₁, hn₂⟩ := not_or.mp hnot
  refine DCAG.Compactification.valuative_pair_not_in_disjoint_image_boundaries _ _ _ _ _
    (disjoint_preimage_closure E₁ E₂ hU hE₂ d hr _ N hN) D g h₁ h₂ hb ?_ ?_
    ⟨by simpa only [trim, transport_pointsOver] using not_not.mp hn₁, not_not.mp hn₂⟩
  · rw [hg₁, pullback.lift_fst, blowUpSection, reassoc_of% hgi, Category.assoc]
  · rw [hg₂, pullback.lift_snd, reassoc_of% hgr]

/-- A point of `W` with values in the fraction field of a valuation ring extends to a morphism from
the spectrum of the valuation ring to a proper extension. -/
private theorem exists_extension (E : ProperExtension f U₁) {X : Scheme.{u}} {F : X ⟶ S}
    (D : ValuativeCommSq F) (g : Spec (.of D.K) ⟶ U₁.toScheme)
    (hg : g ≫ U₁.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ D.i₂) :
    ∃ h : Spec (.of D.R) ⟶ E.space, h ≫ E.toBase = D.i₂ ∧
      Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h = g ≫ E.incl ≫ E.opens.ι := by
  obtain ⟨l⟩ := DCAG.Compactification.nonempty_liftStruct_of_isProper E.toBase
    { R := D.R, K := D.K, i₁ := g ≫ E.incl ≫ E.opens.ι, i₂ := D.i₂
      commSq := ⟨by
        rw [← hg, Category.assoc, Category.assoc, ← E.proj_comp, reassoc_of% E.incl_proj]⟩ }
  exact ⟨l.l, l.fac_right, l.fac_left⟩

/-- Let `X` be `U` glued to `trim` along `W`, `b : X' ⟶ X` proper and `X' ⟶ Z` a morphism over `S`,
compatible with morphisms from `U`.  A valuative square for `Z` with generic point in `W` has a lift
if the extension to `E` maps the closed point to `trim`. -/
private theorem nonempty_liftStruct_of_mem_trim (E : ProperExtension f U₁) {X X' Z : Scheme.{u}}
    {F₁ : X ⟶ S} {F : Z ⟶ S} {i : U ⟶ X} {t : E.trim.toScheme ⟶ X} {v₁ : U ⟶ X'} {v : U ⟶ Z}
    {b : X' ⟶ X} {j : X' ⟶ Z} [IsProper b] (ht : t ≫ F₁ = E.trim.ι ≫ E.toBase)
    (hit : U₁.ι ≫ i = E.trimIncl ≫ t) (hv₁ : v₁ ≫ b = i) (hvj : v₁ ≫ j = v)
    (hbF : b ≫ F₁ = j ≫ F) (D : ValuativeCommSq F) (g : Spec (.of D.K) ⟶ U₁.toScheme)
    (hg : g ≫ U₁.ι ≫ v = D.i₁) (h : Spec (.of D.R) ⟶ E.space) (hb : h ≫ E.toBase = D.i₂)
    (hh : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h = g ≫ E.incl ≫ E.opens.ι)
    (hc : h (IsLocalRing.closedPoint D.R) ∈ E.trim) : Nonempty D.commSq.LiftStruct :=
  DCAG.Compactification.valuativeLift_of_chosen_proper_limit_to_common_model E.toBase F₁ F E.trim t
    i v v₁ b j ht hv₁ hvj hbF D (g ≫ U₁.ι) (by rw [Category.assoc, hg]) (g ≫ E.trimIncl)
    (by rw [Category.assoc, Category.assoc, hit]) h (by rw [hh, Category.assoc, E.trimIncl_ι]) hb hc

end ProperExtension

/-- Let `U` be separated and of finite type over the Noetherian scheme `S` and the union of two
opens with dense intersection.  If both opens have a compactification over `S`, then so has `U`. -/
@[stacks 0F40]
public theorem hasCompactification_of_two_opens
    {S U : Scheme.{u}} (f : U ⟶ S)
    [IsNoetherian S] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (U₁ U₂ : U.Opens) (hcover : U₁ ⊔ U₂ = ⊤)
    (hdense : Dense ((U₁ ⊓ U₂ : U.Opens) : Set U))
    (h₁ : HasCompactification (U₁.ι ≫ f)) (h₂ : HasCompactification (U₂.ι ≫ f)) :
    HasCompactification f := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨E₁⟩ := ProperExtension.nonempty_of_hasCompactification h₁
  obtain ⟨E₂⟩ := ProperExtension.nonempty_of_hasCompactification h₂
  obtain ⟨E₂, hE₂⟩ := E₂.exists_disjoint_closure_pointsOver hcover
  obtain ⟨E₁, hE⟩ := E₁.exists_compatible E₂ hcover hE₂
  obtain ⟨X₁, F₁, i₁, t₁, _, _, _, _, hF₁, ht₁, hit₁⟩ := E₁.exists_glued
  obtain ⟨X₂, F₂, i₂, t₂, _, _, _, _, hF₂, ht₂, hit₂⟩ := E₂.exists_glued
  obtain ⟨X₁', X₂', X, b₁, b₂, j₁, j₂, v₁, v₂, v, F, hb₁, hb₂, _, _, _, _, _, hv₁, hv₂, hj₁, hj₂,
    hbF₁, hbF₂, hvF⟩ := exists_common_isAdmissibleBlowup_isOpenImmersion f F₁ F₂ i₁ i₂ hF₁ hF₂
  have := isProper_of_isAdmissibleBlowup _ b₁ hb₁
  have := isProper_of_isAdmissibleBlowup _ b₂ hb₂
  have := isOpenImmersion_lift_admissibleBlowup i₁ b₁ v₁ hb₁ hv₁
  have : IsOpenImmersion v := hj₁ ▸ inferInstance
  refine DCAG.Compactification.exists_compactification_of_valuative_ambient f (U₁ ⊓ U₂).ι v F
    (by simpa [DenseRange] using hdense) hvF fun D g hg ↦ ?_
  have hl : (g ≫ U.homOfLE inf_le_left) ≫ U₁.ι = g ≫ (U₁ ⊓ U₂).ι := by simp
  have hr : (g ≫ U.homOfLE inf_le_right) ≫ U₂.ι = g ≫ (U₁ ⊓ U₂).ι := by simp
  have hw : g ≫ (U₁ ⊓ U₂).ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ D.i₂ := by
    rw [← D.commSq.w, ← hg, Category.assoc, Category.assoc, hvF]
  obtain ⟨l₁, hl₁, hl₁'⟩ := E₁.exists_extension D (g ≫ U.homOfLE inf_le_left)
    (by rw [← Category.assoc, hl, Category.assoc, hw])
  obtain ⟨l₂, hl₂, hl₂'⟩ := E₂.exists_extension D (g ≫ U.homOfLE inf_le_right)
    (by rw [← Category.assoc, hr, Category.assoc, hw])
  rcases hE ⟨D.R, D.K, Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ l₁, D.i₂,
      ⟨by rw [Category.assoc, hl₁]⟩⟩ _ _ l₁ l₂
    (hl.trans hr.symm) hl₁' hl₂' (hl₁.trans hl₂.symm) with h | h
  · exact E₁.nonempty_liftStruct_of_mem_trim ht₁ hit₁ hv₁ hj₁ hbF₁ D _
      (by rw [← Category.assoc, hl, Category.assoc, hg]) l₁ hl₁ hl₁' h
  · exact E₂.nonempty_liftStruct_of_mem_trim ht₂ hit₂ hv₂ hj₂ hbF₂ D _
      (by rw [← Category.assoc, hr, Category.assoc, hg]) l₂ hl₂ hl₂' h

end AlgebraicGeometry

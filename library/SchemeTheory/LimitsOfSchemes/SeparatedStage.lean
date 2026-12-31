/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/EventuallySeparatedOverBase.lean,
StacksFrontier/AlgebraicGeometry/Limits/SeparatedStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.LimitsOfSchemes.Descending.Separated
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits

/-!
# Separatedness at a finite stage of a limit

If the limit of a directed inverse system of quasi-compact, quasi-separated schemes with affine
transition morphisms is separated over a quasi-separated scheme `S`, so are all late stages.

## Main results

* `AlgebraicGeometry.eventually_isSeparated_app`: the statement for a cofiltered index category.
* `AlgebraicGeometry.eventually_isSeparated_of_isLimit`: the statement for a directed preorder.

## References

* [Stacks Project, Tag 01ZH](https://stacks.math.columbia.edu/tag/01ZH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

section Bridge

variable {X Y : Scheme.{u}}

/-- A scheme separated over a separated scheme is separated. -/
lemma Scheme.IsSeparated.of_isSeparated (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] :
    X.IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from f]
  infer_instance

/-- The inverse image of a separated open under a separated morphism is a separated scheme. -/
private lemma isSeparated_preimage_of_isSeparated (f : X ⟶ Y) [IsSeparated f] (V : Y.Opens)
    [V.toScheme.IsSeparated] : Scheme.IsSeparated (f ⁻¹ᵁ V).toScheme :=
  Scheme.IsSeparated.of_isSeparated (f.resLE V _ le_rfl)

/-- A morphism is separated if its source is covered by the inverse images of opens of the target
that are separated schemes. -/
private lemma isSeparated_of_iSup_preimage_eq_top (f : X ⟶ Y) {ι : Type*} (U : ι → Y.Opens)
    (hU : ⨆ i, f ⁻¹ᵁ U i = ⊤) (h : ∀ i, Scheme.IsSeparated (f ⁻¹ᵁ U i).toScheme) :
    IsSeparated f := by
  set V : Y.Opens := ⨆ i, U i with hV
  have hrange : Set.range f.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : z ∈ ⨆ i, f ⁻¹ᵁ U i := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [hV]
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hgfac : IsOpenImmersion.lift V.ι f hrange ≫ V.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsSeparated (IsOpenImmersion.lift V.ι f hrange) := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun i ↦ V.ι ⁻¹ᵁ U i) ?_ fun i ↦ ?_
    · rw [← Scheme.Hom.preimage_iSup, ← hV, Scheme.Opens.ι_preimage_self]
    · have : Scheme.IsSeparated
          (IsOpenImmersion.lift V.ι f hrange ⁻¹ᵁ V.ι ⁻¹ᵁ U i).toScheme := by
        rw [← Scheme.Hom.comp_preimage, hgfac]
        exact h i
      infer_instance
  rw [← hgfac]
  infer_instance

end Bridge

section Core

variable {J : Type u} [Category.{u} J] {S : Scheme.{u}} {D : J ⥤ Scheme.{u}}

/-- If the inverse image in the limit of a quasi-compact open of a stage is a separated scheme, then
so is its inverse image at some earlier stage. -/
private lemma exists_isSeparated_preimage_stage [IsCofiltered J] [Quiver.IsThin J] (c : Cone D)
    (hc : IsLimit c) [∀ {a b : J} (f : a ⟶ b), IsAffineHom (D.map f)]
    [∀ a, QuasiSeparatedSpace (D.obj a)] {i : J} (T : (D.obj i).Opens)
    (hT : IsCompact (T : Set (D.obj i))) (hsep : Scheme.IsSeparated (c.π.app i ⁻¹ᵁ T).toScheme) :
    ∃ (a : J) (g : a ⟶ i), Scheme.IsSeparated (D.map g ⁻¹ᵁ T).toScheme := by
  have : ∀ a : Over i, CompactSpace ((opensDiagram D i T).obj a) := fun a ↦
    isCompact_iff_compactSpace.mp ((D.map a.hom).isCompact_preimage hT)
  have : ∀ a : Over i, QuasiSeparatedSpace ((opensDiagram D i T).obj a) := fun a ↦
    (quasiSeparatedSpace_of_quasiSeparated (D.map a.hom ⁻¹ᵁ T).ι :)
  have := Over.isThin i
  have : Scheme.IsSeparated (opensCone D c i T).pt := hsep
  obtain ⟨a, ha⟩ := exists_isSeparated_stage (opensDiagram D i T) (opensCone D c i T)
    (isLimitOpensCone D c hc i T)
  exact ⟨a.left, a.hom, ha⟩

/-- If the inverse image at the stage `a` of an open of the base is a separated scheme, then so is
that at every earlier stage. -/
private lemma isSeparated_preimage_app_of_hom {a k : J} (r : k ⟶ a) [IsAffineHom (D.map r)]
    (t : D ⟶ (Functor.const J).obj S) (U : S.Opens)
    (h : Scheme.IsSeparated (t.app a ⁻¹ᵁ U).toScheme) :
    Scheme.IsSeparated (t.app k ⁻¹ᵁ U).toScheme := by
  have e : D.map r ⁻¹ᵁ (t.app a ⁻¹ᵁ U) = t.app k ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage]
    simp
  exact e ▸ isSeparated_preimage_of_isSeparated (D.map r) _

/-- If the morphism from the limit to the base is separated, the inverse image of an affine open of
the base is a separated scheme at some stage. -/
private lemma exists_isSeparated_preimage_app [IsCofiltered J] [Quiver.IsThin J]
    [QuasiSeparatedSpace S] (c : Cone D) (hc : IsLimit c)
    [∀ {a b : J} (f : a ⟶ b), IsAffineHom (D.map f)] [∀ a, CompactSpace (D.obj a)]
    [∀ a, QuasiSeparatedSpace (D.obj a)] (t : D ⟶ (Functor.const J).obj S) (i : J)
    (hsep : IsSeparated (c.π.app i ≫ t.app i)) (U : S.affineOpens) :
    ∃ a : J, Scheme.IsSeparated (t.app a ⁻¹ᵁ (U : S.Opens)).toScheme := by
  have : QuasiCompact (t.app i) := quasiCompact_of_compactSpace (Y := S) (t.app i)
  have : IsAffine (U : S.Opens).toScheme := U.2
  have := isSeparated_preimage_of_isSeparated (c.π.app i ≫ t.app i) (U : S.Opens)
  rw [Scheme.Hom.comp_preimage] at this
  obtain ⟨a, g, h⟩ := exists_isSeparated_preimage_stage c hc (t.app i ⁻¹ᵁ (U : S.Opens))
    ((t.app i).isCompact_preimage U.2.isCompact) this
  rw [← Scheme.Hom.comp_preimage] at h
  have e : D.map g ≫ t.app i = t.app a := by simp
  exact ⟨a, e ▸ h⟩

/-- For a cofiltered thin index category in the universe of the schemes, if the morphism from the
limit to the base is separated, so is the structure morphism of some stage. -/
lemma exists_isSeparated_app_stage [IsCofiltered J] [Quiver.IsThin J] [QuasiSeparatedSpace S]
    (c : Cone D) (hc : IsLimit c)
    [∀ {a b : J} (f : a ⟶ b), IsAffineHom (D.map f)]
    [∀ a, CompactSpace (D.obj a)] [∀ a, QuasiSeparatedSpace (D.obj a)]
    (t : D ⟶ (Functor.const J).obj S) (i : J)
    (hsep : IsSeparated (c.π.app i ≫ t.app i)) :
    ∃ a : J, IsSeparated (t.app a) := by
  classical
  have hU (x : D.obj i) : ∃ U : S.affineOpens, t.app i x ∈ (U : S.Opens) := by
    have hx : t.app i x ∈ (⨆ V : S.affineOpens, (V : S.Opens)) := by
      rw [iSup_affineOpens_eq_top S]
      trivial
    simpa using hx
  choose U hU using hU
  obtain ⟨s, hs⟩ := (CompactSpace.isCompact_univ (X := D.obj i)).elim_finite_subcover
    (fun x : D.obj i ↦ (t.app i ⁻¹ᵁ (U x : S.Opens) : Set (D.obj i)))
    (fun x ↦ (t.app i ⁻¹ᵁ (U x : S.Opens)).2) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU x⟩)
  choose a ha using fun x ↦ exists_isSeparated_preimage_app c hc t i hsep (U x)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (insert i (s.image a))
  obtain ⟨q⟩ := hk (Finset.mem_insert_self _ _)
  refine ⟨k, isSeparated_of_iSup_preimage_eq_top (t.app k) (fun x : s ↦ (U x.1 : S.Opens))
    (top_unique fun z _ ↦ ?_) fun x ↦ ?_⟩
  · obtain ⟨x, hx, hmem⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (D.map q z)))
    have hz : z ∈ (D.map q ≫ t.app i) ⁻¹ᵁ (U x : S.Opens) := hmem
    rw [show D.map q ≫ t.app i = t.app k by simp] at hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hz⟩
  · obtain ⟨r⟩ := hk (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a x.2))
    exact isSeparated_preimage_app_of_hom r t _ (ha x)

end Core

/-- Let `X = lim X_i` be a directed inverse limit of quasi-compact and quasi-separated schemes over
a quasi-separated scheme `S`, with affine transition morphisms. If `X ⟶ S` is separated, then so is
`X_i ⟶ S` for all sufficiently large `i`. -/
@[stacks 01ZH]
theorem eventually_isSeparated_app {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]
    [EssentiallySmall.{u} I] (d : DescentSituation.{v, u} I) {S : Scheme.{u}}
    [QuasiSeparatedSpace S] (t : d.system ⟶ (Functor.const Iᵒᵖ).obj S)
    (hsep : IsSeparated (d.limitCone.π.app (op d.base) ≫ t.app (op d.base))) :
    ∃ i₀ : I, ∀ i : I, i₀ ≤ i → IsSeparated (t.app (op i)) := by
  classical
  have : Nonempty I := ⟨d.base⟩
  let e := equivSmallModel.{u} Iᵒᵖ
  have : IsCofiltered (SmallModel.{u} Iᵒᵖ) := IsCofiltered.of_equivalence e
  have : Quiver.IsThin (SmallModel.{u} Iᵒᵖ) := fun _ _ ↦
    ⟨fun _ _ ↦ e.inverse.map_injective (Subsingleton.elim _ _)⟩
  let D := e.inverse ⋙ d.system
  let c := d.limitCone.whisker e.inverse
  have hc : IsLimit c :=
    (Functor.Initial.isLimitWhiskerEquiv e.inverse d.limitCone).symm d.isLimit
  have : ∀ j, CompactSpace (D.obj j) := fun j ↦ d.quasiCompact (e.inverse.obj j).unop
  have : ∀ j, QuasiSeparatedSpace (D.obj j) := fun j ↦ d.quasiSeparated (e.inverse.obj j).unop
  have : ∀ {j k : SmallModel.{u} Iᵒᵖ} (f : j ⟶ k), IsAffineHom (D.map f) := fun f ↦
    d.transition_affine (e.inverse.map f)
  let t' : D ⟶ (Functor.const (SmallModel.{u} Iᵒᵖ)).obj S :=
    { app := fun j ↦ t.app (e.inverse.obj j)
      naturality := fun _ _ f ↦ t.naturality (e.inverse.map f) }
  obtain ⟨j⟩ := IsCofiltered.nonempty (C := SmallModel.{u} Iᵒᵖ)
  have hsep' : IsSeparated (c.π.app j ≫ t'.app j) := by
    change IsSeparated (d.limitCone.π.app (e.inverse.obj j) ≫ t.app (e.inverse.obj j))
    rwa [Cone.π_app_comp_eq t d.limitCone (e.inverse.obj j) (op d.base)]
  obtain ⟨b, hb⟩ := exists_isSeparated_app_stage c hc t' j hsep'
  refine ⟨(e.inverse.obj b).unop, fun i hi ↦ ?_⟩
  have : IsSeparated (t.app (op (e.inverse.obj b).unop)) := hb
  have : IsAffineHom (d.system.map (homOfLE hi).op) := d.transition_affine _
  have hnat :
      d.system.map (homOfLE hi).op ≫ t.app (op (e.inverse.obj b).unop) = t.app (op i) := by
    simp
  rw [← hnat]
  infer_instance

/-- If the limit of a directed inverse system of quasi-compact, quasi-separated schemes with affine
transition morphisms is separated over a quasi-separated scheme `S`, then every sufficiently late
stage of the system is separated over `S`. -/
theorem eventually_isSeparated_of_isLimit
    {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] [EssentiallySmall.{u} I]
    {S : Scheme.{u}} [QuasiSeparatedSpace S]
    (D : Iᵒᵖ ⥤ Scheme.{u}) (t : D ⟶ (Functor.const Iᵒᵖ).obj S)
    (c : Cone D) (hc : IsLimit c) (f : c.pt ⟶ S)
    (hf : c.π ≫ t = (Functor.const Iᵒᵖ).map f)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g)] [IsSeparated f] :
    ∃ i₀ : I, ∀ i : I, i₀ ≤ i → IsSeparated (t.app (Opposite.op i)) := by
  classical
  have h : ∀ j : Iᵒᵖ, c.π.app j ≫ t.app j = f := fun j ↦ by
    simpa using congrArg (fun α ↦ α.app j) hf
  refine eventually_isSeparated_app
    { system := D
      transition_affine := fun g ↦ inferInstance
      quasiCompact := fun _ ↦ inferInstance
      quasiSeparated := fun _ ↦ inferInstance
      limitCone := c
      isLimit := hc
      base := Classical.choice ‹Nonempty I› } t ?_
  simpa only [h] using (inferInstance : IsSeparated f)

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/Step.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SetTheory.GlobalSections
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Basic
public import SchemeTheory.LimitsOfSchemes.LimitApproxFinish.OverlapStages
public import SchemeTheory.LimitsOfSchemes.OverlapBridge
public import SchemeTheory.LimitsOfSchemes.Reindex
public import SchemeTheory.LimitsOfSchemes.SpecCone
public import SchemeTheory.LimitsOfSchemes.StepInputs
public import SchemeTheory.LimitsOfSchemes.StepThreeLimit

/-!
# Finite-type approximation of a scheme with one more affine open

Let `S` be a scheme covered by a quasi-compact open `V`, the limit of a directed system of schemes
of finite type over the integers, and an affine open `Y`. A family of sections of `Y` whose standard
opens cover the overlap, with lifts to the stages, gives an approximation of `S`: the stages are
glued to spectra of subalgebras of finite type.

## Main definitions

* `AlgebraicGeometry.Scheme.FiniteTypeApproximation.ofWhisker`: an approximation over a reindexed
  system is one over the system.

## Main results

* `DCAG.GluedStep.mk_idx_le`: the index of pairs is no larger than the old index and the scheme.
* `DCAG.GluedStep.exists_approximation_card_le`: the approximation of `S`, with this bound.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

attribute [local instance] Scheme.FiniteTypeApproximation.indexPreorder
  Scheme.FiniteTypeApproximation.indexNonempty Scheme.FiniteTypeApproximation.indexDirected

/-- An approximation over a reindexed system, as one over the original system. -/
noncomputable def Scheme.FiniteTypeApproximation.ofWhisker {I K : Type u} [Preorder I]
    [Preorder K] {D : Iᵒᵈ ⥤ Scheme.{u}} (E : K →o I) {S : Scheme.{u}} {U : S.Opens}
    {p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D}
    (A : Scheme.FiniteTypeApproximation (E.monotone.dual.functor ⋙ D) S U
      ((Cone.mk (U : Scheme.{u}) p).whisker E.monotone.dual.functor).π) :
    Scheme.FiniteTypeApproximation D S U p where
  indexType := A.indexType
  index := E.comp A.index
  ambient := A.ambient
  openPart := A.openPart
  inclusion := A.inclusion
  comparison := A.comparison
  ambientCone := A.ambientCone
  openCone := A.openCone
  transition_affine := A.transition_affine
  locallyOfFiniteType := A.locallyOfFiniteType
  quasiCompact := A.quasiCompact
  inclusion_isOpenImmersion := A.inclusion_isOpenImmersion
  transition_isPullback := A.transition_isPullback
  ambientCone_isLimit := A.ambientCone_isLimit
  openCone_isLimit := A.openCone_isLimit
  inclusion_compatibility := A.inclusion_compatibility
  comparison_compatibility := A.comparison_compatibility

end AlgebraicGeometry

namespace DCAG.GluedStep

open DCAG.StageSubalgebra

variable {K : Type u} [Preorder K] {Dv : Kᵒᵈ ⥤ Scheme.{u}} {S : Scheme.{u}} {V Y : S.Opens}
  (pv : (Functor.const Kᵒᵈ).obj (V : Scheme.{u}) ⟶ Dv)
  (W : ∀ a, (Dv.obj a).Opens)
  (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a)
  (hT : ∀ a, pv.app a ⁻¹ᵁ W a = V.ι ⁻¹ᵁ Y)

/-- The system of models of the overlap: the subdiagram cut out by the compatible family. -/
@[reducible] noncomputable def mdl : Kᵒᵈ ⥤ Scheme.{u} := compatibleOpensDiagram Dv W hW

/-- The cone over the models of the overlap whose vertex is the overlap read as an open of the base
scheme. -/
@[reducible] noncomputable def cw : Cone (mdl (Dv := Dv) W hW) :=
  Cone.mk ((V ⊓ Y : S.Opens) : Scheme.{u}) (overlapCone V Y pv W hW hT)

/-- The diagram of rings of sections of the models of the overlap. -/
@[reducible] noncomputable def sec : ((Kᵒᵈ)ᵒᵖ) ⥤ CommRingCat.{u} :=
  (mdl (Dv := Dv) W hW).op ⋙ Scheme.Γ

/-- The cocone of sections of the models over the sections of the overlap. -/
@[reducible] noncomputable def tau :
    sec (Dv := Dv) W hW ⟶ (Functor.const ((Kᵒᵈ)ᵒᵖ)).obj Γ(((V ⊓ Y : S.Opens) : Scheme.{u}), ⊤) :=
  (Scheme.Γ.mapCocone (cw pv W hW hT).op).ι

/-- The action on sections of the inclusion of the overlap in the added affine open. -/
@[reducible] noncomputable def str :
    Γ((Y : Scheme.{u}), ⊤) ⟶ Γ(((V ⊓ Y : S.Opens) : Scheme.{u}), ⊤) :=
  (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).appTop

/-- The diagram of rings of sections, read over the stage preorder itself. -/
@[reducible] noncomputable def secK : K ⥤ CommRingCat.{u} :=
  preorderToOpDual K ⋙ sec (Dv := Dv) W hW

/-- The cocone of sections, read over the stage preorder itself. -/
@[reducible] noncomputable def tauK :
    secK (Dv := Dv) W hW ⟶ (Functor.const K).obj Γ(((V ⊓ Y : S.Opens) : Scheme.{u}), ⊤) :=
  (Cocone.whisker (preorderToOpDual K) (Scheme.Γ.mapCocone (cw pv W hW hT).op)).ι

/-- The diagram of fibre-product rings over the stage preorder. -/
@[reducible] noncomputable def rng : K ⥤ CommRingCat.{u} :=
  preorderToOpDual K ⋙ FibreProduct.diagram (sec (Dv := Dv) W hW) (tau pv W hW hT) (str (V := V))

/-- The cocone of fibre-product rings over the sections of the affine open being added. -/
@[reducible] noncomputable def rngCocone :
    rng pv W hW hT ⟶ (Functor.const K).obj Γ((Y : Scheme.{u}), ⊤) :=
  (Cocone.whisker (preorderToOpDual K)
    (FibreProduct.cocone (sec (Dv := Dv) W hW) (tau pv W hW hT) (str (V := V)))).ι

/-- The morphism of a model of the overlap to the spectrum of its sections, followed by the spectrum
of the second projection of the fibre product. -/
@[reducible] noncomputable def chart (k : K) :
    (mdl (Dv := Dv) W hW).obj (OrderDual.toDual k) ⟶
      Spec (CommRingCat.of ((rng pv W hW hT).obj k)) :=
  ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k)).toSpecΓ ≫
    Spec.map (FibreProduct.snd (str (V := V) (Y := Y))
      ((tau pv W hW hT).app (op (OrderDual.toDual k))))

variable {n : ℕ} (g : Fin n → Γ((Y : Scheme.{u}), ⊤))
  (f : ∀ k : K, Fin n → Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k), ⊤))
  (hf : ∀ (k : K) (l : Fin n), (tau pv W hW hT).app (op (OrderDual.toDual k)) (f k l) =
    str (V := V) (Y := Y) (g l))

/-- The elements of the fibre-product rings built from the chosen sections of the added affine open
and their lifts to the stages. -/
@[reducible] noncomputable def fam (k : K) (l : Fin n) : (rng pv W hW hT).obj k :=
  FibreProduct.famMk (secK (Dv := Dv) W hW) (tauK pv W hW hT) (str (V := V) (Y := Y)) g f hf k l

/-- The subalgebra is charted by the charting family. -/
@[reducible] noncomputable def pred :
    ∀ k : K, Subalgebra ℤ ((rng pv W hW hT).obj k) → Prop :=
  ChartedAt (fam pv W hW hT g f hf)

/-- The index of the extended system: pairs of a stage and a charted subalgebra of the fibre-product
ring at that stage. -/
@[reducible] noncomputable def idx : Type u :=
  StageSubalgebra (rng pv W hW hT) (pred pv W hW hT g f hf)

/-- The charting morphisms are compatible with the transition morphisms. -/
lemma chart_naturality {k k' : K} (h : k ≤ k') :
    (mdl (Dv := Dv) W hW).map (homOfLE (OrderDual.toDual_le_toDual.mpr h)) ≫
        chart pv W hW hT k =
      chart pv W hW hT k' ≫ Spec.map ((rng pv W hW hT).map (homOfLE h)) :=
  toSpecΓ_comp_SpecMap_snd_naturality (tau pv W hW hT) (str (V := V) (Y := Y)) h

/-- The first leg of the glueing: the inclusion of the models of the overlap into the stages,
reindexed onto the pairs. -/
@[reducible] noncomputable def legOpen :
    overlapDiagram (mdl (Dv := Dv) W hW) (pred pv W hW hT g f hf) ⟶
      overlapDiagram Dv (pred pv W hW hT g f hf) :=
  openInclusionLeg W hW (pred pv W hW hT g f hf)

/-- The second leg of the glueing: the charting morphism followed by the spectrum of the inclusion
of the subalgebra. -/
@[reducible] noncomputable def legSpec :
    overlapDiagram (mdl (Dv := Dv) W hW) (pred pv W hW hT g f hf) ⟶
      specDiagram (rng pv W hW hT) (pred pv W hW hT g f hf) :=
  specLeg (chart pv W hW hT) fun h ↦ chart_naturality pv W hW hT h

/-- The reindexing of the stage preorder along the projection from the index of pairs. -/
@[reducible] noncomputable def reidx :
    (idx pv W hW hT g f hf)ᵒᵈ ⥤ Kᵒᵈ :=
  (proj (F := rng pv W hW hT) (P := pred pv W hW hT g f hf)).monotone.dual.functor

/-- The cone from the open already approximated, over the stages reindexed onto the pairs. -/
@[reducible] noncomputable def coneX : Cone (overlapDiagram Dv (pred pv W hW hT g f hf)) :=
  (Cone.mk (V : Scheme.{u}) pv).whisker (reidx pv W hW hT g f hf)

/-- The cone from the overlap, over the models reindexed onto the pairs. -/
@[reducible] noncomputable def coneWp :
    Cone (overlapDiagram (mdl (Dv := Dv) W hW) (pred pv W hW hT g f hf)) :=
  (cw pv W hW hT).whisker (reidx pv W hW hT g f hf)

/-- The cone from the affine open being added, over the spectra of the distinguished subalgebras. -/
@[reducible] noncomputable def coneY :
    Cone (specDiagram (rng pv W hW hT) (pred pv W hW hT g f hf)) :=
  Cone.mk ((Y : Scheme.{u})) (coneExtend (Cone.mk (Spec Γ((Y : Scheme.{u}), ⊤))
    (specDiagramCone (rngCocone pv W hW hT) (pred pv W hW hT g f hf)))
    ((Y : Scheme.{u}).toSpecΓ))

/-- The two legs agree on the overlap, after the spectrum of the fibre product. -/
lemma keyY (a : Kᵒᵈ) {Z : Scheme.{u}}
    (m : Spec (FibreProduct.obj (str (V := V) (Y := Y)) ((tau pv W hW hT).app (op a))) ⟶ Z) :
    S.homOfLE (inf_le_right : V ⊓ Y ≤ Y) ≫ (Y : Scheme.{u}).toSpecΓ ≫
        Spec.map (FibreProduct.fst (str (V := V) (Y := Y))
          ((tau pv W hW hT).app (op a))) ≫ m =
      (overlapCone V Y pv W hW hT).app a ≫ ((mdl (Dv := Dv) W hW).obj a).toSpecΓ ≫
        Spec.map (FibreProduct.snd (str (V := V) (Y := Y))
          ((tau pv W hW hT).app (op a))) ≫ m := by
  have h1 : S.homOfLE (inf_le_right : V ⊓ Y ≤ Y) ≫ (Y : Scheme.{u}).toSpecΓ =
      ((V ⊓ Y : S.Opens) : Scheme.{u}).toSpecΓ ≫ Spec.map (str (V := V) (Y := Y)) :=
    Scheme.toSpecΓ_naturality _
  have h2 : (overlapCone V Y pv W hW hT).app a ≫ ((mdl (Dv := Dv) W hW).obj a).toSpecΓ =
      ((V ⊓ Y : S.Opens) : Scheme.{u}).toSpecΓ ≫ Spec.map ((tau pv W hW hT).app (op a)) :=
    Scheme.toSpecΓ_naturality _
  have h3 : FibreProduct.fst (str (V := V) (Y := Y)) ((tau pv W hW hT).app (op a)) ≫
        str (V := V) (Y := Y) =
      FibreProduct.snd (str (V := V) (Y := Y)) ((tau pv W hW hT).app (op a)) ≫
        (tau pv W hW hT).app (op a) := (FibreProduct.isPullback _ _).w
  have e1 : Spec.map (str (V := V) (Y := Y)) ≫
        Spec.map (FibreProduct.fst (str (V := V) (Y := Y)) ((tau pv W hW hT).app (op a))) =
      Spec.map ((tau pv W hW hT).app (op a)) ≫
        Spec.map (FibreProduct.snd (str (V := V) (Y := Y)) ((tau pv W hW hT).app (op a))) := by
    rw [← Spec.map_comp, ← Spec.map_comp, h3]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% e1]
  exact (Category.assoc _ _ _).symm

/-- The fibre-product ring at a stage is no larger than the scheme. -/
private lemma mk_rng_le [∀ a, LocallyOfFiniteType (terminal.from (Dv.obj a))]
    [IsAffine (Y : Scheme.{u})]
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a))) (k : K) :
    Cardinal.mk ((rng pv W hW hT).obj k) ≤ S.size := by
  have : CompactSpace ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k)) :=
    isCompact_iff_compactSpace.mp (hWc _)
  have : LocallyOfFiniteType (terminal.from ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k))) :=
    locallyOfFiniteType_terminal_from_opens (W (OrderDual.toDual k))
  calc Cardinal.mk ((rng pv W hW hT).obj k)
      ≤ Cardinal.mk (Γ((Y : Scheme.{u}), ⊤) ×
          Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k), ⊤)) := Cardinal.mk_subtype_le _
    _ = Cardinal.mk Γ((Y : Scheme.{u}), ⊤) *
          Cardinal.mk Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k), ⊤) := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ S.size * S.size :=
        mul_le_mul' ((Scheme.mk_globalSections_le_size _).trans (S.size_coe_opens_le Y))
          ((Scheme.mk_globalSections_le_aleph0 _).trans S.aleph0_le_size)
    _ = S.size := Cardinal.mul_eq_self S.aleph0_le_size

/-- The index of the extended system is no larger than the old index and the scheme. -/
lemma mk_idx_le [∀ a, LocallyOfFiniteType (terminal.from (Dv.obj a))] [IsAffine (Y : Scheme.{u})]
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a))) :
    Cardinal.mk (idx pv W hW hT g f hf) ≤ max (Cardinal.mk K) S.size := by
  have hsub (k : K) : Cardinal.mk {A : Subalgebra ℤ ((rng pv W hW hT).obj k) //
      pred pv W hW hT g f hf k A} ≤ S.size :=
    (Cardinal.mk_le_of_injective (f := fun A ↦ (⟨A.1, A.2.fg⟩ :
      {A : Subalgebra ℤ ((rng pv W hW hT).obj k) // A.FG}))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).trans
      ((Subalgebra.mk_fg_le ℤ _).trans (max_le S.aleph0_le_size (mk_rng_le pv W hW hT hWc k)))
  change Cardinal.mk (Σ k : K, {A : Subalgebra ℤ ((rng pv W hW hT).obj k) //
    pred pv W hW hT g f hf k A}) ≤ _
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ ↦ S.size) hsub).trans ?_
  rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.mul_le_max_of_aleph0_le_right S.aleph0_le_size

/-- The charting morphisms are open immersions, with image the union of the standard opens of the
charting family. -/
private lemma isOpenImmersion_chart_and_opensRange_eq [IsAffine (Y : Scheme.{u})]
    [CompactSpace ((V ⊓ Y : S.Opens) : Scheme.{u})]
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a)))
    (hin : ∀ l, (Y : Scheme.{u}).basicOpen (g l) ≤
      (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange)
    (haff : ∀ (k : K) (l : Fin n),
      IsAffineOpen (((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k)).basicOpen (f k l)))
    (hcov : ∀ k : K,
      ⨆ l, ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k)).basicOpen (f k l) = ⊤)
    (k : K) :
    ∃ _ : IsOpenImmersion (chart pv W hW hT k), (chart pv W hW hT k).opensRange =
      (⨆ l, PrimeSpectrum.basicOpen (fam pv W hW hT g f hf k l) :
        (Spec (CommRingCat.of ((rng pv W hW hT).obj k))).Opens) :=
  have := compactSpace_compatibleOpensDiagram_obj W hW hWc
  have := Scheme.isQuasiAffine_of_iSup_basicOpen_eq_top _ (f k) (haff k) (hcov k)
  ⟨isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd_of_basicOpen_le
      (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)) (tau pv W hW hT) (OrderDual.toDual k) g hin
      (f k) (hf k) (hcov k),
    opensRange_toSpecΓ_comp_SpecMap_snd (tau pv W hW hT) (str (V := V) (Y := Y))
      (OrderDual.toDual k) g (f k) (hf k)
      (fun l ↦ bijective_awayMap_appTop_of_basicOpen_le_opensRange
        (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)) (g l) (hin l)) (haff k) (hcov k)⟩

/-- The sections of the added affine open are the colimit of the charted subalgebras. -/
private lemma nonempty_isColimit_ringCocone_rngCocone [Nonempty K] [IsDirected K (· ≤ ·)]
    (hcolim : IsColimit (Scheme.Γ.mapCocone (cw pv W hW hT).op))
    (hft : ∀ (k : K) (l : Fin n),
      Algebra.FiniteType ℤ (Localization.Away (fam pv W hW hT g f hf k l))) :
    Nonempty (IsColimit (ringCocone (P := pred pv W hW hT g f hf) (rngCocone pv W hW hT))) := by
  have hfp : IsColimit (FibreProduct.cocone (sec (Dv := Dv) W hW) (tau pv W hW hT)
      (str (V := V) (Y := Y))) := FibreProduct.isColimitCocone _ _ _ hcolim
  refine nonempty_isColimit_ringCocone (rngCocone pv W hW hT) (fun _ _ h ↦ h.fg)
    (fun k C hC ↦ exists_isChartedSubalgebra_ge (fam pv W hW hT g f hf k) (hft k) C hC)
    (fun x ↦ ?_) fun k y z h ↦ ?_
  · obtain ⟨i, y, hy⟩ := FibreProduct.exists_app_eq hfp x
    exact ⟨OrderDual.ofDual i.unop, y, hy⟩
  · obtain ⟨i, v, hv⟩ := FibreProduct.exists_map_eq hfp y z h
    have hvv : (preorderToOpDual K).map (homOfLE (leOfHom v.unop)) = v :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    refine ⟨OrderDual.ofDual i.unop, homOfLE (leOfHom v.unop), ?_⟩
    change (FibreProduct.diagram (sec (Dv := Dv) W hW) (tau pv W hW hT)
      (str (V := V) (Y := Y))).map ((preorderToOpDual K).map
        (homOfLE (leOfHom v.unop))) y = _
    rw [hvv]
    exact hv

/-- The image of the second leg is cut out in the added affine open by the overlap. -/
private lemma preimage_opensRange_legSpec
    (hin : ∀ l, (Y : Scheme.{u}).basicOpen (g l) ≤
      (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange)
    (hgcov : (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange ≤
      ⨆ l, (Y : Scheme.{u}).basicOpen (g l))
    [∀ j, IsOpenImmersion ((legSpec pv W hW hT g f hf).app j)]
    (hr : ∀ j, ((legSpec pv W hW hT g f hf).app j).opensRange = ⨆ l, PrimeSpectrum.basicOpen
      (⟨fam pv W hW hT g f hf (stage (OrderDual.ofDual j)) l,
        (isChartedSubalgebra_sub (fam pv W hW hT g f hf) (OrderDual.ofDual j)).mem l⟩ :
          sub (OrderDual.ofDual j)))
    (j : (idx pv W hW hT g f hf)ᵒᵈ) :
    (coneY pv W hW hT g f hf).π.app j ⁻¹ᵁ ((legSpec pv W hW hT g f hf).app j).opensRange =
      Y.ι ⁻¹ᵁ V := by
  have hstep : Spec.map ((ringCocone (P := pred pv W hW hT g f hf)
      (rngCocone pv W hW hT)).ι.app (OrderDual.ofDual j)) ⁻¹ᵁ
        ((legSpec pv W hW hT g f hf).app j).opensRange = ⨆ l, PrimeSpectrum.basicOpen (g l) := by
    rw [hr j]
    exact SpecMap_preimage_iSup_basicOpen _ _
  refine (congrArg (fun U ↦ (Y : Scheme.{u}).toSpecΓ ⁻¹ᵁ U) hstep).trans
    ((Scheme.Hom.preimage_iSup _ _).trans ?_)
  simp only [Scheme.toSpecΓ_preimage_basicOpen]
  rw [le_antisymm (iSup_le hin) hgcov, Scheme.opensRange_homOfLE_inf_right]

/-- The cone from the added affine open agrees with the second leg on the overlap. -/
private lemma homOfLE_comp_coneY_app (j : (idx pv W hW hT g f hf)ᵒᵈ) :
    S.homOfLE (inf_le_right : V ⊓ Y ≤ Y) ≫ (coneY pv W hW hT g f hf).π.app j =
      (coneWp pv W hW hT g f hf).π.app j ≫ (legSpec pv W hW hT g f hf).app j := by
  rw [coneExtend_app, specDiagramCone_app, specLeg_app, ringCocone_ι_app]
  refine Eq.trans (congrArg (fun m ↦ S.homOfLE (inf_le_right : V ⊓ Y ≤ Y) ≫
    (Y : Scheme.{u}).toSpecΓ ≫ m) (Spec.map_comp _ _)) ?_
  refine Eq.trans (keyY pv W hW hT (OrderDual.toDual (stage (OrderDual.ofDual j)))
    (Spec.map (CommRingCat.ofHom ((sub (OrderDual.ofDual j)).val :
      sub (OrderDual.ofDual j) →+* (rng pv W hW hT).obj (stage (OrderDual.ofDual j)))))) ?_
  exact congrArg (fun m ↦ (coneWp pv W hW hT g f hf).π.app j ≫ m) (Category.assoc _ _ _).symm

/-- The spectrum of a charted subalgebra is of finite type over the integers. -/
private lemma locallyOfFiniteType_specDiagram_obj (j : (idx pv W hW hT g f hf)ᵒᵈ) :
    LocallyOfFiniteType (terminal.from
      ((specDiagram (rng pv W hW hT) (pred pv W hW hT g f hf)).obj j)) :=
  have : Algebra.FiniteType ℤ (sub (OrderDual.ofDual j)) :=
    (Subalgebra.fg_iff_finiteType _).mp
      (isChartedSubalgebra_sub (fam pv W hW hT g f hf) (OrderDual.ofDual j)).fg
  locallyOfFiniteType_terminal_from_spec_of_finiteType _

private lemma compactSpace_overlapDiagram_obj [∀ a, QuasiCompact (terminal.from (Dv.obj a))]
    (j : (idx pv W hW hT g f hf)ᵒᵈ) :
    CompactSpace ((overlapDiagram Dv (pred pv W hW hT g f hf)).obj j) :=
  (compactSpace_iff_quasiCompact (Dv.obj _)).mpr inferInstance

private lemma preimage_opensRange_legOpen_app ⦃j k : (idx pv W hW hT g f hf)ᵒᵈ⦄ (u : j ⟶ k) :
    (overlapDiagram Dv (pred pv W hW hT g f hf)).map u ⁻¹ᵁ
        ((legOpen pv W hW hT g f hf).app k).opensRange =
      ((legOpen pv W hW hT g f hf).app j).opensRange :=
  preimage_opensRange_openInclusionLeg (F := rng pv W hW hT) W hW (pred pv W hW hT g f hf) u

private lemma coneX_app_preimage_opensRange_legOpen (j) :
    (coneX pv W hW hT g f hf).π.app j ⁻¹ᵁ ((legOpen pv W hW hT g f hf).app j).opensRange =
      V.ι ⁻¹ᵁ Y :=
  (congrArg _ (Scheme.Opens.opensRange_ι _)).trans (hT _)

/-- The stages glued to the spectra of the charted subalgebras approximate `S`, if the glueing data
are compatible and the cone from the added affine open is a limit cone. -/
private noncomputable def approximation [Nonempty K] [IsDirected K (· ≤ ·)]
    [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
    [∀ a, LocallyOfFiniteType (terminal.from (Dv.obj a))]
    [∀ a, QuasiCompact (terminal.from (Dv.obj a))]
    (hS : V ⊔ Y = ⊤) (hpv : IsLimit (Cone.mk (V : Scheme.{u}) pv))
    (hwlim : IsLimit (cw pv W hW hT))
    (hft : ∀ (k : K) (l : Fin n),
      Algebra.FiniteType ℤ (Localization.Away (fam pv W hW hT g f hf k l)))
    [∀ j, IsOpenImmersion ((legSpec pv W hW hT g f hf).app j)]
    (hbeta : ∀ ⦃j k : (idx pv W hW hT g f hf)ᵒᵈ⦄ (u : j ⟶ k),
      (specDiagram (rng pv W hW hT) (pred pv W hW hT g f hf)).map u ⁻¹ᵁ
          ((legSpec pv W hW hT g f hf).app k).opensRange =
            ((legSpec pv W hW hT g f hf).app j).opensRange)
    (hYr : ∀ j, (coneY pv W hW hT g f hf).π.app j ⁻¹ᵁ
      ((legSpec pv W hW hT g f hf).app j).opensRange = Y.ι ⁻¹ᵁ V)
    (hYlim : IsLimit (coneY pv W hW hT g f hf)) :
    Scheme.FiniteTypeApproximation Dv S V pv :=
  have : Nonempty (idx pv W hW hT g f hf) := nonempty_isChartedSubalgebra _ _ hft
  have : IsDirected (idx pv W hW hT g f hf) (· ≤ ·) := isDirected_isChartedSubalgebra _ _ hft
  have hcof (k : K) : ∃ j : idx pv W hW hT g f hf, k ≤ proj j :=
    exists_le_proj_isChartedSubalgebra _ _ hft k
  have hX : IsLimit (coneX pv W hW hT g f hf) := isLimitWhiskerOfCofinal proj hcof hpv
  have hWlim : IsLimit (coneWp pv W hW hT g f hf) := isLimitWhiskerOfCofinal proj hcof hwlim
  have halpha := preimage_opensRange_legOpen_app pv W hW hT g f hf
  have hXW (j) := (overlapCone_app_comp_ι V Y pv W hW hT ((reidx pv W hW hT g f hf).obj j)).symm
  have hYW := homOfLE_comp_coneY_app pv W hW hT g f hf
  have := locallyOfFiniteType_specDiagram_obj pv W hW hT g f hf
  have := compactSpace_overlapDiagram_obj pv W hW hT g f hf
  { indexType := idx pv W hW hT g f hf
    index := proj (F := rng pv W hW hT) (P := pred pv W hW hT g f hf)
    ambient := gluePairFunctor (legOpen pv W hW hT g f hf) (legSpec pv W hW hT g f hf)
    openPart := overlapDiagram Dv (pred pv W hW hT g f hf)
    inclusion := gluePairFunctorInl _ _
    comparison := Iso.refl _
    ambientCone := gluePairFunctorCone _ _ V Y (coneX pv W hW hT g f hf).π
      (coneY pv W hW hT g f hf).π (coneWp pv W hW hT g f hf).π hXW hYW hS
    openCone := (coneX pv W hW hT g f hf).π
    transition_affine := fun u ↦ isAffineHom_gluePairFunctor_map _ _ halpha hbeta u
    locallyOfFiniteType := fun j ↦ locallyOfFiniteType_terminal_from_gluePairFunctor_obj _ _ j
    quasiCompact := fun j ↦ quasiCompact_terminal_from_gluePairFunctor_obj _ _ j
    inclusion_isOpenImmersion := fun j ↦ isOpenImmersion_gluePairFunctorInl_app _ _ j
    transition_isPullback := fun u ↦ isPullback_gluePairFunctorInl_app _ _ hbeta u
    ambientCone_isLimit := isLimitGluePairFunctorCone _ _ V Y _ _ _ hXW hYW hS halpha hbeta
      (coneX_app_preimage_opensRange_legOpen pv W hW hT g f hf) hYr hX hYlim hWlim
    openCone_isLimit := hX
    inclusion_compatibility := fun j ↦ ι_gluePairFunctorCone_app_left _ _ V Y _ _ _ hXW hYW hS j
    comparison_compatibility := fun _ ↦ Category.comp_id _ }

include hf in
/-- A scheme covered by a quasi-compact open `V` approximated by a directed system of finite type
and an affine open has a cofinal approximation, given a charting family of the overlap (compare
[Stacks, Tag 07RN]). Its index is no larger than the old index and the scheme. -/
theorem exists_approximation_card_le [Nonempty K] [IsDirected K (· ≤ ·)]
    [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
    [∀ a, LocallyOfFiniteType (terminal.from (Dv.obj a))]
    [∀ a, QuasiCompact (terminal.from (Dv.obj a))] [IsAffine (Y : Scheme.{u})]
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a)))
    (hS : V ⊔ Y = ⊤) (hpv : IsLimit (Cone.mk (V : Scheme.{u}) pv))
    (hwlim : IsLimit (cw pv W hW hT))
    (hcolim : IsColimit (Scheme.Γ.mapCocone (cw pv W hW hT).op))
    (hin : ∀ l, (Y : Scheme.{u}).basicOpen (g l) ≤
      (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange)
    (hgcov : (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange ≤
      ⨆ l, (Y : Scheme.{u}).basicOpen (g l))
    (hfmap : ∀ {k k' : K} (u : k ⟶ k') (l : Fin n), (secK (Dv := Dv) W hW).map u (f k l) = f k' l)
    (haff : ∀ (k : K) (l : Fin n),
      IsAffineOpen (((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k)).basicOpen (f k l)))
    (hcov : ∀ k : K,
      ⨆ l, ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k)).basicOpen (f k l) = ⊤) :
    ∃ A : Scheme.FiniteTypeApproximation Dv S V pv,
      A.IsCofinal ∧ Cardinal.mk A.indexType ≤ max (Cardinal.mk K) S.size := by
  have := compactSpace_compatibleOpensDiagram_obj W hW hWc
  have : CompactSpace ((V ⊓ Y : S.Opens) : Scheme.{u}) := Scheme.compactSpace_of_isLimit _ _ hwlim
  have (a : Kᵒᵈ) : LocallyOfFiniteType (terminal.from ((mdl (Dv := Dv) W hW).obj a)) :=
    locallyOfFiniteType_terminal_from_opens (W a)
  choose hoi hrange using isOpenImmersion_chart_and_opensRange_eq pv W hW hT g f hf hWc hin haff
    hcov
  have hrU (k : K) (l : Fin n) := (le_iSup (fun l ↦ (PrimeSpectrum.basicOpen
    (fam pv W hW hT g f hf k l) : (Spec (CommRingCat.of ((rng pv W hW hT).obj k))).Opens)) l).trans
      (hrange k).ge
  have hft := finiteType_localization_away_charting (Dw := mdl (Dv := Dv) W hW)
    (fun k ↦ ((rng pv W hW hT).obj k)) (chart pv W hW hT) hoi (fam pv W hW hT g f hf) hrU
  have hnat {k k' : K} (h : k ≤ k') := chart_naturality pv W hW hT h
  have := isOpenImmersion_specLeg_app (fam pv W hW hT g f hf) (chart pv W hW hT) hnat hrU
    fun k ↦ (hrange k).le
  have hbeta := preimage_opensRange_specLeg (fam pv W hW hT g f hf) (chart pv W hW hT) hnat hrU
    (fun k ↦ (hrange k).le) fun h l ↦ FibreProduct.diagramMap_famMk (secK (Dv := Dv) W hW)
      (tauK pv W hW hT) (str (V := V) (Y := Y)) g f hf hfmap (homOfLE h) l
  have hYr := preimage_opensRange_legSpec pv W hW hT g f hf hin hgcov
    (opensRange_specLeg_app (fam pv W hW hT g f hf) (chart pv W hW hT) hnat hrU fun k ↦
      (hrange k).le)
  obtain ⟨hcol⟩ := nonempty_isColimit_ringCocone_rngCocone pv W hW hT g f hf hcolim hft
  have hYlim : IsLimit (coneY pv W hW hT g f hf) :=
    isLimitConeExtend (isLimitSpecDiagramCone _ _ hcol) (asIso ((Y : Scheme.{u}).toSpecΓ))
  exact ⟨approximation pv W hW hT g f hf hS hpv hwlim hft hbeta hYr hYlim,
    exists_le_proj_isChartedSubalgebra (rng pv W hW hT) (fam pv W hW hT g f hf) hft,
    mk_idx_le pv W hW hT g f hf hWc⟩

end DCAG.GluedStep

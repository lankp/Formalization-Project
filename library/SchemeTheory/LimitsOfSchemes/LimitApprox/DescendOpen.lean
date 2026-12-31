/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApprox/DescendOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.CompatibleOpens
public import SchemeTheory.LimitsOfSchemes.Reindex

/-!
# Descending a quasi-compact open to a finite stage of an affine-transition limit

Let `D : Iᵒᵈ ⥤ Scheme` be a directed inverse system of schemes with affine transition morphisms, let
`S` be a quasi-separated scheme, let `U ⊆ S` be a quasi-compact open realized as the inverse limit
of `D`, and let `W ⊆ S` be a further quasi-compact open.

## Main results

* `AlgebraicGeometry.isLimitCompatibleOpensCone` is the general statement: the restriction of a
  *limiting* cone over a cofiltered diagram of schemes to a transition-compatible family of opens is
  again limiting.
* `AlgebraicGeometry.exists_stage_preimage_eq_inf` is the descent step itself.
* `AlgebraicGeometry.laterStages`, `AlgebraicGeometry.laterDiagram`,
  `AlgebraicGeometry.laterPreimage` reindex onto the stages above the one produced, and
  `AlgebraicGeometry.isLimitLaterCompatibleOpensCone` identifies `U ⊓ W` as the inverse limit of the
  resulting system of opens.
* `AlgebraicGeometry.isLocallyNoetherian_of_locallyOfFiniteType_terminal` records that a scheme
  locally of finite type over the terminal scheme is locally Noetherian, hence quasi-separated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v w u

namespace AlgebraicGeometry

attribute [local instance] IsCofiltered.isConnected DCAG.Order.isDirected_Ici

/-! ### Limiting restricted cones -/

section CompatibleOpens

variable {J : Type w} [Category.{v} J] {D : J ⥤ Scheme.{u}} {c : Cone D}

/-- The restriction of a limiting cone over a cofiltered diagram to a compatible family of opens
`V j` cutting `U` out of the vertex is limiting: `U` is the inverse limit of the `V j`. -/
noncomputable def isLimitCompatibleOpensCone [IsCofiltered J] (hc : IsLimit c)
    (V : ∀ j, (D.obj j).Opens) (hV : ∀ ⦃j k : J⦄ (f : j ⟶ k), D.map f ⁻¹ᵁ V k = V j)
    (U : c.pt.Opens) (hU : ∀ j, c.π.app j ⁻¹ᵁ V j = U) :
    IsLimit (compatibleOpensCone D c V hV U hU) :=
  isLimitOfIsPullbackOfIsConnected
    (F := compatibleOpensDiagram D V hV)
    { app := fun j ↦ (V j).ι
      naturality := fun {_ _} f ↦ Scheme.Hom.resLE_comp_ι (D.map f) (hV f).ge }
    _ c
    { hom := U.ι
      w := fun j ↦ (Scheme.Hom.resLE_comp_ι (c.π.app j) (hU j).ge).symm }
    (fun j ↦ IsOpenImmersion.isPullback _ _ _ _
      (Scheme.Hom.resLE_comp_ι (c.π.app j) (hU j).ge).symm (by simpa using hU j))
    hc

end CompatibleOpens

/-! ### Stages of a finite-type system -/

/-- A scheme locally of finite type over the terminal scheme is locally Noetherian. -/
lemma isLocallyNoetherian_of_locallyOfFiniteType_terminal (X : Scheme.{u})
    [LocallyOfFiniteType (terminal.from X)] : IsLocallyNoetherian X := by
  let e := specULiftZIsTerminal.{u}.uniqueUpToIso terminalIsTerminal
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  exact LocallyOfFiniteType.isLocallyNoetherian (terminal.from X ≫ e.inv)

/-- A scheme locally of finite type over the terminal scheme is quasi-separated. -/
lemma quasiSeparatedSpace_of_locallyOfFiniteType_terminal (X : Scheme.{u})
    [LocallyOfFiniteType (terminal.from X)] : QuasiSeparatedSpace X :=
  have := isLocallyNoetherian_of_locallyOfFiniteType_terminal X
  inferInstance

/-! ### Descending a quasi-compact open to a finite stage -/

section Descend

variable {I : Type u} [Preorder I] (D : Iᵒᵈ ⥤ Scheme.{u})

/-- Let a quasi-compact open `U ⊆ S` of a quasi-separated scheme be the inverse limit of a directed
system with affine transition morphisms, and let `W ⊆ S` be a quasi-compact open. Then `U ⊓ W` is
the inverse image of a quasi-compact open of some stage. -/
theorem exists_stage_preimage_eq_inf [Nonempty I] [IsDirected I (· ≤ ·)]
    [∀ {i j : Iᵒᵈ} (f : i ⟶ j), IsAffineHom (D.map f)]
    {S : Scheme.{u}} [QuasiSeparatedSpace S] (U : S.Opens)
    [CompactSpace U] (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) (W : S.Opens) (hW : IsCompact (W : Set S)) :
    ∃ (i : I) (V : (D.obj (OrderDual.toDual i)).Opens),
      IsCompact (V : Set (D.obj (OrderDual.toDual i))) ∧
        p.app (OrderDual.toDual i) ⁻¹ᵁ V = U.ι ⁻¹ᵁ W := by
  have hUc : IsCompact (U : Set S) := isCompact_iff_compactSpace.mpr ‹_›
  have hinter : IsCompact ((W : Set S) ∩ (U : Set S)) :=
    QuasiSeparatedSpace.inter_isCompact _ _ W.2 hW U.2 hUc
  have hpre : IsCompact ((U.ι ⁻¹ᵁ W : (U : Scheme.{u}).Opens) : Set (U : Scheme.{u})) := by
    rw [show ((U.ι ⁻¹ᵁ W : (U : Scheme.{u}).Opens) : Set (U : Scheme.{u}))
        = U.ι.base ⁻¹' (W : Set S) from rfl,
      U.ι.isOpenEmbedding.isEmbedding.isCompact_iff, Set.image_preimage_eq_inter_range]
    simpa using hinter
  obtain ⟨i, V, hVc, hV⟩ := exists_preimage_eq D (Cone.mk (U : Scheme.{u}) p) hp _ hpre
  exact ⟨OrderDual.ofDual i, V, hVc, hV⟩

/-- The stages of a directed system above a given stage `i₀`, with the inclusion as a monotone
map. -/
def laterStages (i₀ : I) : ↥(Set.Ici i₀) →o I := ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- The reindexing onto the stages above `i₀` is cofinal. -/
lemma exists_le_laterStages [IsDirected I (· ≤ ·)] (i₀ : I) (i : I) :
    ∃ k, i ≤ laterStages i₀ k := by
  obtain ⟨c, hic, h0c⟩ := directed_of (· ≤ ·) i i₀
  exact ⟨⟨c, h0c⟩, hic⟩

/-- A directed system restricted to the stages above `i₀`. -/
noncomputable abbrev laterDiagram (i₀ : I) : (↥(Set.Ici i₀))ᵒᵈ ⥤ Scheme.{u} :=
  (laterStages i₀).monotone.dual.functor ⋙ D

/-- The transition morphism from a stage above `i₀` down to `i₀`. -/
def laterStageHom {i₀ : I} (k : (↥(Set.Ici i₀))ᵒᵈ) :
    (laterStages i₀).monotone.dual.functor.obj k ⟶ OrderDual.toDual i₀ :=
  homOfLE (OrderDual.toDual_le_toDual.mpr (OrderDual.ofDual k).2)

/-- The inverse images at the later stages of an open given at the stage `i₀`. -/
noncomputable def laterPreimage {i₀ : I} (V₀ : (D.obj (OrderDual.toDual i₀)).Opens)
    (k : (↥(Set.Ici i₀))ᵒᵈ) : ((laterDiagram D i₀).obj k).Opens :=
  D.map (laterStageHom k) ⁻¹ᵁ V₀

/-- The family `AlgebraicGeometry.laterPreimage` is compatible with the transition morphisms. -/
lemma laterPreimage_compatible {i₀ : I} (V₀ : (D.obj (OrderDual.toDual i₀)).Opens)
    ⦃k l : (↥(Set.Ici i₀))ᵒᵈ⦄ (f : k ⟶ l) :
    (laterDiagram D i₀).map f ⁻¹ᵁ laterPreimage D V₀ l = laterPreimage D V₀ k := by
  change D.map ((laterStages i₀).monotone.dual.functor.map f) ⁻¹ᵁ
    (D.map (laterStageHom l) ⁻¹ᵁ V₀) = D.map (laterStageHom k) ⁻¹ᵁ V₀
  rw [← Scheme.Hom.comp_preimage, ← D.map_comp,
    Subsingleton.elim ((laterStages i₀).monotone.dual.functor.map f ≫ laterStageHom l)
      (laterStageHom k)]

/-- Each member of the family `AlgebraicGeometry.laterPreimage` is quasi-compact. -/
lemma isCompact_laterPreimage [∀ {i j : Iᵒᵈ} (f : i ⟶ j), IsAffineHom (D.map f)]
    {i₀ : I} (V₀ : (D.obj (OrderDual.toDual i₀)).Opens)
    (hV₀ : IsCompact (V₀ : Set (D.obj (OrderDual.toDual i₀))))
    (k : (↥(Set.Ici i₀))ᵒᵈ) :
    IsCompact ((laterPreimage D V₀ k : ((laterDiagram D i₀).obj k).Opens) :
      Set ((laterDiagram D i₀).obj k)) :=
  QuasiCompact.isCompact_preimage (f := D.map (laterStageHom k)) _ V₀.2 hV₀

/-- The legs of the restricted cone all cut out the same open of `U`. -/
lemma laterPreimage_preimage_eq {S : Scheme.{u}} (U : S.Opens)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D) {i₀ : I}
    (V₀ : (D.obj (OrderDual.toDual i₀)).Opens) {T : (U : Scheme.{u}).Opens}
    (hT : p.app (OrderDual.toDual i₀) ⁻¹ᵁ V₀ = T) (k : (↥(Set.Ici i₀))ᵒᵈ) :
    ((Cone.mk (U : Scheme.{u}) p).whisker
      (laterStages i₀).monotone.dual.functor).π.app k ⁻¹ᵁ laterPreimage D V₀ k = T := by
  have hn : p.app ((laterStages i₀).monotone.dual.functor.obj k) ≫ D.map (laterStageHom k) =
      p.app (OrderDual.toDual i₀) :=
    ((Category.id_comp _).symm.trans (p.naturality (laterStageHom k))).symm
  change p.app ((laterStages i₀).monotone.dual.functor.obj k) ⁻¹ᵁ
    (D.map (laterStageHom k) ⁻¹ᵁ V₀) = T
  rw [← Scheme.Hom.comp_preimage, hn, hT]

/-- If an open `V₀` of the stage `i₀` cuts the open `T` out of the limit `U`, then `T` is the
inverse limit of the family `AlgebraicGeometry.laterPreimage D V₀`. -/
noncomputable def isLimitLaterCompatibleOpensCone [IsDirected I (· ≤ ·)]
    {S : Scheme.{u}} (U : S.Opens)
    (p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (U : Scheme.{u}) p)) {i₀ : I}
    (V₀ : (D.obj (OrderDual.toDual i₀)).Opens) {T : (U : Scheme.{u}).Opens}
    (hT : p.app (OrderDual.toDual i₀) ⁻¹ᵁ V₀ = T) :
    IsLimit (compatibleOpensCone (laterDiagram D i₀)
      ((Cone.mk (U : Scheme.{u}) p).whisker (laterStages i₀).monotone.dual.functor)
      (laterPreimage D V₀) (laterPreimage_compatible D V₀) T
      (laterPreimage_preimage_eq D U p V₀ hT)) :=
  have : ((laterStages i₀).monotone.dual.functor).Initial :=
    initial_dual_functor_of_cofinal _ (exists_le_laterStages i₀)
  isLimitCompatibleOpensCone
    ((Functor.Initial.isLimitWhiskerEquiv
      (laterStages i₀).monotone.dual.functor _).symm hp) _ _ _ _

end Descend

end AlgebraicGeometry

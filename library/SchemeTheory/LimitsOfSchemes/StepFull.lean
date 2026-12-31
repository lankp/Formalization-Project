/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepFull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.LimitApprox.DescendOpen
public import SchemeTheory.LimitsOfSchemes.Step

/-!
# Approximation of a scheme with one more affine open

Let `S` be a quasi-separated scheme covered by an affine open and a quasi-compact open `V` that is
the limit of a directed system of schemes of finite type with affine transition morphisms. Then the
system extends to one that approximates `S`: the single-affine case of [Stacks, Tag 07RN].

## Main results

* `AlgebraicGeometry.exists_finiteTypeApproximation_of_sup_affine_card_le`: the approximation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG DCAG.GluedStep DCAG.StageSubalgebra

universe u

namespace AlgebraicGeometry

attribute [local instance] Scheme.FiniteTypeApproximation.indexPreorder
  Scheme.FiniteTypeApproximation.indexNonempty Scheme.FiniteTypeApproximation.indexDirected

section Pushdown

variable {K : Type u} [Preorder K] {Dv : Kᵒᵈ ⥤ Scheme.{u}} (W : ∀ a, (Dv.obj a).Opens)
  (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a) (k₁ : K)

/-- A compatible family of opens, restricted to the stages above one of them. -/
@[reducible] noncomputable def laterW (a : (↥(Set.Ici k₁))ᵒᵈ) :
    ((laterDiagram Dv k₁).obj a).Opens :=
  W ((laterStages k₁).monotone.dual.functor.obj a)

include hW in
/-- The restricted family is again compatible. -/
lemma laterW_compatible ⦃a b : (↥(Set.Ici k₁))ᵒᵈ⦄ (v : a ⟶ b) :
    (laterDiagram Dv k₁).map v ⁻¹ᵁ laterW W k₁ b = laterW W k₁ a := hW _

/-- The base point of an upper set is below all its elements. -/
lemma bot_le_Ici (k : ↥(Set.Ici k₁)) : (⟨k₁, le_rfl⟩ : ↥(Set.Ici k₁)) ≤ k := k.2

/-- The models of the overlap over the shrunk index. -/
@[reducible] noncomputable def laterMdl : (↥(Set.Ici k₁))ᵒᵈ ⥤ Scheme.{u} :=
  mdl (Dv := laterDiagram Dv k₁) (laterW W k₁) (laterW_compatible W hW k₁)

/-- The transition morphisms of the models of the overlap over the shrunk index are affine. -/
instance isAffineHom_laterMdl_map [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
    {a b : (↥(Set.Ici k₁))ᵒᵈ} (v : a ⟶ b) : IsAffineHom ((laterMdl W hW k₁).map v) :=
  isAffineHom_compatibleOpensDiagram_map _ (laterW_compatible W hW k₁) v

variable {n : ℕ} (f₁ : Fin n → Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁), ⊤))

/-- The charting family at one stage, pushed to every later stage along the transition morphisms. -/
@[reducible] noncomputable def laterFam (k : ↥(Set.Ici k₁)) (l : Fin n) :
    Γ((laterMdl W hW k₁).obj (OrderDual.toDual k), ⊤) :=
  DCAG.transportedFam (secK (Dv := laterDiagram Dv k₁) (laterW W k₁)
    (laterW_compatible W hW k₁)) ⟨k₁, le_rfl⟩ (bot_le_Ici k₁) f₁ k l

/-- The standard open of the pushed family is the inverse image of the standard open at the one
stage. -/
lemma basicOpen_laterFam (k : ↥(Set.Ici k₁)) (l : Fin n) :
    ((laterMdl W hW k₁).obj (OrderDual.toDual k)).basicOpen (laterFam W hW k₁ f₁ k l) =
      (laterMdl W hW k₁).map
          (homOfLE (OrderDual.toDual_le_toDual.mpr (bot_le_Ici k₁ k))) ⁻¹ᵁ
        ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁)).basicOpen (f₁ l) :=
  (Scheme.preimage_basicOpen_top ((laterMdl W hW k₁).map
    (homOfLE (OrderDual.toDual_le_toDual.mpr (bot_le_Ici k₁ k)))) (f₁ l)).symm

/-- The standard opens of the pushed charting family are affine. -/
lemma isAffineOpen_basicOpen_laterFam [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
    (haff₁ : ∀ l, IsAffineOpen
      (((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁)).basicOpen (f₁ l)))
    (k : ↥(Set.Ici k₁)) (l : Fin n) :
    IsAffineOpen (((laterMdl W hW k₁).obj (OrderDual.toDual k)).basicOpen
      (laterFam W hW k₁ f₁ k l)) :=
  Eq.mpr (congrArg IsAffineOpen (basicOpen_laterFam W hW k₁ f₁ k l))
    (@IsAffineOpen.preimage _ _ _ (haff₁ l) ((laterMdl W hW k₁).map
      (homOfLE (OrderDual.toDual_le_toDual.mpr (bot_le_Ici k₁ k))))
      (isAffineHom_laterMdl_map W hW k₁ _))

/-- The standard opens of the pushed charting family cover the model. -/
lemma iSup_basicOpen_laterFam_eq_top
    (hcov₁ : ⨆ l, ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁)).basicOpen (f₁ l) = ⊤)
    (k : ↥(Set.Ici k₁)) :
    ⨆ l, ((laterMdl W hW k₁).obj (OrderDual.toDual k)).basicOpen
      (laterFam W hW k₁ f₁ k l) = ⊤ := by
  refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
  have hx : ((laterMdl W hW k₁).map
      (homOfLE (OrderDual.toDual_le_toDual.mpr (bot_le_Ici k₁ k)))).base x ∈
      (⊤ : ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁)).Opens) := trivial
  rw [← hcov₁] at hx
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp hx
  exact ⟨l, (basicOpen_laterFam W hW k₁ f₁ k l).ge hl⟩

end Pushdown

section LaterCone

variable {K : Type u} [Preorder K] [Nonempty K] [IsDirected K (· ≤ ·)]
  {Dv : Kᵒᵈ ⥤ Scheme.{u}} [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
  {S : Scheme.{u}} {V Y : S.Opens}
  (pv : (Functor.const Kᵒᵈ).obj (V : Scheme.{u}) ⟶ Dv)
  (W : ∀ a, (Dv.obj a).Opens)
  (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a)
  (hT : ∀ a, pv.app a ⁻¹ᵁ W a = V.ι ⁻¹ᵁ Y) (k₁ : K)

/-- The given cone over the stages, restricted to the stages above `k₁`. -/
@[reducible] noncomputable def laterPv :
    (Functor.const ((↥(Set.Ici k₁))ᵒᵈ)).obj (V : Scheme.{u}) ⟶ laterDiagram Dv k₁ :=
  ((Cone.mk (V : Scheme.{u}) pv).whisker (laterStages k₁).monotone.dual.functor).π

omit [Nonempty K] [IsDirected K (· ≤ ·)] [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)] in
include hT in
/-- The restricted family still cuts the overlap out of the vertex. -/
lemma laterT (a : (↥(Set.Ici k₁))ᵒᵈ) :
    (laterPv pv k₁).app a ⁻¹ᵁ laterW W k₁ a = V.ι ⁻¹ᵁ Y := hT _

include hT in
/-- The limiting cone over the models of the overlap, restricted. -/
noncomputable def isLimitLaterCw (hovl : IsLimit (cw pv W hW hT)) :
    IsLimit (cw (laterPv pv k₁) (laterW W k₁) (laterW_compatible W hW k₁)
      (laterT pv W hT k₁)) :=
  have : IsDirected ↥(Set.Ici k₁) (· ≤ ·) := DCAG.Order.isDirected_Ici k₁
  isLimitWhiskerOfCofinal (laterStages k₁) (exists_le_laterStages k₁) hovl

include hT in
/-- The sections of the overlap are the filtered colimit of the sections of its models over the
stages above `k₁` (compare [Stacks, Tag 01Z0]). -/
noncomputable def isColimitΓMapCoconeLaterCw (hovl : IsLimit (cw pv W hW hT))
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a)))
    (hqs : ∀ a : Kᵒᵈ, QuasiSeparatedSpace (Dv.obj a)) :
    IsColimit (Scheme.Γ.mapCocone (cw (laterPv pv k₁) (laterW W k₁)
      (laterW_compatible W hW k₁) (laterT pv W hT k₁)).op) :=
  have : IsDirected ↥(Set.Ici k₁) (· ≤ ·) := DCAG.Order.isDirected_Ici k₁
  have : ∀ a, CompactSpace ((laterMdl W hW k₁).obj a) :=
    compactSpace_compatibleOpensDiagram_obj _ (laterW_compatible W hW k₁) fun _ ↦ hWc _
  have : ∀ a, QuasiSeparatedSpace ((laterMdl W hW k₁).obj a) :=
    quasiSeparatedSpace_compatibleOpensDiagram_obj _ (laterW_compatible W hW k₁) fun _ ↦ hqs _
  (nonempty_isColimit_Γ_mapCocone _ _ (isLimitLaterCw pv W hW hT k₁ hovl)).some

end LaterCone

section LaterFam

/-- The pushed charting family still lifts the chosen sections of the affine open. -/
lemma tau_laterFam {K : Type u} [Preorder K] {Dv : Kᵒᵈ ⥤ Scheme.{u}}
    {S : Scheme.{u}} {V Y : S.Opens}
    (pv : (Functor.const Kᵒᵈ).obj (V : Scheme.{u}) ⟶ Dv)
    (W : ∀ a, (Dv.obj a).Opens)
    (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a)
    (hT : ∀ a, pv.app a ⁻¹ᵁ W a = V.ι ⁻¹ᵁ Y) (k₁ : K) {n : ℕ}
    (g : Fin n → Γ((Y : Scheme.{u}), ⊤))
    (f₁ : Fin n → Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁), ⊤))
    (hf₁ : ∀ l, (tau pv W hW hT).app (op (OrderDual.toDual k₁)) (f₁ l) =
      str (V := V) (Y := Y) (g l))
    (k : ↥(Set.Ici k₁)) (l : Fin n) :
    (tau (laterPv pv k₁) (laterW W k₁) (laterW_compatible W hW k₁)
          (laterT pv W hT k₁)).app (op (OrderDual.toDual k)) (laterFam W hW k₁ f₁ k l) =
      str (V := V) (Y := Y) (g l) :=
  (DCAG.app_transportedFam (secK (Dv := laterDiagram Dv k₁) (laterW W k₁)
    (laterW_compatible W hW k₁)) ⟨k₁, le_rfl⟩ (bot_le_Ici k₁) f₁
    (tauK (laterPv pv k₁) (laterW W k₁) (laterW_compatible W hW k₁)
      (laterT pv W hT k₁)) k l).trans (hf₁ l)

/-- The pushed charting family is stagewise compatible. -/
lemma map_laterFam {K : Type u} [Preorder K] {Dv : Kᵒᵈ ⥤ Scheme.{u}}
    (W : ∀ a, (Dv.obj a).Opens)
    (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a) (k₁ : K) {n : ℕ}
    (f₁ : Fin n → Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁), ⊤))
    ⦃k k' : ↥(Set.Ici k₁)⦄ (u : k ⟶ k') (l : Fin n) :
    (secK (Dv := laterDiagram Dv k₁) (laterW W k₁) (laterW_compatible W hW k₁)).map u
        (laterFam W hW k₁ f₁ k l) = laterFam W hW k₁ f₁ k' l :=
  DCAG.map_transportedFam (secK (Dv := laterDiagram Dv k₁) (laterW W k₁)
    (laterW_compatible W hW k₁)) ⟨k₁, le_rfl⟩ (bot_le_Ici k₁) f₁ u l

end LaterFam

/-- An approximation over the stages above one of them yields one over the whole system. -/
private lemma exists_approximation_of_laterStages {K : Type u} [Preorder K]
    [IsDirected K (· ≤ ·)] {D : Kᵒᵈ ⥤ Scheme.{u}} (k₁ : K) {S : Scheme.{u}} {V : S.Opens}
    {p : (Functor.const Kᵒᵈ).obj (V : Scheme.{u}) ⟶ D}
    (h : ∃ A : Scheme.FiniteTypeApproximation (laterDiagram D k₁) S V (laterPv p k₁),
      A.IsCofinal ∧ Cardinal.mk A.indexType ≤ max (Cardinal.mk ↥(Set.Ici k₁)) S.size) :
    ∃ A : Scheme.FiniteTypeApproximation D S V p,
      A.IsCofinal ∧ Cardinal.mk A.indexType ≤ max (Cardinal.mk K) S.size :=
  let ⟨A, hA, hcard⟩ := h
  ⟨A.ofWhisker (laterStages k₁),
    exists_le_comp A.index (laterStages k₁) hA (exists_le_laterStages k₁),
    hcard.trans (max_le_max (Cardinal.mk_subtype_le _) le_rfl)⟩

/-- The approximation of `S` from a charting family at a single stage, with an index no larger than
the old index and the scheme. -/
theorem exists_approximation_of_lateStage_card_le {K : Type u} [Preorder K]
    [IsDirected K (· ≤ ·)]
    {Dv : Kᵒᵈ ⥤ Scheme.{u}} [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
    [∀ a, LocallyOfFiniteType (terminal.from (Dv.obj a))]
    [∀ a, QuasiCompact (terminal.from (Dv.obj a))]
    {S : Scheme.{u}} {V Y : S.Opens} [IsAffine (Y : Scheme.{u})]
    (pv : (Functor.const Kᵒᵈ).obj (V : Scheme.{u}) ⟶ Dv)
    (W : ∀ a, (Dv.obj a).Opens)
    (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a)
    (hT : ∀ a, pv.app a ⁻¹ᵁ W a = V.ι ⁻¹ᵁ Y)
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a)))
    (hqs : ∀ a : Kᵒᵈ, QuasiSeparatedSpace (Dv.obj a))
    (hS : V ⊔ Y = ⊤)
    (hpv : IsLimit (Cone.mk (V : Scheme.{u}) pv))
    (hovl : IsLimit (cw pv W hW hT))
    {n : ℕ} (g : Fin n → Γ((Y : Scheme.{u}), ⊤))
    (hin : ∀ l, (Y : Scheme.{u}).basicOpen (g l) ≤
      (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange)
    (hgcov : (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)).opensRange ≤
      ⨆ l, (Y : Scheme.{u}).basicOpen (g l))
    (k₁ : K) (f₁ : Fin n → Γ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁), ⊤))
    (hf₁ : ∀ l, (tau pv W hW hT).app (op (OrderDual.toDual k₁)) (f₁ l) =
      str (V := V) (Y := Y) (g l))
    (haff₁ : ∀ l, IsAffineOpen
      (((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁)).basicOpen (f₁ l)))
    (hcov₁ : ⨆ l, ((mdl (Dv := Dv) W hW).obj (OrderDual.toDual k₁)).basicOpen (f₁ l) = ⊤) :
    ∃ A : Scheme.FiniteTypeApproximation Dv S V pv,
      A.IsCofinal ∧ Cardinal.mk A.indexType ≤ max (Cardinal.mk K) S.size := by
  have hdir₂ : IsDirected ↥(Set.Ici k₁) (· ≤ ·) := DCAG.Order.isDirected_Ici k₁
  have hpv₂ : IsLimit (Cone.mk (V : Scheme.{u}) (laterPv pv k₁)) :=
    isLimitWhiskerOfCofinal (laterStages k₁) (exists_le_laterStages k₁) hpv
  refine exists_approximation_of_laterStages k₁ ?_
  exact DCAG.GluedStep.exists_approximation_card_le (laterPv pv k₁)
    (laterW W k₁) (laterW_compatible W hW k₁) (laterT pv W hT k₁) g
    (laterFam W hW k₁ f₁) (tau_laterFam pv W hW hT k₁ g f₁ hf₁) (fun a ↦ hWc _) hS
    hpv₂ (isLimitLaterCw pv W hW hT k₁ hovl)
    (isColimitΓMapCoconeLaterCw pv W hW hT k₁ hovl hWc hqs)
    hin hgcov (fun u l ↦ map_laterFam W hW k₁ f₁ u l)
    (isAffineOpen_basicOpen_laterFam W hW k₁ f₁ haff₁)
    (iSup_basicOpen_laterFam_eq_top W hW k₁ f₁ hcov₁)

/-- A directed system of finite-type schemes with limit a quasi-compact open `V` of `S` extends to a
system approximating `S`, if the overlap of `V` with an affine open `Y` comes from quasi-compact
opens of all stages and `V` and `Y` cover `S`. -/
private lemma exists_approximation_of_isCompact {K : Type u} [Preorder K] [Nonempty K]
    [IsDirected K (· ≤ ·)]
    {Dv : Kᵒᵈ ⥤ Scheme.{u}} [∀ {a b : Kᵒᵈ} (v : a ⟶ b), IsAffineHom (Dv.map v)]
    [∀ a, LocallyOfFiniteType (terminal.from (Dv.obj a))]
    [∀ a, QuasiCompact (terminal.from (Dv.obj a))]
    {S : Scheme.{u}} {V Y : S.Opens} [IsAffine (Y : Scheme.{u})]
    (pv : (Functor.const Kᵒᵈ).obj (V : Scheme.{u}) ⟶ Dv)
    (W : ∀ a, (Dv.obj a).Opens)
    (hW : ∀ ⦃a b : Kᵒᵈ⦄ (v : a ⟶ b), Dv.map v ⁻¹ᵁ W b = W a)
    (hT : ∀ a, pv.app a ⁻¹ᵁ W a = V.ι ⁻¹ᵁ Y)
    (hWc : ∀ a : Kᵒᵈ, IsCompact ((W a : (Dv.obj a).Opens) : Set (Dv.obj a)))
    (hS : V ⊔ Y = ⊤) (hpv : IsLimit (Cone.mk (V : Scheme.{u}) pv)) :
    ∃ A : Scheme.FiniteTypeApproximation Dv S V pv,
      A.IsCofinal ∧ Cardinal.mk A.indexType ≤ max (Cardinal.mk K) S.size := by
  have hqs (a : Kᵒᵈ) : QuasiSeparatedSpace (Dv.obj a) :=
    quasiSeparatedSpace_of_locallyOfFiniteType_terminal _
  have hovl : IsLimit (cw pv W hW hT) :=
    isLimitOverlapCone V Y pv W hW hT (isLimitCompatibleOpensCone hpv W hW _ hT)
  have := compactSpace_compatibleOpensDiagram_obj W hW hWc
  have := quasiSeparatedSpace_compatibleOpensDiagram_obj W hW hqs
  have : CompactSpace ((V ⊓ Y : S.Opens) : Scheme.{u}) := Scheme.compactSpace_of_isLimit _ _ hovl
  obtain ⟨n, g, hin, hgcov⟩ :=
    exists_fin_basicOpen_le_opensRange (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y))
  obtain ⟨j₁, f₁, hf₁, haff₁, hcov₁⟩ :=
    exists_stage_affine_basicOpen_cover_of_opensRange _ _ hovl
      (S.homOfLE (inf_le_right : V ⊓ Y ≤ Y)) g hin hgcov
  exact exists_approximation_of_lateStage_card_le pv W hW hT hWc hqs hS hpv hovl g hin hgcov
    (OrderDual.ofDual j₁) f₁ hf₁ haff₁ hcov₁

/-- A directed system of finite-type schemes with affine transition morphisms, with limit a
quasi-compact open `V` of a quasi-separated scheme `S`, extends to a system approximating `S` if `V`
and one affine open cover `S`. The new index is no larger than the old index and the scheme. -/
theorem exists_finiteTypeApproximation_of_sup_affine_card_le {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : Iᵒᵈ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵈ} (v : i ⟶ j), IsAffineHom (D.map v)]
    [∀ i, LocallyOfFiniteType (terminal.from (D.obj i))]
    [∀ i, QuasiCompact (terminal.from (D.obj i))]
    {S : Scheme.{u}} [QuasiSeparatedSpace S] (V Y : S.Opens) [CompactSpace (V : Scheme.{u})]
    (hY : IsAffineOpen Y) (hS : V ⊔ Y = ⊤)
    (p : (Functor.const Iᵒᵈ).obj (V : Scheme.{u}) ⟶ D)
    (hp : IsLimit (Cone.mk (V : Scheme.{u}) p)) :
    ∃ A : Scheme.FiniteTypeApproximation D S V p,
      A.IsCofinal ∧ Cardinal.mk A.indexType ≤ max (Cardinal.mk I) S.size := by
  have : IsAffine (Y : Scheme.{u}) := hY
  obtain ⟨i₀, V₀, hV₀c, hV₀⟩ := exists_stage_preimage_eq_inf D V p hp Y hY.isCompact
  have := DCAG.Order.isDirected_Ici i₀
  exact exists_approximation_of_laterStages i₀ <|
    exists_approximation_of_isCompact (laterPv p i₀) (laterPreimage D V₀)
      (laterPreimage_compatible D V₀) (laterPreimage_preimage_eq D V p V₀ hV₀)
      (isCompact_laterPreimage D V₀ hV₀c) hS
      (isLimitWhiskerOfCofinal (laterStages i₀) (exists_le_laterStages i₀) hp)

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealSheafFiniteType/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.LimitsOfSchemes.ClosedImmersionFinitePresentationLimit
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Ideal sheaves as suprema of finitely generated ones

On a quasi-compact quasi-separated scheme a quasi-coherent ideal sheaf is the supremum of the ideal
sheaves below it whose closed subscheme is of finite presentation. So a closed subscheme is the
limit of its finite-presentation enlargements.

## Main results

* `AlgebraicGeometry.isSupOfFinitePresentation_of_qcqs`: the supremum (compare [Stacks, Tag 01PG]).
* `AlgebraicGeometry.isLimitFinitePresentationConeOfQcqs`: the limit.

## References

* [Stacks Project, Tag 09ZP](https://stacks.math.columbia.edu/tag/09ZP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry DCAG.Flatness

universe u v

namespace DCAG.IdealSheafFiniteType

/-- An ideal whose image under a ring map is finitely generated has a finitely generated subideal
with the same image. -/
theorem exists_fg_le_map_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : Ideal R) (h : (a.map φ).FG) :
    ∃ b : Ideal R, b ≤ a ∧ b.FG ∧ b.map φ = a.map φ := by
  classical
  obtain ⟨t, ht⟩ := h
  have hmap : a.map φ = ⨆ x : a, Ideal.span {φ (x : R)} := by
    refine le_antisymm ?_ (iSup_le fun x ↦
      (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem φ x.2))
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact Ideal.mem_comap.2 (Submodule.mem_iSup_of_mem (⟨r, hr⟩ : a) (Ideal.subset_span rfl))
  have hfin : ∀ y ∈ t, ∃ s : Finset a, y ∈ ⨆ x ∈ s, Ideal.span {φ (x : R)} := fun y hy ↦
    Submodule.mem_iSup_iff_exists_finset.1 (hmap ▸ ht ▸ Ideal.subset_span hy)
  choose s hs using hfin
  set S₀ : Finset a := t.attach.biUnion (fun y ↦ s y.1 y.2) with hS₀
  have hle : Ideal.span ((S₀.image (fun x : a ↦ (x : R)) : Finset R) : Set R) ≤ a := by
    rw [Ideal.span_le]
    intro r hr
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hr
    obtain ⟨x, -, rfl⟩ := hr
    exact x.2
  refine ⟨_, hle, Submodule.fg_span (Set.toFinite _), le_antisymm (Ideal.map_mono hle) ?_⟩
  rw [← ht, Ideal.span_le]
  intro y hy
  refine (iSup₂_le fun x hx ↦ (Ideal.span_singleton_le_iff_mem _).2 ?_) (hs y hy)
  refine Ideal.mem_map_of_mem φ (Ideal.subset_span ?_)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨x, Finset.mem_biUnion.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, hx⟩, rfl⟩

/-- An ideal whose images under finitely many ring maps are finitely generated has a finitely
generated subideal with the same images. -/
theorem exists_fg_le_forall_map_eq {R : Type u} [CommRing R] {ι : Type*} [Finite ι]
    {S : ι → Type v} [∀ i, CommRing (S i)] (φ : ∀ i, R →+* S i) (a : Ideal R)
    (h : ∀ i, (a.map (φ i)).FG) :
    ∃ b : Ideal R, b ≤ a ∧ b.FG ∧ ∀ i, b.map (φ i) = a.map (φ i) := by
  choose b hble hbfg hbeq using fun i ↦ exists_fg_le_map_eq (φ i) a (h i)
  refine ⟨⨆ i, b i, iSup_le hble, Submodule.fg_iSup _ hbfg, fun i ↦
    le_antisymm (Ideal.map_mono (iSup_le hble)) ?_⟩
  rw [← hbeq i]
  exact Ideal.map_mono (le_iSup b i)

variable {Y : Scheme.{u}}

/-- Finite generation of a sheaf of ideals over an affine open may be checked on a cover of that
open by basic opens. -/
theorem fg_ideal_of_fg_basicOpen (I : Y.IdealSheafData) (A : Y.affineOpens)
    (s : Set Γ(Y, A.1)) (hs : Ideal.span s = ⊤)
    (h : ∀ g : s, (I.ideal (Y.affineBasicOpen (U := A) g.1)).FG) :
    (I.ideal A).FG := by
  refine Ideal.fg_of_localizationSpan s hs fun g ↦ ?_
  have hL := A.2.isLocalization_basicOpen (g : Γ(Y, A.1))
  have hfg := h g
  rw [← I.map_ideal_basicOpen A (g : Γ(Y, A.1))] at hfg
  have hres : (Y.presheaf.map (homOfLE (Y.basicOpen_le (g : Γ(Y, A.1)))).op).hom =
      algebraMap Γ(Y, A.1) Γ(Y, Y.basicOpen (g : Γ(Y, A.1))) := rfl
  rw [hres] at hfg
  let e : Γ(Y, Y.basicOpen (g : Γ(Y, A.1))) ≃ₐ[Γ(Y, A.1)]
      Localization.Away (g : Γ(Y, A.1)) :=
    IsLocalization.algEquiv (Submonoid.powers (g : Γ(Y, A.1))) _ _
  rw [← AlgHom.comp_algebraMap e.toAlgHom, ← Ideal.map_map]
  exact hfg.map _

/-- A sheaf of ideals finitely generated over an affine open is so over every smaller one. -/
private theorem fg_ideal_of_le {I : Y.IdealSheafData} {U V : Y.affineOpens} (h : U ≤ V)
    (hV : (I.ideal V).FG) : (I.ideal U).FG := by
  rw [← I.map_ideal h]
  exact hV.map _

/-- A sheaf of ideals finitely generated over each member of an affine open cover is finitely
generated over every affine open. -/
theorem fg_ideal_of_fg_cover (I : Y.IdealSheafData) {ι : Type*} (V : ι → Y.affineOpens)
    (hV : ⨆ i, (V i).1 = ⊤) (h : ∀ i, (I.ideal (V i)).FG) (A : Y.affineOpens) :
    (I.ideal A).FG := by
  have hex : ∀ x : A.1, ∃ (i : ι) (r : Γ(Y, A.1)) (rV : Γ(Y, (V i).1)),
      Y.basicOpen r = Y.basicOpen rV ∧ x.1 ∈ Y.basicOpen r := by
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hV.ge (Set.mem_univ x.1))
    exact ⟨i, exists_basicOpen_le_affine_inter A.2 (V i).2 _ ⟨x.2, hi⟩⟩
  choose i r rV e hxr using hex
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    rw [← A.2.self_le_iSup_basicOpen_iff]
    exact fun x hxA ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨_, _, rfl⟩, hxr ⟨x, hxA⟩⟩
  refine fg_ideal_of_fg_basicOpen I A (Set.range r) hspan ?_
  rintro ⟨-, x, rfl⟩
  have heq : Y.affineBasicOpen (U := A) (r x) = Y.affineBasicOpen (U := V (i x)) (rV x) :=
    Subtype.ext (e x)
  exact heq ▸ fg_ideal_of_le (Y.affineBasicOpen_le _) (h (i x))

/-- A section over an affine open lies in the kernel of a quasi-compact morphism if its restrictions
to affine opens covering the preimage of that open do. -/
theorem mem_ker_ideal_of_forall_restrict {T : Scheme.{u}} (g : T ⟶ Y) [QuasiCompact g]
    (A : Y.affineOpens) {ι : Type*} (D : ι → Y.affineOpens) (hDA : ∀ t, (D t).1 ≤ A.1)
    (hcov : g ⁻¹ᵁ A.1 ≤ ⨆ t, g ⁻¹ᵁ (D t).1) {y : Γ(Y, A.1)}
    (hy : ∀ t, (Y.presheaf.map (homOfLE (hDA t)).op).hom y ∈ g.ker.ideal (D t)) :
    y ∈ g.ker.ideal A := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  apply T.IsSheaf.section_ext
  intro x hx
  obtain ⟨t, hxt⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hx)
  have hsub : g ⁻¹ᵁ (D t).1 ≤ g ⁻¹ᵁ A.1 :=
    leOfHom ((TopologicalSpace.Opens.map g.base).map (homOfLE (hDA t)))
  refine ⟨g ⁻¹ᵁ (D t).1, hsub, hxt, ?_⟩
  have hnat := g.naturality (U := (D t).1) (U' := A.1) (homOfLE (hDA t)).op
  have heq : (T.presheaf.map ((TopologicalSpace.Opens.map g.base).map (homOfLE (hDA t))).op).hom
      ((g.app A.1).hom y) = (g.app (D t).1).hom
        ((Y.presheaf.map (homOfLE (hDA t)).op).hom y) := by
    have h2 := congrArg (fun φ ↦ CommRingCat.Hom.hom φ y) hnat.symm
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
    exact h2
  have h3 := hy t
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at h3
  rw [map_zero, show (homOfLE hsub) =
    (TopologicalSpace.Opens.map g.base).map (homOfLE (hDA t)) from Subsingleton.elim _ _]
  exact heq.trans h3

/-- The map on sections over `U` of the inclusion of the open subscheme `U` is the identification of
global sections followed by a restriction. -/
theorem ι_app_self_eq (V : Y.Opens) :
    V.ι.app V = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top (a := V.ι ⁻¹ᵁ V))).op := by
  simp only [Scheme.Opens.ι_app, Scheme.Opens.toScheme_presheaf_map, Scheme.Opens.topIso_inv]
  exact (congrArg Y.presheaf.map (Subsingleton.elim _ _)).trans (Y.presheaf.map_comp _ _)

/-- Restriction from an open subscheme `U` to the preimage of `U` is an isomorphism. -/
theorem isIso_restrict_ι_preimage_self (V : Y.Opens) :
    IsIso (V.toScheme.presheaf.map (homOfLE (le_top (a := V.ι ⁻¹ᵁ V))).op) := by
  have hβ : (homOfLE (le_top (a := V.ι ⁻¹ᵁ V))) =
      eqToHom (Scheme.Opens.ι_preimage_self V) := Subsingleton.elim _ _
  rw [hβ, eqToHom_op]
  infer_instance

/-- The pushforward along the inclusion of an affine open `V` of the sheaf of ideals of an ideal `b`
of `Γ(V, ⊤)` has the ideal `b` over `V`. -/
theorem ideal_map_ofIdealTop_ι (V : Y.affineOpens) (b : Ideal Γ(V.1.toScheme, ⊤))
    (hqc : QuasiCompact V.1.ι) (H : IsAffineOpen (V.1.ι ⁻¹ᵁ V.1)) :
    ((Scheme.IdealSheafData.ofIdealTop b).map V.1.ι).ideal V =
      Ideal.comap (V.1.topIso.inv).hom b := by
  have hiso := isIso_restrict_ι_preimage_self (Y := Y) V.1
  have hbij := ConcreteCategory.bijective_of_isIso
    (V.1.toScheme.presheaf.map (homOfLE (le_top (a := V.1.ι ⁻¹ᵁ V.1))).op)
  have hker : RingHom.ker
      (V.1.toScheme.presheaf.map (homOfLE (le_top (a := V.1.ι ⁻¹ᵁ V.1))).op).hom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  rw [Scheme.IdealSheafData.ideal_map _ _ V H, Scheme.IdealSheafData.ofIdealTop_ideal,
    ι_app_self_eq V.1, CommRingCat.hom_comp, ← Ideal.comap_comap,
    Ideal.comap_map_of_surjective _ hbij.2, ← RingHom.ker_eq_comap_bot, hker, sup_bot_eq]

/-- On a quasi-separated scheme the intersection of two affine opens is covered by finitely many
basic opens of the first contained in the second. -/
theorem exists_finset_basicOpen_cover_inter [QuasiSeparatedSpace Y] (V A : Y.affineOpens) :
    ∃ s : Finset Γ(Y, V.1), (∀ f : s, Y.basicOpen (f : Γ(Y, V.1)) ≤ A.1) ∧
      V.1 ⊓ A.1 ≤ ⨆ f : s, Y.basicOpen (f : Γ(Y, V.1)) := by
  classical
  have hcpt : IsCompact ((V.1 ⊓ A.1 : Y.Opens) : Set Y) := by
    rw [TopologicalSpace.Opens.coe_inf]
    exact QuasiSeparatedSpace.inter_isCompact _ _ V.1.2 V.2.isCompact A.1.2 A.2.isCompact
  have hpt : ∀ x ∈ (V.1 ⊓ A.1 : Y.Opens), ∃ f : Γ(Y, V.1),
      Y.basicOpen f ≤ A.1 ∧ x ∈ Y.basicOpen f := by
    intro x hx
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter V.2 A.2 x hx
    exact ⟨f, hfg ▸ Y.basicOpen_le g, hxf⟩
  choose! f hfA hxf using hpt
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover
    (fun x : (V.1 ⊓ A.1 : Y.Opens) ↦ ((Y.basicOpen (f x.1)) : Set Y))
    (fun x ↦ (Y.basicOpen (f x.1)).2) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxf x hx⟩)
  refine ⟨t.image (fun x : (V.1 ⊓ A.1 : Y.Opens) ↦ f x.1), ?_, ?_⟩
  · intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h.2
    exact hx ▸ hfA x.1 x.2
  · intro x hx
    obtain ⟨x', hx't, hxmem⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨f x'.1, Finset.mem_image.2 ⟨x', hx't, rfl⟩⟩, hxmem⟩

/-- Every ideal `b` of the sections over an affine open `V` is that of a sheaf of ideals `E` over
`V`, such that a section over an affine open `W` lies in `E` if its restrictions to a covering of
`V ⊓ W` by basic opens of `V` do. -/
private theorem exists_idealSheafData_ideal_eq [QuasiSeparatedSpace Y] (V : Y.affineOpens)
    (b : Ideal Γ(Y, V.1)) :
    ∃ E : Y.IdealSheafData, E.ideal V = b ∧ ∀ (W : Y.affineOpens) (t : Finset Γ(Y, V.1))
      (ht : ∀ f : t, Y.basicOpen (f : Γ(Y, V.1)) ≤ W.1),
      V.1 ⊓ W.1 ≤ ⨆ f : t, Y.basicOpen (f : Γ(Y, V.1)) → ∀ y : Γ(Y, W.1),
      (∀ f : t, (Y.presheaf.map (homOfLE (ht f)).op).hom y ∈
        E.ideal (Y.affineBasicOpen (U := V) (f : Γ(Y, V.1)))) → y ∈ E.ideal W := by
  have : IsAffine V.1.toScheme := V.2
  have : CompactSpace V.1.toScheme := inferInstance
  have hqc : QuasiCompact V.1.ι := inferInstance
  have H : IsAffineOpen (V.1.ι ⁻¹ᵁ V.1) := by
    rw [Scheme.Opens.ι_preimage_self]
    exact isAffineOpen_top _
  let c : V.1.toScheme.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.comap (V.1.topIso.hom).hom b)
  refine ⟨(c.subschemeι ≫ V.1.ι).ker, ?_, fun W t ht hcov y hy ↦
    mem_ker_ideal_of_forall_restrict _ W (fun f : t ↦ Y.affineBasicOpen (U := V) (f : Γ(Y, V.1)))
      ht (fun z hz ↦ ?_) hy⟩
  · change (c.map V.1.ι).ideal V = b
    rw [ideal_map_ofIdealTop_ι V _ hqc H, Ideal.comap_comap, ← CommRingCat.hom_comp,
      V.1.topIso.inv_hom_id]
    exact Ideal.comap_id b
  · have hzV : V.1.ι (c.subschemeι z) ∈ V.1 :=
      (Scheme.Opens.range_ι V.1).le (Set.mem_range_self _)
    obtain ⟨f, hf⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov ⟨hzV, hz⟩)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨f, hf⟩

/-- Let `V` be an affine open and let `t k` be finite sets of sections over it such that the ideal
of `J` over each basic open `D(f)`, for `f` in one of them, is finitely generated. Over `V` the
ideal of `J` contains a finitely generated one with the same extension to all these opens, which
contains finitely many given elements. -/
private theorem exists_fg_le_ideal_map_eq (J : Y.IdealSheafData) (V : Y.affineOpens) {ι : Type*}
    [Finite ι] (t : ι → Finset Γ(Y, V.1))
    (ht : ∀ k, ∀ f ∈ t k, (J.ideal (Y.affineBasicOpen (U := V) f)).FG)
    (s : Finset Γ(Y, V.1)) (hs : ∀ y ∈ s, y ∈ J.ideal V) :
    ∃ b : Ideal Γ(Y, V.1), b ≤ J.ideal V ∧ b.FG ∧ (∀ y ∈ s, y ∈ b) ∧ ∀ k, ∀ f ∈ t k,
      b.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom =
        J.ideal (Y.affineBasicOpen (U := V) f) := by
  obtain ⟨b, hble, hbfg, hbeq⟩ := exists_fg_le_forall_map_eq
    (fun d : (k : ι) × {f : Γ(Y, V.1) // f ∈ t k} ↦
      (Y.presheaf.map (homOfLE (Y.basicOpen_le (d.2 : Γ(Y, V.1)))).op).hom) (J.ideal V)
    (fun d ↦ by
      rw [J.map_ideal_basicOpen V (d.2 : Γ(Y, V.1))]
      exact ht d.1 d.2.1 d.2.2)
  have hle : b ⊔ Ideal.span (s : Set Γ(Y, V.1)) ≤ J.ideal V :=
    sup_le hble (Ideal.span_le.2 fun y hy ↦ hs y hy)
  refine ⟨b ⊔ Ideal.span (s : Set Γ(Y, V.1)), hle,
    Submodule.FG.sup hbfg (Submodule.fg_span (Set.toFinite _)),
    fun y hy ↦ Submodule.mem_sup_right (Ideal.subset_span hy), fun k f hf ↦ ?_⟩
  rw [← J.map_ideal_basicOpen V f]
  exact le_antisymm (Ideal.map_mono hle)
    ((hbeq ⟨k, f, hf⟩).ge.trans (Ideal.map_mono le_sup_left))

/-- A sheaf of ideals below `K` that is finitely generated on finitely many affine opens is enlarged
to one that is so on a further affine open, too. -/
theorem exists_le_fg_at_chart [QuasiSeparatedSpace Y] (J : Y.IdealSheafData)
    {ι : Type*} [Finite ι] (W : ι → Y.affineOpens) (hWfg : ∀ k, (J.ideal (W k)).FG)
    (V : Y.affineOpens) (s : Finset Γ(Y, V.1)) (hs : ∀ y ∈ s, y ∈ J.ideal V) :
    ∃ J' : Y.IdealSheafData, J' ≤ J ∧ (∀ k, J'.ideal (W k) = J.ideal (W k)) ∧
      (J'.ideal V).FG ∧ (∀ y ∈ s, y ∈ J'.ideal V) := by
  choose t htA htcov using fun k ↦ exists_finset_basicOpen_cover_inter V (W k)
  obtain ⟨b, hble, hbfg, hsb, hbeq⟩ := exists_fg_le_ideal_map_eq J V t
    (fun k f hf ↦ fg_ideal_of_le (htA k ⟨f, hf⟩) (hWfg k)) s hs
  obtain ⟨E, hEV, hE⟩ := exists_idealSheafData_ideal_eq V b
  refine ⟨J ⊓ E, inf_le_left, fun k ↦ inf_eq_left.2 fun y hy ↦
    hE (W k) (t k) (htA k) (htcov k) y fun f ↦ ?_, ?_, fun y hy ↦ ⟨hs y hy, hEV ▸ hsb y hy⟩⟩
  · rw [← E.map_ideal_basicOpen V (f : Γ(Y, V.1)), hEV, hbeq k f f.2, ← J.map_ideal (htA k f)]
    exact Ideal.mem_map_of_mem _ hy
  · have hJV : (J ⊓ E).ideal V = b := (congrArg (J.ideal V ⊓ ·) hEV).trans (inf_eq_right.2 hble)
    exact hJV ▸ hbfg

/-- A finitely generated ideal below `K` on an affine open extends to a sheaf of ideals below `K`
finitely generated on finitely many given affine opens. -/
theorem exists_le_fg_of_list [QuasiSeparatedSpace Y] (K : Y.IdealSheafData)
    (V₀ : Y.affineOpens) (s : Finset Γ(Y, V₀.1)) :
    ∀ (L : List Y.affineOpens) (J : Y.IdealSheafData), J ≤ K →
      (∀ y ∈ s, y ∈ J.ideal V₀) → (J.ideal V₀).FG →
      ∃ J' : Y.IdealSheafData, J' ≤ K ∧ (∀ y ∈ s, y ∈ J'.ideal V₀) ∧
        (J'.ideal V₀).FG ∧ ∀ A ∈ L, (J'.ideal A).FG := by
  intro L
  induction L with
  | nil => exact fun J hJK hs hfg ↦ ⟨J, hJK, hs, hfg, by simp⟩
  | cons V L' ih =>
    intro J hJK hs hfg
    obtain ⟨J₁, hJ₁K, hJ₁s, hJ₁fg, hJ₁L⟩ := ih J hJK hs hfg
    obtain ⟨J₂, hJ₂le, hJ₂eq, hJ₂fg, -⟩ := exists_le_fg_at_chart J₁
      (ι := Option (Fin L'.length))
      (fun o ↦ match o with | none => V₀ | some i => L'[(i : ℕ)])
      (fun o ↦ by
        match o with
        | none => exact hJ₁fg
        | some i => exact hJ₁L _ (List.getElem_mem _))
      V (∅ : Finset Γ(Y, V.1)) (by simp)
    have hV₀ : J₂.ideal V₀ = J₁.ideal V₀ := hJ₂eq none
    refine ⟨J₂, hJ₂le.trans hJ₁K, fun y hy ↦ ?_, ?_, fun A hA ↦ ?_⟩
    · rw [hV₀]
      exact hJ₁s y hy
    · rw [hV₀]
      exact hJ₁fg
    · rcases List.mem_cons.1 hA with rfl | hA'
      · exact hJ₂fg
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hA'
        rw [hJ₂eq (some ⟨i, hi⟩)]
        exact hJ₁L _ (List.getElem_mem _)

end DCAG.IdealSheafFiniteType

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- On a quasi-compact and quasi-separated scheme a quasi-coherent sheaf of ideals is the supremum
of the sheaves of ideals below it which cut out closed subschemes of finite presentation. -/
theorem isSupOfFinitePresentation_of_qcqs [CompactSpace Y] [QuasiSeparatedSpace Y]
    (K : Y.IdealSheafData) : K.IsSupOfFinitePresentation := by
  classical
  obtain ⟨σ, hσ⟩ := (IsOpenCover.mk (iSup_affineOpens_eq_top Y)).exists_finite_of_compactSpace
  refine isSupOfFinitePresentation_of_forall_mem K (fun U x hx ↦ ?_)
  obtain ⟨J₀, hJ₀K, -, hJ₀fg, hJ₀s⟩ := DCAG.IdealSheafFiniteType.exists_le_fg_at_chart K
    (ι := Empty) (fun e ↦ e.elim) (fun e ↦ e.elim) U {x}
    (by
      intro y hy
      rw [Finset.mem_singleton] at hy
      exact hy ▸ hx)
  obtain ⟨J, hJK, hJs, -, hJL⟩ := DCAG.IdealSheafFiniteType.exists_le_fg_of_list K U {x}
    σ.toList J₀ hJ₀K hJ₀s hJ₀fg
  refine ⟨J, ?_, hJK, hJs x (Finset.mem_singleton_self x)⟩
  rw [finitePresentation_subschemeι_iff]
  exact DCAG.IdealSheafFiniteType.fg_ideal_of_fg_cover J
    (fun i : σ ↦ (i.1 : Y.affineOpens)) hσ.iSup_eq_top
    (fun i ↦ hJL _ (Finset.mem_toList.2 i.2))

/-- The source of a closed immersion into a quasi-compact and quasi-separated scheme `Y` is the
limit, in `Over Y`, of the finite-presentation closed subschemes of `Y` containing it. -/
@[stacks 09ZP]
def isLimitFinitePresentationConeOfQcqs {X : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (f : X ⟶ Y) [IsClosedImmersion f] :
    IsLimit (finitePresentationCone f (le_refl f.ker)) :=
  isLimitFinitePresentationConeKer f (isSupOfFinitePresentation_of_qcqs f.ker)

end AlgebraicGeometry

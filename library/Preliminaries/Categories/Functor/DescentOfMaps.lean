/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/DescentOfMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Functor.NatEndCentral

/-!
# Lifting a morphism through a factorization of a functor

Let `κ : Fe ⋙ Fj ≅ Fi` be an isomorphism of functors. A morphism `φ : Fi.obj M ⟶ Fi.obj N` *descends
along `κ`* if it is `Fj.map ψ` for some `ψ : Fe.obj M ⟶ Fe.obj N`, read through `κ`. In limit
arguments `Fi` and `Fj` are inverse images to the limit and `Fe` an inverse image to a stage
([Stacks, Tag 01ZR]).

If the natural endomorphisms of `Fi` are central, descent does not depend on `κ`. Descent is
transported along fully faithful functors that intertwine the three functors. -/

@[expose] public section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- `φ : Fi.obj M ⟶ Fi.obj N` is `Fj.map ψ` for some `ψ : Fe.obj M ⟶ Fe.obj N`, read through
`κ : Fe ⋙ Fj ≅ Fi`. -/
def DescendsAlong {Fe : C ⥤ D} {Fj : D ⥤ E} {Fi : C ⥤ E} (κ : Fe ⋙ Fj ≅ Fi) {M N : C}
    (φ : Fi.obj M ⟶ Fi.obj N) : Prop :=
  ∃ ψ : Fe.obj M ⟶ Fe.obj N, Fj.map ψ ≫ κ.hom.app N = κ.hom.app M ≫ φ

/-- If the natural endomorphisms of `Fi` are central, descent along one comparison gives descent
along every other. -/
theorem DescendsAlong.of_natEndCentral {Fe : C ⥤ D} {Fj : D ⥤ E} {Fi : C ⥤ E}
    (hFi : Fi.NatEndCentral) {κ₀ : Fe ⋙ Fj ≅ Fi} {M N : C} {φ : Fi.obj M ⟶ Fi.obj N}
    (h : DescendsAlong κ₀ φ) (κ : Fe ⋙ Fj ≅ Fi) : DescendsAlong κ φ := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, ?_⟩
  have hc := hFi (κ₀.inv ≫ κ.hom) φ
  simp only [NatTrans.comp_app] at hc
  calc Fj.map ψ ≫ κ.hom.app N
      = (Fj.map ψ ≫ κ₀.hom.app N) ≫ κ₀.inv.app N ≫ κ.hom.app N := by simp
    _ = κ₀.hom.app M ≫ φ ≫ κ₀.inv.app N ≫ κ.hom.app N := by rw [hψ, Category.assoc]
    _ = κ₀.hom.app M ≫ (κ₀.inv.app M ≫ κ.hom.app M) ≫ φ := by rw [← hc, Category.assoc]
    _ = κ.hom.app M ≫ φ := by simp

/-- Descent is invariant under isomorphisms of the source and target. -/
theorem DescendsAlong.of_iso {Fe : C ⥤ D} {Fj : D ⥤ E} {Fi : C ⥤ E} (κ : Fe ⋙ Fj ≅ Fi)
    {M M' N N' : C} (a : M ≅ M') (b : N ≅ N') {φ : Fi.obj M' ⟶ Fi.obj N'}
    (h : DescendsAlong κ (Fi.map a.hom ≫ φ ≫ Fi.map b.inv)) : DescendsAlong κ φ := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨Fe.map a.inv ≫ ψ ≫ Fe.map b.hom, ?_⟩
  have hb := κ.hom.naturality b.hom
  have ha := κ.hom.naturality a.inv
  simp only [Functor.comp_map] at hb ha
  simp only [Functor.map_comp, Category.assoc, hb]
  rw [reassoc_of% hψ, ← Fi.map_comp, Iso.inv_hom_id, Fi.map_id, Category.comp_id,
    reassoc_of% ha, ← Fi.map_comp_assoc, Iso.inv_hom_id, Fi.map_id, Category.id_comp]

/-- Descent along a comparison restricted along a functor `R` implies descent along the comparison.
-/
theorem DescendsAlong.of_whiskerLeft {C₀ : Type u₄} [Category.{v₄} C₀] (R : C₀ ⥤ C)
    {Fe : C ⥤ D} {Fj : D ⥤ E} {Fi : C ⥤ E} (κ : Fe ⋙ Fj ≅ Fi) {M N : C₀}
    {φ : Fi.obj (R.obj M) ⟶ Fi.obj (R.obj N)}
    (h : DescendsAlong (Functor.associator R Fe Fj ≪≫ Functor.isoWhiskerLeft R κ) φ) :
    DescendsAlong κ φ := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ, by simpa using hψ⟩

variable {C' : Type u₄} [Category.{v₄} C'] {D' : Type u₅} [Category.{v₅} D']
  {E' : Type u₆} [Category.{v₆} E']

/-- The isomorphism `Fe ⋙ Fj ≅ Fi` that corresponds to `(Ri ⋙ Ge) ⋙ Gj ≅ Ri ⋙ Gi` under comparisons
`βe`, `βj`, `βi` with a fully faithful functor `Rl`. -/
private noncomputable def compIsoOfFullyFaithful {Fe : C ⥤ D} {Fj : D ⥤ E} {Fi : C ⥤ E}
    {Ge : C' ⥤ D'} {Gj : D' ⥤ E'} {Gi : C' ⥤ E'} {Ri : C ⥤ C'} {Rj : D ⥤ D'} {Rl : E ⥤ E'}
    (hR : Rl.FullyFaithful) (βe : Ri ⋙ Ge ≅ Fe ⋙ Rj) (βj : Rj ⋙ Gj ≅ Fj ⋙ Rl)
    (βi : Ri ⋙ Gi ≅ Fi ⋙ Rl) (κ' : (Ri ⋙ Ge) ⋙ Gj ≅ Ri ⋙ Gi) : Fe ⋙ Fj ≅ Fi :=
  NatIso.ofComponents (fun X ↦ hR.preimageIso
    ((βj.app (Fe.obj X)).symm ≪≫ Gj.mapIso (βe.app X).symm ≪≫ κ'.app X ≪≫ βi.app X))
  (fun {X Y} f ↦ hR.map_injective (by
    simp only [Functor.comp_map, Functor.map_comp, FullyFaithful.preimageIso_hom,
      FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
      Functor.mapIso_hom, Category.assoc]
    have h1 : Rl.map (Fj.map (Fe.map f)) ≫ βj.inv.app (Fe.obj Y) =
        βj.inv.app (Fe.obj X) ≫ Gj.map (Rj.map (Fe.map f)) := βj.inv.naturality (Fe.map f)
    have h2 : Rj.map (Fe.map f) ≫ βe.inv.app Y = βe.inv.app X ≫ Ge.map (Ri.map f) :=
      βe.inv.naturality f
    have h3 : Gj.map (Ge.map (Ri.map f)) ≫ κ'.hom.app Y = κ'.hom.app X ≫ Gi.map (Ri.map f) :=
      κ'.hom.naturality f
    have h4 : Gi.map (Ri.map f) ≫ βi.hom.app Y = βi.hom.app X ≫ Rl.map (Fi.map f) :=
      βi.hom.naturality f
    rw [reassoc_of% h1, ← Gj.map_comp_assoc, h2, Gj.map_comp_assoc, reassoc_of% h3, h4]))

/-- Let `Ri`, `Rj`, `Rl` compare `(Fe, Fj, Fi)` with `(Ge, Gj, Gi)` through isomorphisms `βe`, `βj`,
`βi`, with `Rl` fully faithful. A morphism `φ' : Gi.obj (Ri.obj M) ⟶ Gi.obj (Ri.obj N)` descends
along every `(Ri ⋙ Ge) ⋙ Gj ≅ Ri ⋙ Gi` if the morphism that corresponds to it under `βi` descends
along every `Fe ⋙ Fj ≅ Fi`. -/
theorem DescendsAlong.transport {Fe : C ⥤ D} {Fj : D ⥤ E} {Fi : C ⥤ E}
    {Ge : C' ⥤ D'} {Gj : D' ⥤ E'} {Gi : C' ⥤ E'} {Ri : C ⥤ C'} {Rj : D ⥤ D'} {Rl : E ⥤ E'}
    (hR : Rl.FullyFaithful) (βe : Ri ⋙ Ge ≅ Fe ⋙ Rj) (βj : Rj ⋙ Gj ≅ Fj ⋙ Rl)
    (βi : Ri ⋙ Gi ≅ Fi ⋙ Rl) {M N : C}
    (φ' : Gi.obj (Ri.obj M) ⟶ Gi.obj (Ri.obj N))
    (h : ∀ κ : Fe ⋙ Fj ≅ Fi, DescendsAlong κ (hR.preimage (βi.inv.app M ≫ φ' ≫ βi.hom.app N)))
    (κ' : (Ri ⋙ Ge) ⋙ Gj ≅ Ri ⋙ Gi) : DescendsAlong κ' φ' := by
  obtain ⟨ψ, hψ⟩ := h (compIsoOfFullyFaithful hR βe βj βi κ')
  refine ⟨βe.hom.app M ≫ Rj.map ψ ≫ βe.inv.app N, ?_⟩
  have hψ' := congrArg Rl.map hψ
  simp only [compIsoOfFullyFaithful, Functor.map_comp, NatIso.ofComponents_hom_app,
    FullyFaithful.preimageIso_hom,
    FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Category.assoc] at hψ'
  have hn := βj.hom.naturality ψ
  simp only [Functor.comp_map] at hn
  rw [← cancel_mono (βi.hom.app N)]
  simp only [Functor.map_comp, Category.assoc]
  calc Gj.map (βe.hom.app M) ≫ Gj.map (Rj.map ψ) ≫ Gj.map (βe.inv.app N) ≫ κ'.hom.app N ≫
        βi.hom.app N
      = Gj.map (βe.hom.app M) ≫ (Gj.map (Rj.map ψ) ≫ βj.hom.app (Fe.obj N)) ≫
          βj.inv.app (Fe.obj N) ≫ Gj.map (βe.inv.app N) ≫ κ'.hom.app N ≫ βi.hom.app N := by
        simp
    _ = Gj.map (βe.hom.app M) ≫ βj.hom.app (Fe.obj M) ≫ Rl.map (Fj.map ψ) ≫
          βj.inv.app (Fe.obj N) ≫ Gj.map (βe.inv.app N) ≫ κ'.hom.app N ≫ βi.hom.app N := by
        rw [hn, Category.assoc]
    _ = κ'.hom.app M ≫ φ' ≫ βi.hom.app N := by
        rw [hψ']
        simp only [Iso.hom_inv_id_app_assoc]
        rw [← Gj.map_comp_assoc]
        simp only [Functor.comp_obj, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]

end CategoryTheory.Functor

end

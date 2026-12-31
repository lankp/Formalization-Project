/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NoetherianApproximation/Comp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Basic
public import SchemeTheory.LimitsOfSchemes.Reindex

/-!
# Composing finite-type approximations

An approximation of `S₁` relative to `U₁ ⊆ S₁` and one of `S` relative to an open `V ⊆ S` identified
with `S₁` compose to one of `S` relative to an open of `V` identified with `U₁`.

## Main definitions

* `AlgebraicGeometry.Scheme.FiniteTypeApproximation.comp`: the composite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance] Scheme.FiniteTypeApproximation.indexPreorder
  Scheme.FiniteTypeApproximation.indexNonempty Scheme.FiniteTypeApproximation.indexDirected

namespace Scheme.FiniteTypeApproximation

variable {I : Type u} [Preorder I] {D : Iᵒᵈ ⥤ Scheme.{u}}

section

variable {S₁ S : Scheme.{u}} {U₁ : S₁.Opens} {V : S.Opens}
  {p₁ : (Functor.const Iᵒᵈ).obj (U₁ : Scheme.{u}) ⟶ D} (A₁ : FiniteTypeApproximation D S₁ U₁ p₁)
  {p₂ : (Functor.const A₁.indexTypeᵒᵈ).obj (V : Scheme.{u}) ⟶ A₁.ambient}
  (A₂ : FiniteTypeApproximation A₁.ambient S V p₂)

private lemma isOpenImmersion_comp_inclusion (j : A₂.indexTypeᵒᵈ) :
    IsOpenImmersion (A₁.inclusion.app (A₂.index.monotone.dual.functor.obj j) ≫
      A₂.comparison.inv.app j ≫ A₂.inclusion.app j) :=
  have := A₁.inclusion_isOpenImmersion (A₂.index.monotone.dual.functor.obj j)
  have := A₂.inclusion_isOpenImmersion j
  inferInstance

private lemma isPullback_comp_inclusion {j j' : A₂.indexTypeᵒᵈ} (f : j ⟶ j') :
    IsPullback (A₁.openPart.map (A₂.index.monotone.dual.functor.map f))
      (A₁.inclusion.app (A₂.index.monotone.dual.functor.obj j) ≫ A₂.comparison.inv.app j ≫
        A₂.inclusion.app j)
      (A₁.inclusion.app (A₂.index.monotone.dual.functor.obj j') ≫ A₂.comparison.inv.app j' ≫
        A₂.inclusion.app j') (A₂.ambient.map f) := by
  have h₂ : IsPullback (A₁.ambient.map (A₂.index.monotone.dual.functor.map f))
      (A₂.comparison.inv.app j) (A₂.comparison.inv.app j') (A₂.openPart.map f) :=
    IsPullback.of_vert_isIso ⟨A₂.comparison.inv.naturality f⟩
  exact (A₁.transition_isPullback _).paste_vert (h₂.paste_vert (A₂.transition_isPullback f))

private lemma comp_ambientCone_comp_comparison_inv (e : (V : Scheme.{u}) ⟶ S₁)
    (he : ∀ j, e ≫ A₁.ambientCone.app j = p₂.app j) (j : A₂.indexTypeᵒᵈ) :
    e ≫ A₁.ambientCone.app (A₂.index.monotone.dual.functor.obj j) ≫ A₂.comparison.inv.app j =
      A₂.openCone.app j := by
  rw [← Category.assoc, he, ← A₂.comparison_compatibility j, Category.assoc,
    A₂.comparison.hom_inv_id_app, Category.comp_id]

end

/-- Composition of finite-type approximations: `A₁` approximates `S₁` relative to `U₁` over the
system `D`, and `A₂` approximates `S` relative to an open `V` over the system of `A₁`, where `e`
identifies `V` with `S₁`, `ε` identifies `U ≤ V` with `U₁`, and the index map of `A₂` is cofinal. -/
noncomputable def comp
    {S₁ : Scheme.{u}} {U₁ : S₁.Opens} {p₁ : (Functor.const Iᵒᵈ).obj (U₁ : Scheme.{u}) ⟶ D}
    (A₁ : FiniteTypeApproximation D S₁ U₁ p₁)
    {S : Scheme.{u}} {V : S.Opens}
    {p₂ : (Functor.const A₁.indexTypeᵒᵈ).obj (V : Scheme.{u}) ⟶ A₁.ambient}
    (A₂ : FiniteTypeApproximation A₁.ambient S V p₂)
    (e : (V : Scheme.{u}) ⟶ S₁) (he : ∀ j, e ≫ A₁.ambientCone.app j = p₂.app j)
    {U : S.Opens} (hUV : U ≤ V) (ε : (U : Scheme.{u}) ≅ (U₁ : Scheme.{u}))
    (hε : ε.hom ≫ U₁.ι = S.homOfLE hUV ≫ e)
    (hcofinal : ∀ i : A₁.indexType, ∃ j : A₂.indexType, i ≤ A₂.index j)
    {p : (Functor.const Iᵒᵈ).obj (U : Scheme.{u}) ⟶ D}
    (hp : ∀ i, p.app i = ε.hom ≫ p₁.app i) :
    FiniteTypeApproximation D S U p where
  indexType := A₂.indexType
  index := A₁.index.comp A₂.index
  ambient := A₂.ambient
  openPart := A₂.index.monotone.dual.functor ⋙ A₁.openPart
  inclusion := Functor.whiskerLeft A₂.index.monotone.dual.functor A₁.inclusion ≫
    A₂.comparison.inv ≫ A₂.inclusion
  comparison := Functor.isoWhiskerLeft A₂.index.monotone.dual.functor A₁.comparison
  ambientCone := A₂.ambientCone
  openCone :=
    { app := fun j ↦ ε.hom ≫ A₁.openCone.app (A₂.index.monotone.dual.functor.obj j)
      naturality := fun {j j'} f ↦ by
        simpa using (A₁.openCone.naturality (A₂.index.monotone.dual.functor.map f)).symm ▸ rfl }
  transition_affine := A₂.transition_affine
  locallyOfFiniteType := A₂.locallyOfFiniteType
  quasiCompact := A₂.quasiCompact
  inclusion_isOpenImmersion := fun j ↦ by exact isOpenImmersion_comp_inclusion A₁ A₂ j
  transition_isPullback := fun {j j'} f ↦ by exact isPullback_comp_inclusion A₁ A₂ f
  ambientCone_isLimit := A₂.ambientCone_isLimit
  openCone_isLimit :=
    have : A₂.index.monotone.dual.functor.Initial :=
      initial_dual_functor_of_cofinal A₂.index hcofinal
    ((Functor.Initial.isLimitWhiskerEquiv A₂.index.monotone.dual.functor _).symm
      A₁.openCone_isLimit).ofIsoLimit (Cone.ext ε.symm fun j ↦ by simp)
  inclusion_compatibility := fun j ↦ by
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
    rw [← reassoc_of% (A₁.inclusion_compatibility (A₂.index.monotone.dual.functor.obj j)),
      reassoc_of% hε, reassoc_of% (comp_ambientCone_comp_comparison_inv A₁ A₂ e he j),
      ← A₂.inclusion_compatibility j, Scheme.homOfLE_ι_assoc]
  comparison_compatibility := fun j ↦ (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ ε.hom ≫ g) (A₁.comparison_compatibility _)).trans (hp _).symm)

end Scheme.FiniteTypeApproximation

end AlgebraicGeometry

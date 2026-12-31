/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/InducedProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.Local

/-!
# Properties of morphisms of germs given by an invariant of morphisms of schemes at a point

Let `δ f x` be an invariant of a morphism of schemes `f` at a point `x` of its source that is the
same for the two horizontal morphisms of a commutative square with étale vertical ones.  Then `δ`
does not depend on the representative of a morphism of germs, and for each value `d` the property "a
representative has the invariant `d` at the point" is étale local on the source and the target.

## Main results

* `AlgebraicGeometry.MorphismOfGerms.isEtaleLocalOnSourceAndTarget_of_pointInvariant`: this
  statement.

## References

* [Stacks Project, Tag 04NB](https://stacks.math.columbia.edu/tag/04NB)
-/

@[expose] public section

namespace AlgebraicGeometry.MorphismOfGerms

open CategoryTheory

universe u v

/-- The projection of the neighbourhood of a composite to that of the first representative maps the
point to the point. -/
lemma isoImage_inv_ι_apply {X Y Z : GermOfScheme.{u}} (f : Representative X Y)
    (g : Representative Y Z) :
    ((f.source.ι.isoImage (f.hom ⁻¹ᵁ g.source)).inv ≫ (f.hom ⁻¹ᵁ g.source).ι)
      ⟨X.point, (compRepresentative f g).mem_source⟩ = ⟨X.point, f.mem_source⟩ := by
  rw [Scheme.Opens.isoImage_ι_inv_ι]
  exact Subtype.ext (by simp)

/-- The restriction of the first of two representatives maps the point to the point. -/
lemma isoImage_inv_morphismRestrict_apply {X Y Z : GermOfScheme.{u}}
    (f : Representative X Y) (g : Representative Y Z) :
    ((f.source.ι.isoImage (f.hom ⁻¹ᵁ g.source)).inv ≫ f.hom ∣_ g.source)
      ⟨X.point, (compRepresentative f g).mem_source⟩ = ⟨Y.point, g.mem_source⟩ := by
  apply Subtype.ext
  change ((f.hom ∣_ g.source) ≫ g.source.ι) ((f.source.ι.isoImage (f.hom ⁻¹ᵁ g.source)).inv
    ⟨X.point, (compRepresentative f g).mem_source⟩) = Y.point
  rw [← f.map_point, morphismRestrict_ι]
  exact congrArg f.hom (isoImage_inv_ι_apply f g)

variable {α : Type v} (δ : ∀ {X Y : Scheme.{u}} (_ : X ⟶ Y), X → α)

/-- The invariant of a representative at the point. -/
private noncomputable def pointInvariant {X Y : GermOfScheme.{u}} (f : Representative X Y) : α :=
  δ f.hom ⟨X.point, f.mem_source⟩

variable {δ}
  (hδ : ∀ {U' U V' V : Scheme.{u}} (f' : U' ⟶ V') (g' : U' ⟶ U) (g : V' ⟶ V) (f : U ⟶ V)
    [Etale g'] [Etale g], g' ≫ f = f' ≫ g → ∀ x' : U', δ f' x' = δ f (g' x'))

include hδ

private lemma pointInvariant_eq_of_agreeNear {X Y : GermOfScheme.{u}} {f g : Representative X Y}
    (h : f.AgreeNear g) : pointInvariant δ f = pointInvariant δ g := by
  obtain ⟨W, hxW, hWf, hWg, hfg⟩ := h
  have hf := hδ (X.scheme.homOfLE hWf ≫ f.hom) (X.scheme.homOfLE hWf) (𝟙 _) f.hom
    (Category.comp_id _).symm ⟨X.point, hxW⟩
  have hg := hδ (X.scheme.homOfLE hWg ≫ g.hom) (X.scheme.homOfLE hWg) (𝟙 _) g.hom
    (Category.comp_id _).symm ⟨X.point, hxW⟩
  rw [Scheme.homOfLE_apply'] at hf hg
  exact hf.symm.trans ((congrArg (fun k : W.toScheme ⟶ _ ↦ δ k ⟨X.point, hxW⟩) hfg).trans hg)

private lemma exists_pointInvariant_iff {X Y : GermOfScheme.{u}} (f : Representative X Y) (d : α) :
    (∃ g : Representative X Y, mk g = mk f ∧ δ g.hom ⟨X.point, g.mem_source⟩ = d) ↔
      pointInvariant δ f = d :=
  ⟨fun ⟨_, hg, h⟩ ↦ (pointInvariant_eq_of_agreeNear hδ (mk_eq_mk_iff.mp hg)).symm.trans h,
    fun h ↦ ⟨f, rfl, h⟩⟩

private lemma pointInvariant_comp_left {X Y Z : GermOfScheme.{u}} (a : Representative X Y)
    [Etale a.hom] (g : Representative Y Z) :
    pointInvariant δ (compRepresentative a g) = pointInvariant δ g := by
  let q := (a.source.ι.isoImage (a.hom ⁻¹ᵁ g.source)).inv ≫ a.hom ∣_ g.source
  have hsq : q ≫ g.hom = (compRepresentative a g).hom ≫ 𝟙 _ := by simp [q, compRepresentative]
  exact (hδ _ q (𝟙 _) g.hom hsq _).trans
    (congrArg (δ g.hom) (isoImage_inv_morphismRestrict_apply a g))

private lemma pointInvariant_comp_right {X Y Z : GermOfScheme.{u}} (g : Representative X Y)
    (b : Representative Y Z) [Etale b.hom] :
    pointInvariant δ (compRepresentative g b) = pointInvariant δ g := by
  let r := (g.source.ι.isoImage (g.hom ⁻¹ᵁ b.source)).inv ≫ g.hom ∣_ b.source
  let s := (g.source.ι.isoImage (g.hom ⁻¹ᵁ b.source)).inv ≫ (g.hom ⁻¹ᵁ b.source).ι
  have hsq : s ≫ g.hom = r ≫ b.source.ι := by simp [s, r, morphismRestrict_ι]
  have hsq' : 𝟙 _ ≫ (compRepresentative g b).hom = r ≫ b.hom := by simp [r, compRepresentative]
  exact ((hδ r (𝟙 _) b.hom _ hsq' _).symm.trans (hδ r s b.source.ι g.hom hsq _)).trans
    (congrArg (δ g.hom) (isoImage_inv_ι_apply g b))

/-- Let `δ f x` be an invariant of morphisms of schemes at the points of the source that is the same
for the two horizontal morphisms of a square with étale vertical ones.  The property of morphisms of
germs to have a representative whose invariant at the point is `d` is étale local on the source and
the target. -/
theorem isEtaleLocalOnSourceAndTarget_of_pointInvariant (d : α) :
    IsEtaleLocalOnSourceAndTarget fun {X Y : GermOfScheme.{u}} (f : MorphismOfGerms X Y) ↦
      ∃ g : Representative X Y, mk g = f ∧ δ g.hom ⟨X.point, g.mem_source⟩ = d :=
  ⟨by
    rintro U' U V' V a b h' h ⟨A, rfl, hA⟩ ⟨B, rfl, hB⟩ hsq
    obtain ⟨H', rfl⟩ := exists_rep h'
    obtain ⟨H, rfl⟩ := exists_rep h
    rw [comp_mk, comp_mk] at hsq
    rw [exists_pointInvariant_iff hδ, exists_pointInvariant_iff hδ,
      ← pointInvariant_comp_left hδ A H, ← pointInvariant_comp_right hδ H' B,
      pointInvariant_eq_of_agreeNear hδ (mk_eq_mk_iff.mp hsq)]⟩

end AlgebraicGeometry.MorphismOfGerms

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/MonomorphismPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import SchemeTheory.Schemes.Immersion.Monomorphism

/-!
# Points of an algebraic space represented by a monomorphism

A field-valued point `Spec k ⟶ F` that is a monomorphism is a terminal representative of its point
of `F`.

## Main results

* `AlgebraicGeometry.Space.FieldValuedPoint.existsUnique_factor_of_class_eq_of_mono`: each
  representative of the same point factors uniquely through it.
* `AlgebraicGeometry.Space.iso_of_mono_of_point_eq`: two such representatives of the same point are
  isomorphic over `F`.

## References

* [Stacks Project, Tag 03E1](https://stacks.math.columbia.edu/tag/03E1)
* [Stacks Project, Tag 0H2X](https://stacks.math.columbia.edu/tag/0H2X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- If two field-valued points `p`, `q` represent the same point and `p` is a monomorphism, the
projection of their fibre product to the source of `q` is an isomorphism. -/
private theorem FieldValuedPoint.isIso_of_isPullback_of_class_eq
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (p q : FieldValuedPoint B S hS F)
    [Mono (yonedaEquiv.symm p.value)] (h : p.class B S hS F = q.class B S hS F)
    {W : BigFppfOver B S hS} {a : W ⟶ p.siteObject B S hS F} {b : W ⟶ q.siteObject B S hS F}
    (hpull : IsPullback (yoneda.map a) (yoneda.map b) (yonedaEquiv.symm p.value)
      (yonedaEquiv.symm q.value)) : IsIso b := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨r, ⟨rp, hrp⟩, ⟨rq, hrq⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS F p q).1 h
  let w : r.siteObject B S hS F ⟶ W := yoneda.preimage (hpull.lift (yoneda.map rp) (yoneda.map rq)
    (by simp only [yonedaEquiv_symm_naturality_left, hrp, hrq]))
  have : Mono (yoneda.map b) := hpull.mono_snd_of_mono
  have : Mono b := yoneda.mono_of_mono_map inferInstance
  have : Mono (T.map b) := Functor.map_mono T b
  have : Nonempty (T.obj W) :=
    ⟨T.map w ⟨IsLocalRing.closedPoint r.carrier, (IsLocalRing.closedPoint r.carrier).isPrime⟩⟩
  have : IsIso (T.map b) := isIso_of_mono_to_spec_field (T.map b)
  exact isIso_of_reflects_iso b T

/-- **Stacks 0H2X.** If the representative `p` of a point of an algebraic space is a monomorphism,
each representative `q` of the same point factors uniquely through `p`. -/
@[stacks 0H2X]
theorem FieldValuedPoint.existsUnique_factor_of_class_eq_of_mono
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)
    (p q : FieldValuedPoint B S hS F)
    [Mono (yonedaEquiv.symm p.value)]
    (h : p.class B S hS F = q.class B S hS F) :
    ∃! f : q.siteObject B S hS F ⟶ p.siteObject B S hS F,
      F.map f.op p.value = q.value := by
  let _ : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hα : yoneda.relativelyRepresentable (yonedaEquiv.symm p.value) :=
    (Functor.relativelyRepresentable.diag_iff).1 hF.diagonal_representable _
  have hpull := hα.isPullback' (yonedaEquiv.symm q.value)
  have : IsIso (hα.snd (yonedaEquiv.symm q.value)) :=
    FieldValuedPoint.isIso_of_isPullback_of_class_eq B S hS F p q h hpull
  have hiff (g : q.siteObject B S hS F ⟶ p.siteObject B S hS F) :
      yoneda.map g ≫ yonedaEquiv.symm p.value = yonedaEquiv.symm q.value ↔
        F.map g.op p.value = q.value := by
    simp only [yonedaEquiv_symm_naturality_left, EmbeddingLike.apply_eq_iff_eq]
  have hfact : yoneda.map (inv (hα.snd (yonedaEquiv.symm q.value)) ≫
      hα.fst' (yonedaEquiv.symm q.value)) ≫ yonedaEquiv.symm p.value =
        yonedaEquiv.symm q.value := by
    rw [yoneda.map_comp, Category.assoc, hpull.w, ← Category.assoc, ← yoneda.map_comp,
      IsIso.inv_hom_id, yoneda.map_id, Category.id_comp]
  exact ⟨_, (hiff _).1 hfact, fun g hg ↦ yoneda.map_injective
    ((cancel_mono (yonedaEquiv.symm p.value)).1 (((hiff g).2 hg).trans hfact.symm))⟩

/-- **Stacks 03E1.** Two representatives of the same point that are monomorphisms are isomorphic
over the algebraic space. -/
@[stacks 03E1]
theorem iso_of_mono_of_point_eq
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)
    (p q : FieldValuedPoint B S hS F)
    [Mono (yonedaEquiv.symm p.value)] [Mono (yonedaEquiv.symm q.value)]
    (heq : p.class B S hS F = q.class B S hS F) :
    ∃ e : p.siteObject B S hS F ≅ q.siteObject B S hS F,
      F.map e.hom.op q.value = p.value := by
  let unique := FieldValuedPoint.existsUnique_factor_of_class_eq_of_mono
  obtain ⟨f, hf, _⟩ := unique B S hS F hF q p (by simpa using heq.symm)
  obtain ⟨g, hg, _⟩ := unique B S hS F hF p q heq
  obtain ⟨_, _, hp⟩ := unique B S hS F hF p p rfl
  obtain ⟨_, _, hq⟩ := unique B S hS F hF q q rfl
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · exact (hp _ (by simp [Functor.map_comp, hf, hg])).trans (hp _ (by simp)).symm
  · exact (hq _ (by simp [Functor.map_comp, hf, hg])).trans (hq _ (by simp)).symm

end AlgebraicGeometry.Space

end

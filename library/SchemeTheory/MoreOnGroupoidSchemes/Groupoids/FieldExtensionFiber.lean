/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FieldExtensionFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic
public import Preliminaries.Categories.PullbackCancelMono
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation

/-!
# Groupoid schemes over a field are homogeneous

## Main results

* `DCAG.Groupoids.GroupoidScheme.exists_fieldExtension_sourceFiber_iso_mapping_points`: for a
  groupoid scheme with `U = Spec k`, any two points of `R` correspond under an isomorphism of two
  base changes of `s : R ⟶ U` to a field extension of `k`.

## References

* [Stacks Project, Tag 02YE](https://stacks.math.columbia.edu/tag/02YE)
* [Stacks Project, Tag 02YF](https://stacks.math.columbia.edu/tag/02YF)
* [Stacks Project, Tag 04LP](https://stacks.math.columbia.edu/tag/04LP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids.GroupoidScheme

/-- A fibre product with `Spec K` over `Z ≅ Spec k` is a base change along a homomorphism `k ⟶ K`.
-/
private theorem exists_algebra_isPullback_spec_map {k K : Type u} [Field k] [Field K]
    {P X Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Spec (.of K)} {f : X ⟶ Z}
    {g : Spec (.of K) ⟶ Z} (e : Z ≅ Spec (.of k)) (h : IsPullback fst snd f g) :
    ∃ γ : Algebra k K, IsPullback fst snd (f ≫ e.hom)
      (Spec.map (CommRingCat.ofHom (@algebraMap k K _ _ γ))) := by
  refine ⟨(Spec.preimage (g ≫ e.hom)).hom.toAlgebra, ?_⟩
  convert isPullback_comp_mono h e.hom
  exact Spec.map_preimage (g ≫ e.hom)

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `U = Spec k` for a field `k`, and `r` and `r'`
points of `R`. Then there are a field `k'`, two homomorphisms from `k` to `k'`, points of the base
changes of `s : R ⟶ U` along them that lie over `r` and `r'`, and an isomorphism of the base changes
over `Spec k'` that maps the one to the other. -/
@[stacks 04LP "with the base changes along two homomorphisms from `k` to `k'`"]
theorem exists_fieldExtension_sourceFiber_iso_mapping_points
    {S : Scheme.{u}} (G : GroupoidScheme S)
    (k : Type u) [Field k] (e : G.objects.left ≅ Spec (.of k))
    (r r' : G.arrows.left) :
    let s : G.arrows.left ⟶ Spec (.of k) := G.source.left ≫ e.hom
    ∃ (k' : Type u) (_ : Field k') (α β : Algebra k k'),
      let gt : Spec (.of k') ⟶ Spec (.of k) :=
        Spec.map (CommRingCat.ofHom (@algebraMap k k' _ _ α))
      let gs : Spec (.of k') ⟶ Spec (.of k) :=
        Spec.map (CommRingCat.ofHom (@algebraMap k k' _ _ β))
      let P : Scheme.{u} := pullback s gt
      let P' : Scheme.{u} := pullback s gs
      let POver : Over (Spec (.of k')) := Over.mk (pullback.snd s gt)
      let POver' : Over (Spec (.of k')) := Over.mk (pullback.snd s gs)
      ∃ (r₁ : P) (r₂ : P') (φ : POver ≅ POver'),
        φ.hom.left.base r₁ = r₂ ∧
          (pullback.fst s gt).base r₁ = r ∧
          (pullback.fst s gs).base r₂ = r' := by
  intro s
  rw [show s = G.source.left ≫ e.hom from rfl]
  have ht : G.target.left.base r = G.target.left.base r' :=
    e.hom.homeomorph.injective (Subsingleton.elim (α := Spec (.of k)) _ _)
  have h₀ : IsPullback (pullback.fst G.source G.target).left G.comp.left
      G.target.left G.target.left := (target_comp_isPullback G).map (Over.forget S)
  have h₁ : IsPullback (pullback.fst G.source G.target).left (pullback.snd G.source G.target).left
      G.source.left G.target.left :=
    (IsPullback.of_hasPullback G.source G.target).map (Over.forget S)
  have h₂ : IsPullback G.comp.left (pullback.snd G.source G.target).left G.source.left
      G.source.left := (comp_source_isPullback G).map (Over.forget S)
  obtain ⟨ξ, hr, hr'⟩ := Scheme.exists_preimage_of_isPullback h₀ r r' ht
  let q := (pullback.snd G.source G.target).left ξ
  let w := G.arrows.left.fromSpecResidueField q
  have hw := IsPullback.of_hasPullback (pullback.snd G.source G.target).left w
  obtain ⟨α, hT⟩ := exists_algebra_isPullback_spec_map (K := G.arrows.left.residueField q) e
    (hw.paste_horiz h₁)
  obtain ⟨β, hS⟩ := exists_algebra_isPullback_spec_map (K := G.arrows.left.residueField q) e
    (hw.paste_horiz h₂)
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hw ξ
    (default : Spec (G.arrows.left.residueField q)) (Scheme.fromSpecResidueField_apply q _).symm
  refine ⟨G.arrows.left.residueField q, inferInstance, α, β,
    hT.isoPullback.hom z, hS.isoPullback.hom z,
    Over.isoMk (hT.isoPullback.symm ≪≫ hS.isoPullback) (by simp), ?_, ?_, ?_⟩
  · simp only [Over.isoMk_hom_left, Iso.trans_hom, Iso.symm_hom, ← Scheme.Hom.comp_apply,
      Iso.hom_inv_id_assoc]
  · rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_fst, Scheme.Hom.comp_apply, hz, hr]
  · rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_fst, Scheme.Hom.comp_apply, hz, hr']

end DCAG.Groupoids.GroupoidScheme

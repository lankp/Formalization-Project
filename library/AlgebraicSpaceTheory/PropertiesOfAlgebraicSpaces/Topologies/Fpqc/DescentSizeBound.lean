/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/DescentSizeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; statements and proofs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.SetTheory.FlatSurjective
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Flat descent and the size of schemes

If a scheme of the big fppf site of $S$ is the base change of a scheme $W$ along a surjective flat
morphism of the site, then $W$ is a scheme of the site.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_of_flat_surjective`: the target of a flat surjective
  morphism whose source is a scheme of the site is a scheme of the site.
* `AlgebraicGeometry.BigFppfOver.exists_isPullback_of_isPullback_toScheme`: a cartesian square of
  schemes with three corners in the site comes from one of the site.

## References

* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The target of a flat surjective morphism of schemes whose source is contained in a big fppf site
is contained in that site. -/
theorem BigFppfSite.contains_of_flat_surjective (B : BigFppfSite.{u}) {V W : Scheme.{u}} (g : V ⟶ W)
    [Flat g] [Surjective g] (hV : B.Contains V) : B.Contains W :=
  Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit B.cutoff_isStrongPrelimit g hV

/-- Let $T' → T$ be a flat surjective morphism of the big fppf site of $S$, let $V → T'$ be a
morphism of the site and let $W₀$ be a scheme over $T$ with $V = T' ×_T W₀$. Then $W₀$ is, up to
isomorphism, an object $W$ of the site with $V = T' ×_T W$ in the site. -/
theorem BigFppfOver.exists_isPullback_of_isPullback_toScheme {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {T T' V : BigFppfOver B S hS} {f : T' ⟶ T} {p : V ⟶ T'}
    [Surjective ((toScheme B S hS).map f)] [Flat ((toScheme B S hS).map f)]
    {W₀ : Scheme.{u}} {k₀ : (toScheme B S hS).obj V ⟶ W₀} {w₀ : W₀ ⟶ (toScheme B S hS).obj T}
    (h : IsPullback ((toScheme B S hS).map p) k₀ ((toScheme B S hS).map f) w₀) :
    ∃ (W : BigFppfOver B S hS) (w : W ⟶ T) (k : V ⟶ W) (e : (toScheme B S hS).obj W ≅ W₀),
      IsPullback p k f w ∧ (toScheme B S hS).map k ≫ e.hom = k₀ := by
  have : Surjective k₀ := MorphismProperty.of_isPullback h inferInstance
  have : Flat k₀ := MorphismProperty.of_isPullback h inferInstance
  have hW₀ : B.Contains W₀ := B.contains_of_flat_surjective k₀ V.left.property
  let w₁ : B.obj hW₀ ⟶ T.left := B.inclusion.preimage w₀
  let k₁ : V.left ⟶ B.obj hW₀ := B.inclusion.preimage k₀
  have hw₁ : B.inclusion.map w₁ = w₀ := B.inclusion.map_preimage _
  have hk₁ : B.inclusion.map k₁ = k₀ := B.inclusion.map_preimage _
  have hkw : k₁ ≫ w₁ = p.left ≫ f.left := B.inclusion.map_injective <| by
    rw [Functor.map_comp, hw₁, hk₁, Functor.map_comp]
    exact h.w.symm
  let W : BigFppfOver B S hS := Over.mk (w₁ ≫ T.hom)
  let w : W ⟶ T := Over.homMk w₁
  let k : V ⟶ W := Over.homMk k₁ (by
    change k₁ ≫ w₁ ≫ T.hom = V.hom
    rw [← Category.assoc, hkw, Category.assoc, Over.w, Over.w])
  have : (toScheme B S hS).ReflectsIsomorphisms :=
    inferInstanceAs (Over.forget (B.obj hS) ⋙ B.inclusion).ReflectsIsomorphisms
  have : ReflectsLimit (cospan f w) (toScheme B S hS) := reflectsLimit_of_reflectsIsomorphisms _ _
  refine ⟨W, w, k, Iso.refl _, IsPullback.of_map (toScheme B S hS)
    (Over.OverMorphism.ext hkw.symm) ?_, (Category.comp_id _).trans hk₁⟩
  change IsPullback _ (B.inclusion.map k₁) _ (B.inclusion.map w₁)
  rwa [hk₁, hw₁]

end AlgebraicGeometry

end

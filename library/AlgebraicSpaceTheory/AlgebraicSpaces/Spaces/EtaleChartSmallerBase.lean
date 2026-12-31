/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Properties tested on étale charts and a change of base scheme

Let `h : W ⟶ S` be a morphism of a big fppf site and let `k : F ⟶ G` be a morphism of presheaves on
the big fppf site of `W`, with extension `Λ_h k` to that of `S`.  A property of morphisms of
schemes holds on every étale chart of `k` exactly when it holds on every étale chart of `Λ_h k`.

## Main definitions

* `AlgebraicGeometry.Space.toYonedaId`: the morphism from a presheaf to that of the base.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff`,
  `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_comp_iso_iff`: the condition does not change
  under composition with an isomorphism.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_relocalizeMap_iff`: it does not change under
  extension.

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-! ### The étale-chart condition -/

/-- For an isomorphism `e`, the property `P` holds on every étale chart of `e ≫ f` exactly when it
holds on every étale chart of `f`. -/
theorem Space.holdsOnEveryEtaleChart_iso_comp_iff (P : MorphismProperty Scheme.{u})
    {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ F') [IsIso e] (f : F' ⟶ G) :
    Space.HoldsOnEveryEtaleChart B S hS P (e ≫ f) ↔
      Space.HoldsOnEveryEtaleChart B S hS P f := by
  constructor
  · intro hef U V a b m ha hb hsq
    refine hef U V (a ≫ inv e) b m
      ((MorphismProperty.cancel_right_of_respectsIso _ a (inv e)).2 ha) hb ?_
    rw [Category.assoc, ← Category.assoc (inv e), IsIso.inv_hom_id, Category.id_comp]
    exact hsq
  · intro hf U V a b m ha hb hsq
    refine hf U V (a ≫ e) b m
      ((MorphismProperty.cancel_right_of_respectsIso _ a e).2 ha) hb ?_
    rw [Category.assoc]
    exact hsq

/-- For an isomorphism `θ`, the property `P` holds on every étale chart of `f ≫ θ` exactly when it
holds on every étale chart of `f`. -/
theorem Space.holdsOnEveryEtaleChart_comp_iso_iff (P : MorphismProperty Scheme.{u})
    {F G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) (θ : G ⟶ G') [IsIso θ] :
    Space.HoldsOnEveryEtaleChart B S hS P (f ≫ θ) ↔
      Space.HoldsOnEveryEtaleChart B S hS P f := by
  constructor
  · intro hfθ U V a b m ha hb hsq
    refine hfθ U V a (b ≫ θ) m ha
      ((MorphismProperty.cancel_right_of_respectsIso _ b θ).2 hb) ?_
    rw [← Category.assoc, hsq, Category.assoc]
  · intro hf U V a b m ha hb hsq
    refine hf U V a (b ≫ inv θ) m ha
      ((MorphismProperty.cancel_right_of_respectsIso _ b (inv θ)).2 hb) ?_
    rw [← Category.assoc, hsq]
    simp

/-- A commutative square on `k : F ⟶ G`, formed by extensions of charts of `F` and `G`, is the
extension of a commutative square on `k`. -/
private theorem exists_hom_of_relocalizeChart {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {k : F ⟶ G}
    {U' V' : BigFppfOver B S hS} {ψU : U'.left ⟶ B.obj hW} {ψV : V'.left ⟶ B.obj hW}
    {hU : ψU ≫ h = U'.hom} {hV : ψV ≫ h = V'.hom}
    {a : yoneda.obj (Over.mk ψU) ⟶ F} {b : yoneda.obj (Over.mk ψV) ⟶ G} {m' : U' ⟶ V'}
    (sq : yoneda.map m' ≫ yoneda.map (relocalizeBaseHom B W S hW hS h hV) ≫
        relocalizeChart B W S hW hS h b =
      (yoneda.map (relocalizeBaseHom B W S hW hS h hU) ≫ relocalizeChart B W S hW hS h a) ≫
        (OverShriek.relocalizePresheafFunctor h).map k) :
    ∃ m : (Over.mk ψU : BigFppfOver B W hW) ⟶ Over.mk ψV,
      m.left = m'.left ∧ yoneda.map m ≫ b = a ≫ k := by
  have hw : m' ≫ relocalizeBaseHom B W S hW hS h hV ≫ relocalizeOverHom B W S hW hS h _ =
      relocalizeBaseHom B W S hW hS h hU ≫ relocalizeOverHom B W S hW hS h _ := by
    apply yoneda.map_injective
    have := congrArg (· ≫ OverShriek.relocalizeToYoneda h G) sq
    simpa only [Category.assoc, relocalizeToYoneda_naturality B W S hW hS h,
      relocalizeChart_comp_relocalizeToYoneda, ← yoneda.map_comp] using this
  have hl : m'.left ≫ ψV = ψU := by
    simpa [relocalizeOverHom, relocalizeBaseHom] using congrArg Over.Hom.left hw
  let m : (Over.mk ψU : BigFppfOver B W hW) ⟶ Over.mk ψV := Over.homMk m'.left hl
  have hm : relocalizeBaseHom B W S hW hS h hU ≫ (Over.map h).map m =
      m' ≫ relocalizeBaseHom B W S hW hS h hV :=
    Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨m, rfl, relocalizeChart_injective B W S hW hS h
    ((cancel_epi (yoneda.map (relocalizeBaseHom B W S hW hS h hU))).1 ?_)⟩
  rw [← relocalizeChart_naturality, ← relocalizeChart_comp, ← Category.assoc, ← yoneda.map_comp,
    hm, yoneda.map_comp, Category.assoc, sq, Category.assoc]

/-- Let `k` be a morphism of presheaves on the big fppf site of `W`. The property `P` holds on
every étale chart of the extension of `k` along `h : W ⟶ S` exactly when it holds on every étale
chart of `k`. -/
theorem Space.holdsOnEveryEtaleChart_relocalizeMap_iff (P : MorphismProperty Scheme.{u})
    {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} (k : F ⟶ G) :
    Space.HoldsOnEveryEtaleChart B S hS P ((OverShriek.relocalizePresheafFunctor h).map k) ↔
      Space.HoldsOnEveryEtaleChart B W hW P k := by
  constructor
  · intro hbig U₀ V₀ a b m ha hb hsq
    refine hbig ((Over.map h).obj U₀) ((Over.map h).obj V₀)
      (relocalizeChart B W S hW hS h a) (relocalizeChart B W S hW hS h b)
      ((Over.map h).map m)
      ((presheaf_relocalizeChart_iff B W S hW hS h _ a).2 ha)
      ((presheaf_relocalizeChart_iff B W S hW hS h _ b).2 hb) ?_
    rw [relocalizeChart_naturality, relocalizeChart_comp, hsq]
  · intro hsmall U' V' a' b' m' ha' hb' hsq'
    obtain ⟨ψU, hU, a, rfl⟩ := exists_relocalizeChart B W S hW hS h U' a'
    obtain ⟨ψV, hV, b, rfl⟩ := exists_relocalizeChart B W S hW hS h V' b'
    obtain ⟨m, hm, sq⟩ := exists_hom_of_relocalizeChart B W S hW hS h hsq'
    have hP := hsmall _ _ a b m
      ((presheaf_relocalizeChart_iff B W S hW hS h _ a).1
        ((MorphismProperty.cancel_left_of_respectsIso _ (yoneda.map _) _).1 ha'))
      ((presheaf_relocalizeChart_iff B W S hW hS h _ b).1
        ((MorphismProperty.cancel_left_of_respectsIso _ (yoneda.map _) _).1 hb')) sq
    have hm' : (BigFppfOver.toScheme B W hW).map m = (BigFppfOver.toScheme B S hS).map m' :=
      congrArg B.inclusion.map hm
    rw [hm'] at hP
    exact hP

/-! ### The structural morphism of an extension -/

/-- The morphism from a presheaf on the big fppf site of `W` to the representable presheaf of `W`,
which is terminal. -/
def Space.toYonedaId (F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u) :
    F ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hW))) where
  app Z := ↾fun _ ↦ Over.homMk (unop Z).hom (by simp)
  naturality Z Z' f := by
    ext x
    exact Over.OverMorphism.ext (Over.w f.unop).symm

/-- The structural morphism of the extension of the presheaf of `W` is an isomorphism. -/
instance isIso_relocalizeToYoneda_yonedaId :
    IsIso (OverShriek.relocalizeToYoneda h (yoneda.obj (Over.mk (𝟙 (B.obj hW))))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro V
  have key (z : ((OverShriek.relocalizePresheafFunctor h).obj
      (yoneda.obj (Over.mk (𝟙 (B.obj hW))))).obj V) : Over.Hom.left z.1.2 = z.1.1 :=
    (Category.comp_id _).symm.trans (Over.w z.1.2)
  rw [isIso_iff_bijective]
  refine ⟨fun x y hxy ↦ relocalizePresheafFunctor_yoneda_ext h ?_, fun k ↦
    ⟨OverShriek.relocalizeMk h _ k.left (Over.homMk k.left (Category.comp_id _)) (Over.w k),
      Over.OverMorphism.ext rfl⟩⟩
  exact (key x).trans ((congrArg Over.Hom.left hxy).trans (key y).symm)

end AlgebraicGeometry

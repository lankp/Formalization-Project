/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.FiniteTypeSystem

/-!
# Proper morphisms of systems of scheme-theoretic images

Let `S = lim Sᵢ` be a directed limit of Noetherian schemes with affine transition morphisms, and
`f : X ⟶ Y` a morphism of quasi-separated schemes of finite type over `S`.  The schemes `X` and `Y`
are limits of systems of scheme-theoretic images in models over the `Sᵢ`.  If the models over one
stage are related by a proper morphism, then `f` is induced by a morphism of these systems with
proper members.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.exists_morphismAt_isProper_of_isProper_model`: this
  statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01R9, 0CNQ, 0CNR, 0CNV
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe v u

namespace LimitNoetherianSituation

/-- Let `σ ≫ b' = b ≫ τ`, and let `s` and `t` be the restrictions of `σ` and `τ` to scheme-theoretic
images.  Then `s` and `t` commute with the morphisms of images induced by `b` and `b'`. -/
private lemma comp_imageMap_eq {X Y A A' B B' : Scheme.{u}} {x : X ⟶ A} {x' : X ⟶ A'}
    {y : Y ⟶ B} {y' : Y ⟶ B'} {f : X ⟶ Y} {b : A ⟶ B} {b' : A' ⟶ B'} (h : x ≫ b = f ≫ y)
    (h' : x' ≫ b' = f ≫ y') {σ : A ⟶ A'} {τ : B ⟶ B'} {s : x.image ⟶ x'.image}
    {t : y.image ⟶ y'.image} (hs : s ≫ x'.imageι = x.imageι ≫ σ)
    (ht : t ≫ y'.imageι = y.imageι ≫ τ) (hστ : σ ≫ b' = b ≫ τ) :
    s ≫ Scheme.Hom.imageMap x' y' f b' h' = Scheme.Hom.imageMap x y f b h ≫ t := by
  rw [← cancel_mono y'.imageι, Category.assoc, Category.assoc, Scheme.Hom.imageMap_imageι, ht,
    Scheme.Hom.imageMap_imageι_assoc, reassoc_of% hs, hστ]

/-- Let the models of two good diagrams, for `X` and `Y` over a common stage, be related by a proper
morphism that is compatible with `f : X ⟶ Y`.  Then `f` is induced by a morphism of the two systems
of scheme-theoretic images whose members are proper. -/
theorem exists_morphismAt_isProper_of_isProper_model {I : Type v} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    (hi : GX.index = GY.index) (m : GX.W ⟶ GY.W) [IsProper m]
    (hm : m ≫ GY.modelMap = GX.modelMap ≫ D.system.map (eqToHom (congrArg op hi)))
    (ht : GX.toModel ≫ m = f ≫ GY.toModel) :
    ∃ (i : I) (hx : GX.index ≤ i) (hy : GY.index ≤ i)
      (F : MorphismAt D f GX GY i hx hy), ∀ j, IsProper (F.maps.app j) := by
  rcases GX with ⟨ix, WX, mx, tx, cx, lx, qx, ex⟩
  rcases GY with ⟨iy, WY, my, ty, cy, ly, qy, ey⟩
  dsimp at hi hm ht m
  subst iy
  simp only [eqToHom_refl, D.system.map_id, Category.comp_id] at hm
  set GX : GoodDiagram D pX := ⟨ix, WX, mx, tx, cx, lx, qx, ex⟩ with hGX
  set GY : GoodDiagram D pY := ⟨ix, WY, my, ty, cy, ly, qy, ey⟩ with hGY
  let b (j : Over (op ix)) :
      pullback (D.system.map j.hom) mx ⟶ pullback (D.system.map j.hom) my :=
    pullback.map _ _ _ _ (𝟙 _) m (𝟙 _) (by simp) (by simpa using hm.symm)
  have bf (j : Over (op ix)) : b j ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have bs (j : Over (op ix)) : b j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ m :=
    pullback.lift_snd _ _ _
  have hb (j : Over (op ix)) : IsProper (b j) :=
    MorphismProperty.pullbackMap (P := @IsProper)
      (inferInstance : IsProper (𝟙 _)) (inferInstance : IsProper m) (by simp) hm.symm
  have hc (j : Over (op ix)) :
      GoodDiagram.stageMap GX j ≫ b j = f ≫ GoodDiagram.stageMap GY j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, bf, GoodDiagram.stageMap_fst, Category.assoc,
        GoodDiagram.stageMap_fst, ← Category.assoc, hf]
    · rw [Category.assoc, bs, ← Category.assoc, GoodDiagram.stageMap_snd, Category.assoc,
        GoodDiagram.stageMap_snd]
      exact ht
  have hbT : ∀ {j k : Over (op ix)} (a : j ⟶ k),
      GoodDiagram.stageTargetMap GX a ≫ b k = b j ≫ GoodDiagram.stageTargetMap GY a := by
    intro j k a
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, bf, GoodDiagram.stageTargetMap_fst, Category.assoc,
        GoodDiagram.stageTargetMap_fst, ← Category.assoc, bf]
    · rw [Category.assoc, bs, ← Category.assoc, GoodDiagram.stageTargetMap_snd,
        Category.assoc, GoodDiagram.stageTargetMap_snd, bs]
  let τ : GoodDiagram.imageSystem GX ⟶ GoodDiagram.imageSystem GY :=
    { app := fun j ↦ Scheme.Hom.imageMap (GoodDiagram.stageMap GX j)
        (GoodDiagram.stageMap GY j) f (b j) (hc j)
      naturality := fun j k a ↦ comp_imageMap_eq (hc j) (hc k)
        (GoodDiagram.imageTransition_imageι GX a) (GoodDiagram.imageTransition_imageι GY a)
        (hbT a) }
  refine ⟨ix, le_rfl, le_rfl,
    { maps := Functor.whiskerLeft (Over.map ((homOfLE (le_refl ix)).op)) τ
      over_base := fun j ↦ by
        rw [Functor.whiskerLeft_app, Scheme.Hom.imageMap_imageι_assoc, bf]
      induces := fun j ↦ Scheme.Hom.toImage_imageMap _ _ _ _ (hc _) }, fun j ↦ ?_⟩
  set k := (Over.map ((homOfLE (le_refl ix)).op)).obj j with hk
  have := hb k
  exact Scheme.Hom.isProper_imageMap (GoodDiagram.stageMap GX k)
    (GoodDiagram.stageMap GY k) f (b k) (hc k)

end LimitNoetherianSituation

end AlgebraicGeometry

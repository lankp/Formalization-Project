/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and proofs.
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
  obtain ⟨iy, WY, my, ty, cy, ly, qy, ey⟩ := GY
  dsimp at hi hm ht m
  subst iy
  simp only [eqToHom_refl, D.system.map_id, Category.comp_id] at hm
  let GY : GoodDiagram D pY := ⟨_, WY, my, ty, cy, ly, qy, ey⟩
  let b (j : Over (op GX.index)) :
      pullback (D.system.map j.hom) GX.modelMap ⟶
        pullback (D.system.map j.hom) GY.modelMap :=
    pullback.map _ _ _ _ (𝟙 _) m (𝟙 _) (by simp) (by simpa [GY] using hm.symm)
  have hb (j : Over (op GX.index)) : IsProper (b j) :=
    MorphismProperty.pullbackMap (P := @IsProper)
      (inferInstance : IsProper (𝟙 _)) (inferInstance : IsProper m) (by simp) hm.symm
  have hc (j : Over (op GX.index)) : GX.stageMap j ≫ b j = f ≫ GY.stageMap j :=
    pullback.hom_ext (by simp [b, GoodDiagram.stageMap_fst, ← hf])
      (by simpa [b, GoodDiagram.stageMap_snd] using ht)
  have hbT {j k : Over (op GX.index)} (a : j ⟶ k) :
      GX.stageTargetMap a ≫ b k = b j ≫ GY.stageTargetMap a :=
    pullback.hom_ext (by simp [b, GoodDiagram.stageTargetMap_fst])
      (by simp [b, GoodDiagram.stageTargetMap_snd])
  let τ : GX.imageSystem ⟶ GY.imageSystem :=
    { app j := Scheme.Hom.imageMap (GX.stageMap j) (GY.stageMap j) f (b j) (hc j)
      naturality j k a := comp_imageMap_eq (hc j) (hc k)
        (GX.imageTransition_imageι a) (GY.imageTransition_imageι a) (hbT a) }
  exact ⟨GX.index, le_rfl, le_rfl,
    { maps := Functor.whiskerLeft (Over.map ((homOfLE (le_refl GX.index)).op)) τ
      over_base j := by
        rw [Functor.whiskerLeft_app, Scheme.Hom.imageMap_imageι_assoc]
        exact congrArg _ ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
      induces j := Scheme.Hom.toImage_imageMap _ _ _ _ (hc _) },
    fun j ↦ Scheme.Hom.isProper_imageMap _ _ f (b _) (hc _)⟩

end LimitNoetherianSituation

end AlgebraicGeometry

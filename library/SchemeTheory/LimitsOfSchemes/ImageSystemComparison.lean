/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeSystemMorphism.lean,
StacksFrontier/AlgebraicGeometry/Limits/ImageSystemComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.ImageSystemLimit

/-!
# Comparison of the image systems of two good diagrams

The systems of images attached to two good diagrams for the same scheme over a limit of Noetherian
schemes are isomorphic on a common tail, naturally at late stages.

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.restrict`,
  `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.id`,
  `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.comp`: restriction to a later tail,
  identity and composition.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.exists_eventual_iso_imageSystem`: the isomorphism.
* `AlgebraicGeometry.LimitNoetherianSituation.eventually_natural_imageSystem_comparison`: its
  naturality.

## References

* [Stacks Project, Tag 0CNS](https://stacks.math.columbia.edu/tag/0CNS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- A morphism of schemes over the limit comes from a morphism of the systems of images on a
sufficiently late common tail. -/
@[stacks 0CNR "existence"]
theorem exists_morphismAt (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (hf : f ≫ pY = pX)
    [QuasiSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
    [QuasiSeparated pY] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (GX : GoodDiagram D pX) (GY : GoodDiagram D pY) :
    ∃ (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀),
      Nonempty (MorphismAt D f GX GY i₀ hX hY) :=
  exists_morphismAt_of_isLimit D f hf GX GY (GoodDiagram.isLimitImageCone D pX GX)

/-- Two system morphisms inducing the same morphism on the limits agree at every sufficiently late
stage. -/
@[stacks 0CNR "eventual uniqueness"]
theorem eventually_eq_morphismAt (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀)
    (F G : MorphismAt D f GX GY i₀ hX hY) :
    ∃ (i₃ : I) (_hi : i₀ ≤ i₃),
      ∀ (j : Over (op i₀)) (_hj : i₃ ≤ unop j.left),
        F.maps.app j = G.maps.app j :=
  have _ := GX.quasiCompact_toLimit
  have _ := GX.locallyOfFiniteType_toLimit
  have _ := GX.quasiSeparated_toLimit
  eventually_eq_morphismAt_of_isLimit D f GX GY i₀ hX hY F G
    (GoodDiagram.isLimitImageCone D pX GX)

end LimitNoetherianSituation

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-! ### Operations on morphisms of image systems -/

namespace MorphismAt

/-- A morphism of image systems starting at `i₀` restricts to one starting at a later stage `i₁`. -/
noncomputable def restrict (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    (f : X ⟶ Y) (GX : GoodDiagram D pX) (GY : GoodDiagram D pY)
    {i₀ i₁ : I} (k : i₀ ≤ i₁) {hX : GX.index ≤ i₀} {hY : GY.index ≤ i₀}
    (F : MorphismAt D f GX GY i₀ hX hY) :
    MorphismAt D f GX GY i₁ (hX.trans k) (hY.trans k) := by
  let R : Over (op i₁) ⥤ Over (op i₀) := Over.map ((homOfLE k).op)
  exact ⟨{ app j := F.maps.app (R.obj j), naturality _ _ a := F.maps.naturality (R.map a) },
    fun j ↦ F.over_base (R.obj j), fun j ↦ F.induces (R.obj j)⟩

/-- The identity morphism of the image system of a good diagram. -/
noncomputable def id (D : LimitNoetherianSituation.{v, u} I)
    {X : Scheme.{u}} {p : X ⟶ D.limitScheme}
    (G : GoodDiagram D p) (i₀ : I) (h : G.index ≤ i₀) :
    MorphismAt D (𝟙 X) G G i₀ h h where
  maps := 𝟙 _
  over_base := by intro j; rfl
  induces := by
    intro j
    dsimp only [GoodDiagram.imageCone, Functor.const_obj_obj]
    calc
      _ ≫ 𝟙 _ = _ := Category.comp_id _
      _ = 𝟙 _ ≫ _ := (Category.id_comp _).symm

/-- Composition of morphisms of image systems. -/
noncomputable def comp (D : LimitNoetherianSituation.{v, u} I)
    {X Y Z : Scheme.{u}} {pX : X ⟶ D.limitScheme}
    {pY : Y ⟶ D.limitScheme} {pZ : Z ⟶ D.limitScheme}
    (f : X ⟶ Y) (g : Y ⟶ Z) (GX : GoodDiagram D pX)
    (GY : GoodDiagram D pY) (GZ : GoodDiagram D pZ)
    (i₀ : I) (hX : GX.index ≤ i₀) (hY : GY.index ≤ i₀)
    (hZ : GZ.index ≤ i₀)
    (F : MorphismAt D f GX GY i₀ hX hY)
    (G : MorphismAt D g GY GZ i₀ hY hZ) :
    MorphismAt D (f ≫ g) GX GZ i₀ hX hZ where
  maps := F.maps ≫ G.maps
  over_base := by
    intro j
    change (F.maps.app j ≫ G.maps.app j) ≫
      (GoodDiagram.stageMap GZ
        ((Over.map ((homOfLE hZ).op)).obj j)).imageι ≫
      pullback.fst _ _ = _
    have hG := G.over_base j
    have hF := F.over_base j
    cat_disch
  induces := by
    intro j
    let qX := GoodDiagram.stageMap GX ((Over.map ((homOfLE hX).op)).obj j)
    let qY := GoodDiagram.stageMap GY ((Over.map ((homOfLE hY).op)).obj j)
    let qZ := GoodDiagram.stageMap GZ ((Over.map ((homOfLE hZ).op)).obj j)
    let mF : qX.image ⟶ qY.image := F.maps.app j
    let mG : qY.image ⟶ qZ.image := G.maps.app j
    have hF : qX.toImage ≫ mF = f ≫ qY.toImage := by
      simpa [qX, qY, mF, GoodDiagram.imageCone, GoodDiagram.imageSystem,
        Functor.const_obj_obj, Functor.comp_obj] using F.induces j
    have hG : qY.toImage ≫ mG = g ≫ qZ.toImage := by
      simpa [qY, qZ, mG, GoodDiagram.imageCone, GoodDiagram.imageSystem,
        Functor.const_obj_obj, Functor.comp_obj] using G.induces j
    change qX.toImage ≫ (mF ≫ mG) = (f ≫ g) ≫ qZ.toImage
    rw [← Category.assoc, hF, Category.assoc, hG, ← Category.assoc]

end MorphismAt

/-- A morphism of image systems over `f` is one over any `f'` equal to `f`, with the same maps. -/
private noncomputable def MorphismAt.ofEq (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}
    {f f' : X ⟶ Y} (e : f = f') {GX : GoodDiagram D pX} {GY : GoodDiagram D pY}
    {i₀ : I} {hX : GX.index ≤ i₀} {hY : GY.index ≤ i₀} (F : MorphismAt D f GX GY i₀ hX hY) :
    MorphismAt D f' GX GY i₀ hX hY :=
  ⟨F.maps, F.over_base, fun j ↦ by subst e; exact F.induces j⟩

/-! ### Independence of the choice of good diagram -/

/-- The composite of two morphisms of image systems inducing the identity of `X` is the identity at
all late stages. -/
private theorem eventually_comp_eq_id (D : LimitNoetherianSituation.{v, u} I)
    {X : Scheme.{u}} (p : X ⟶ D.limitScheme)
    (G₁ G₂ : GoodDiagram D p) (i₀ : I) (h₁ : G₁.index ≤ i₀) (h₂ : G₂.index ≤ i₀)
    (F : MorphismAt D (𝟙 X) G₁ G₂ i₀ h₁ h₂) (G : MorphismAt D (𝟙 X) G₂ G₁ i₀ h₂ h₁) :
    ∃ i₁ ≥ i₀, ∀ j : Over (op i₀), i₁ ≤ unop j.left → F.maps.app j ≫ G.maps.app j = 𝟙 _ := by
  obtain ⟨i₁, h, heq⟩ := eventually_eq_morphismAt D (𝟙 X) G₁ G₁ i₀ h₁ h₁
    (MorphismAt.ofEq D (Category.id_comp (𝟙 X))
      (MorphismAt.comp D (𝟙 X) (𝟙 X) G₁ G₂ G₁ i₀ h₁ h₂ h₁ F G)) (MorphismAt.id D G₁ i₀ h₁)
  exact ⟨i₁, h, heq⟩

/-- The systems of two good diagrams for the same scheme over the limit are isomorphic on a common
tail, over the base system and inducing the identity of `X`. -/
@[stacks 0CNS "eventual isomorphism"]
theorem exists_eventual_iso_imageSystem [FinallySmall.{u} I]
    (D : LimitNoetherianSituation.{v, u} I)
    {X : Scheme.{u}} (p : X ⟶ D.limitScheme)
    [QuasiSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (G₁ G₂ : GoodDiagram D p) :
    ∃ (i₀ : I) (h₁ : G₁.index ≤ i₀) (h₂ : G₂.index ≤ i₀)
      (F : MorphismAt D (𝟙 X) G₁ G₂ i₀ h₁ h₂)
      (G : MorphismAt D (𝟙 X) G₂ G₁ i₀ h₂ h₁),
      ∀ j : Over (op i₀),
        (F.maps.app j ≫ G.maps.app j = 𝟙 _) ∧
        (G.maps.app j ≫ F.maps.app j = 𝟙 _) := by
  obtain ⟨iF, hF₁, hF₂, ⟨F₀⟩⟩ := exists_morphismAt D (𝟙 X) (by simp) G₁ G₂
  obtain ⟨iG, hG₂, hG₁, ⟨G₀⟩⟩ := exists_morphismAt D (𝟙 X) (by simp) G₂ G₁
  obtain ⟨i₀, kF, kG⟩ := exists_ge_ge iF iG
  let F := MorphismAt.restrict D (𝟙 X) G₁ G₂ kF F₀
  let G := MorphismAt.restrict D (𝟙 X) G₂ G₁ kG G₀
  obtain ⟨i₁, h₁, hFG⟩ := eventually_comp_eq_id D p G₁ G₂ i₀ _ _ F G
  obtain ⟨i₂, h₂, hGF⟩ := eventually_comp_eq_id D p G₂ G₁ i₀ _ _ G F
  obtain ⟨k, k₁, k₂⟩ := exists_ge_ge i₁ i₂
  refine ⟨k, _, _, MorphismAt.restrict D (𝟙 X) G₁ G₂ (h₁.trans k₁) F,
    MorphismAt.restrict D (𝟙 X) G₂ G₁ (h₁.trans k₁) G, fun j ↦ ?_⟩
  have hj : k ≤ unop j.left := leOfHom j.hom.unop
  exact ⟨hFG ((Over.map (homOfLE (h₁.trans k₁)).op).obj j) (k₁.trans hj),
    hGF ((Over.map (homOfLE (h₁.trans k₁)).op).obj j) (k₂.trans hj)⟩

/-- The comparison between the systems of two choices of good diagrams commutes, at late stages,
with any morphism of schemes over the limit. -/
@[stacks 0CNS "naturality"]
theorem eventually_natural_imageSystem_comparison [FinallySmall.{u} I]
    (D : LimitNoetherianSituation.{v, u} I)
    {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme}
    {pY : Y ⟶ D.limitScheme} (f : X ⟶ Y)
    [QuasiSeparated pX] [LocallyOfFiniteType pX] [QuasiCompact pX]
    (GX₁ GX₂ : GoodDiagram D pX) (GY₁ GY₂ : GoodDiagram D pY)
    (i₀ : I) (hX₁ : GX₁.index ≤ i₀) (hX₂ : GX₂.index ≤ i₀)
    (hY₁ : GY₁.index ≤ i₀) (hY₂ : GY₂.index ≤ i₀)
    (FX : MorphismAt D (𝟙 X) GX₁ GX₂ i₀ hX₁ hX₂)
    (FY : MorphismAt D (𝟙 Y) GY₁ GY₂ i₀ hY₁ hY₂)
    (H₁ : MorphismAt D f GX₁ GY₁ i₀ hX₁ hY₁)
    (H₂ : MorphismAt D f GX₂ GY₂ i₀ hX₂ hY₂) :
    ∃ (i₃ : I) (_ : i₀ ≤ i₃),
      ∀ (j : Over (op i₀)) (_ : i₃ ≤ unop j.left),
        H₁.maps.app j ≫ FY.maps.app j =
          FX.maps.app j ≫ H₂.maps.app j := by
  let L₀ := MorphismAt.comp D f (𝟙 Y) GX₁ GY₁ GY₂ i₀ hX₁ hY₁ hY₂ H₁ FY
  let R₀ := MorphismAt.comp D (𝟙 X) f GX₁ GX₂ GY₂ i₀ hX₁ hX₂ hY₂ FX H₂
  let L := MorphismAt.ofEq D (Category.comp_id f) L₀
  let R := MorphismAt.ofEq D (Category.id_comp f) R₀
  obtain ⟨i₃, hi₀, hEq⟩ :=
    eventually_eq_morphismAt D f GX₁ GY₂ i₀ hX₁ hY₂ L R
  refine ⟨i₃, hi₀, ?_⟩
  intro j hj
  have h := hEq j hj
  simpa [L, R, L₀, R₀, MorphismAt.ofEq, MorphismAt.comp, NatTrans.comp_app] using h

end LimitNoetherianSituation

end AlgebraicGeometry

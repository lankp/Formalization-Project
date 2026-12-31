/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartDiagramCofinal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource

/-!
# Affine chart diagrams are cofinal over every étale chart of the source

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`.  A chart diagram over `f`
(`AlgebraicGeometry.Space.ChartDiagram`) is a commuting square of étale charts.  An affine étale
chart of `X` need not map into one affine étale chart of `Y`.  But the charts of `X` in the
diagrams with two affine charts cover every étale chart of `X`.

## Main definitions

* `AlgebraicGeometry.Space.openSubMap`: a morphism of the big fppf site, restricted to open
  subschemes of its source and target.
* `AlgebraicGeometry.Space.ChartDiagram.restrictOpens`: a chart diagram, restricted to open
  subschemes of its two charts.

## Main results

* `AlgebraicGeometry.Space.exists_affine_chartDiagram_ofArrows`: a covering family of affine
  charts in affine chart diagrams.
* `AlgebraicGeometry.Space.generate_affineChartDiagram_mem_topology`: the covering sieve these
  charts generate.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### Restricting a morphism of the site to open subschemes -/

section OpenSubMap

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {A A' : BigFppfOver B S hS} (g : A ⟶ A')
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens)
    (O' : ((BigFppfOver.toScheme B S hS).obj A').Opens)
    (h : O ≤ (BigFppfOver.toScheme B S hS).map g ⁻¹ᵁ O')

/-- The morphism of schemes of the site underlying `openSubMap`: the restriction of `g` to the two
opens. -/
noncomputable def openSubLeft : (openSub A O).left ⟶ (openSub A' O').left :=
  B.inclusion.preimage
    (show B.inclusion.obj ⟨(O : Scheme),
        lt_of_le_of_lt (Scheme.size_coe_opens_le _ O) A.left.property⟩ ⟶
      B.inclusion.obj ⟨(O' : Scheme),
        lt_of_le_of_lt (Scheme.size_coe_opens_le _ O') A'.left.property⟩ from
      ((BigFppfOver.toScheme B S hS).map g).resLE O' O h)

/-- `openSubLeft` is the restriction of the morphism of schemes underlying `g`. -/
theorem inclusion_map_openSubLeft :
    B.inclusion.map (openSubLeft g O O' h) =
      ((BigFppfOver.toScheme B S hS).map g).resLE O' O h :=
  B.inclusion.map_preimage _

/-- `openSubLeft` is compatible with the inclusions of the open subschemes. -/
theorem openSubLeft_comp_left :
    openSubLeft g O O' h ≫ (openSubHom A' O').left = (openSubHom A O).left ≫ g.left := by
  refine B.inclusion.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, inclusion_map_openSubLeft,
    show B.inclusion.map (openSubHom A' O').left = Scheme.Opens.ι O' from
      B.inclusion.map_preimage _,
    show B.inclusion.map (openSubHom A O).left = Scheme.Opens.ι O from
      B.inclusion.map_preimage _]
  exact Scheme.Hom.resLE_comp_ι _ h

/-- The restriction of a morphism of the big fppf site of `S` to an open subscheme of its source and
an open subscheme of its target that contains the image. -/
noncomputable def openSubMap : openSub A O ⟶ openSub A' O' :=
  Over.homMk (openSubLeft g O O' h) (by
    have h1 : (openSubHom A' O').left ≫ A'.hom = (openSub A' O').hom := Over.w _
    have h2 : (openSubHom A O).left ≫ A.hom = (openSub A O).hom := Over.w _
    rw [← h1, ← h2, ← Category.assoc, openSubLeft_comp_left, Category.assoc, Over.w g])

/-- The morphism of schemes underlying `openSubMap` is the restriction of the one underlying `g`. -/
theorem toScheme_map_openSubMap :
    (BigFppfOver.toScheme B S hS).map (openSubMap g O O' h) =
      ((BigFppfOver.toScheme B S hS).map g).resLE O' O h :=
  inclusion_map_openSubLeft g O O' h

/-- `openSubMap` is compatible with the inclusions of the open subschemes. -/
theorem openSubMap_comp_openSubHom :
    openSubMap g O O' h ≫ openSubHom A' O' = openSubHom A O ≫ g :=
  Over.OverMorphism.ext (openSubLeft_comp_left g O O' h)

end OpenSubMap

/-! ### Restricting a chart diagram to open subschemes of its charts -/

section RestrictOpens

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y} (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (O : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj d.U)).Opens)
    (P : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj d.V)).Opens)
    (h : O ≤ (BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ P)

/-- The restriction of a chart diagram over `f` to an open subscheme of its chart of `X` and an open
subscheme of its chart of `Y` that contains the image. -/
noncomputable def ChartDiagram.restrictOpens : ChartDiagram B S hS X.1 Y.1 f.hom where
  U := openChart B S hS X.1 d.U O
  V := openChart B S hS Y.1 d.V P
  g := openSubMap d.g O P h
  comm := by
    change (yoneda.map (openSubHom _ O) ≫ d.U.1.hom) ≫ f.hom =
      yoneda.map (openSubMap d.g O P h) ≫ yoneda.map (openSubHom _ P) ≫ d.V.1.hom
    rw [← Category.assoc (yoneda.map (openSubMap d.g O P h)), ← Functor.map_comp,
      openSubMap_comp_openSubHom, Functor.map_comp]
    simp only [Category.assoc, d.comm]

end RestrictOpens

/-! ### Cofinality of the affine chart diagrams -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Every étale chart `U` of `X` is the target of a surjective morphism of étale charts from the
chart of `X` in a chart diagram over `f`. -/
theorem exists_chartDiagram_surjective (f : X ⟶ Y) (U : SmallEtale B S hS X.1) :
    ∃ (d : ChartDiagram B S hS X.1 Y.1 f.hom) (w : d.U ⟶ U),
      Function.Surjective
        ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map w)) := by
  obtain ⟨V, b, hbS, hbE⟩ := Y.2.exists_atlas
  obtain ⟨W, p, α, hcomm, hpS, hpE⟩ :=
    exists_surjective_etale_presentation_lift B S hS
      (isAlgebraicSpace_yoneda B S hS ((SmallEtale.toOver B S hS X.1).obj U)) Y.2
      (U.1.hom ≫ f.hom) V b hbS hbE
  obtain ⟨p, rfl⟩ := yoneda.map_surjective p
  have hp : ∀ Q : MorphismProperty Scheme.{u},
      (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map p) →
        Q ((BigFppfOver.toScheme B S hS).map p) :=
    fun Q hp ↦ MorphismProperty.of_relative_map
      (P := MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)) (F := yoneda) hp
  exact ⟨
    { U := ⟨CostructuredArrow.mk (yoneda.map p ≫ U.1.hom),
        etale_comp_of_scheme B S hS _ U.1.hom (hp _ hpE) U.property⟩
      V := ⟨CostructuredArrow.mk b, hbE⟩
      g := α
      comm := (Category.assoc _ _ _).trans hcomm },
    ObjectProperty.homMk (CostructuredArrow.homMk p rfl), (hp _ hpS).surj⟩

/-- Every étale chart `U` of `X` has a covering family of affine étale charts, each of which is the
chart of `X` in a chart diagram over `f` whose chart of `Y` is affine. -/
@[stacks 03G2 "affine chart diagrams are cofinal: covering family"]
theorem exists_affine_chartDiagram_ofArrows (f : X ⟶ Y) (U : SmallEtale B S hS X.1) :
    ∃ (I : Type u) (W : I → SmallEtale B S hS X.1) (a : ∀ i, W i ⟶ U)
      (d : I → ChartDiagram B S hS X.1 Y.1 f.hom),
      (∀ i, (d i).U = W i) ∧
      (∀ i, IsAffine ((SmallEtale.toOver B S hS X.1 ⋙
        BigFppfOver.toScheme B S hS).obj (W i))) ∧
      (∀ i, IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙
        BigFppfOver.toScheme B S hS).obj (d i).V)) ∧
      Sieve.ofArrows W a ∈ SmallEtale.topology B S hS X.1 U := by
  obtain ⟨d, w, hw⟩ := exists_chartDiagram_surjective B S hS f U
  refine ⟨Σ P : ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS Y.1).obj d.V)).affineOpens,
      { O : ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS X.1).obj d.U)).affineOpens //
        O.1 ≤ (BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ P.1 },
    fun i ↦ openChart B S hS X.1 d.U i.2.1.1,
    fun i ↦ openChartInclusion B S hS X.1 d.U i.2.1.1 ≫ w,
    fun i ↦ d.restrictOpens i.2.1.1 i.1.1 i.2.2,
    fun _ ↦ rfl, fun i ↦ inferInstanceAs (IsAffine (i.2.1.1 : Scheme)),
    fun i ↦ inferInstanceAs (IsAffine (i.1.1 : Scheme)),
    SmallEtale.ofArrows_mem_topology B S hS X.1 _ _ ?_⟩
  rw [_root_.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS X.1 _⟩
  obtain ⟨z, rfl⟩ := hw x
  obtain ⟨P, hP, hzP, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens _)
      (TopologicalSpace.Opens.mem_top ((BigFppfOver.toScheme B S hS).map d.g z))
  obtain ⟨O, hO, hzO, hOP⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens _)
      (show z ∈ (BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ P from hzP)
  refine ⟨⟨⟨P, hP⟩, ⟨⟨O, hO⟩, hOP⟩⟩, (⟨z, hzO⟩ : O), ?_⟩
  rw [Functor.map_comp, Functor.map_comp, toScheme_map_toOver_map_openChartInclusion]
  exact congrArg _ (Scheme.Opens.ι_apply _ _)

/-- Let `Q` be a condition that holds for all affine étale charts of `Y`. The affine étale charts of
`X` that belong to a chart diagram over `f` whose chart of `Y` is affine and satisfies `Q` generate
a covering sieve of every étale chart of `X`. -/
@[stacks 03G2 "affine chart diagrams are cofinal: covering sieve"]
theorem generate_affineChartDiagram_mem_topology (f : X ⟶ Y)
    (Q : SmallEtale B S hS Y.1 → Prop)
    (hQ : ∀ V : SmallEtale B S hS Y.1,
      IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj V) → Q V)
    (U : SmallEtale B S hS X.1) :
    Sieve.generate (fun (Z : SmallEtale B S hS X.1) (_ : Z ⟶ U) ↦
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj Z) ∧
      ∃ d : ChartDiagram B S hS X.1 Y.1 f.hom, ∃ _ : d.U = Z,
        IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V) ∧
          Q d.V) ∈ SmallEtale.topology B S hS X.1 U := by
  obtain ⟨I, W, a, d, hdU, haff, haffV, hcov⟩ :=
    exists_affine_chartDiagram_ofArrows B S hS f U
  refine GrothendieckTopology.superset_covering _ ?_ hcov
  rintro Z g ⟨T, k, l, ⟨i⟩, rfl⟩
  exact ⟨_, k, a i, ⟨haff i, d i, hdU i, haffV i, hQ _ (haffV i)⟩, rfl⟩

end AlgebraicGeometry.Space

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionFlatDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ClosedImmersionStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
public import Preliminaries.Tags.StacksAttribute

/-!
# Relative flatness of the direct image along a closed immersion

Let $i \colon Z \to X$ be a closed immersion of algebraic spaces over `T` and let `G` be an
$\mathcal{O}_Z$-module.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtGeometricPoint_chartDirectImage_iff`: $i_*G$ is flat over `T`
  at the image of a geometric point of `Z` if and only if `G` is flat over `T` at the point.
* `AlgebraicGeometry.Space.isFlatOver_of_isFlatOver_chartDirectImage`: if $i_*G$ is flat over `T`,
  then so is `G`.

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {Z X T : AlgebraicSpaces B S hS}

/-- For a closed immersion `i : Z ⟶ X`, a morphism `g : X ⟶ T` and an $\mathcal{O}_Z$-module `G`,
the direct image $i_*G$ is flat over `T` at the image of a geometric point of `Z` if and only if `G`
is flat over `T` at the point. -/
theorem isFlatOverAtGeometricPoint_chartDirectImage_iff (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (g : X ⟶ T)
    (G : Modules.{u, m} B S hS Z.1 Z.2) (zbar : GeometricPoint B S hS Z.1) :
    IsFlatOverAtGeometricPoint B S hS g (chartDirectImage B S hS i hi G)
        (geometricPointMap i.hom zbar) ↔
      IsFlatOverAtGeometricPoint B S hS (i ≫ g) G zbar := by
  set xbar := geometricPointMap i.hom zbar
  set Rt := etaleLocalRing B S hS T.1 (geometricPointMap g.hom xbar)
  set N := geometricModuleStalk B S hS X xbar (chartDirectImage B S hS i hi G)
  set M := geometricModuleStalk B S hS Z zbar G
  set α := etaleLocalRingMap Z.2 i.hom zbar
  set β := etaleLocalRingMap X.2 g.hom xbar
  set γ := etaleLocalRingMap Z.2 (i ≫ g).hom zbar
  have hαγ : γ = α.comp β := (etaleLocalRingMap_comp Z.2 X.2 i.hom g.hom zbar).symm
  let _ : Module Rt N := Module.compHom N β
  let _ : Module Rt M := Module.compHom M γ
  let Φ := geometricStalkPushforwardMap B S hS i hi zbar G
  let e : N ≃+ M := AddEquiv.ofBijective Φ
    ⟨injective_geometricStalkPushforwardMap B S hS i hi zbar G,
      surjective_geometricStalkPushforwardMap B S hS i hi zbar G⟩
  have hsmul : ∀ (c : Rt) (z : N), e (c • z) = c • e z := by
    intro c z
    change Φ (β c • z) = γ c • Φ z
    refine Eq.trans (geometricStalkPushforwardMap_smul B S hS i hi zbar G (β c) z) ?_
    exact congrArg (fun r ↦ r • Φ z) (RingHom.congr_fun hαγ c).symm
  exact Module.Flat.equiv_iff (e.toLinearEquiv hsmul)

/-- Every geometric point of a space over `T` lies over a point of the source of some diagram of
étale charts. -/
private theorem exists_chartDiagram_chartPoint {Y : AlgebraicSpaces B S hS} (f : Y ⟶ T)
    (ybar : GeometricPoint B S hS Y.1) :
    ∃ (d : ChartDiagram B S hS Y.1 T.1 f.hom) (u : chartScheme d.U),
      ChartPoint B S hS d.U.obj.left d.U.obj.hom u ybar.image := by
  obtain ⟨V₀, b, hbSurjective, hbEtale⟩ := T.2.exists_atlas
  obtain ⟨U₀, a, k, hcomm, haSurjective, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS Y.2 T.2 f.hom V₀ b
      hbSurjective hbEtale
  obtain ⟨y, hy⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.2 U₀ a).mp
    haSurjective ybar.image
  exact ⟨{ U := ⟨CostructuredArrow.mk a, haEtale⟩, V := ⟨CostructuredArrow.mk b, hbEtale⟩
           g := k, comm := hcomm }, pointsToScheme B S hS U₀ y,
    hy ▸ chartPoint_pointsToScheme B S hS U₀ a y⟩

/-- If `G` is flat over `T`, then its direct image along a closed immersion is flat over `T` at the
geometric points of the image. -/
theorem isFlatOverAtGeometricPoint_chartDirectImage_of_isFlatOver (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (g : X ⟶ T)
    (G : Modules.{u, u} B S hS Z.1 Z.2) [G.IsQuasicoherentOnSite]
    (h : IsFlatOver B S hS Z.2 (i ≫ g).hom G) (zbar : GeometricPoint B S hS Z.1) :
    IsFlatOverAtGeometricPoint B S hS g (chartDirectImage B S hS i hi G)
      (geometricPointMap i.hom zbar) := by
  refine (isFlatOverAtGeometricPoint_chartDirectImage_iff B S hS i hi g G zbar).2 ?_
  obtain ⟨d, u, hcp⟩ := exists_chartDiagram_chartPoint B S hS (i ≫ g) zbar
  obtain ⟨q, hq, -⟩ := exists_chartLift_of_chartPoint B S hS Z.2 zbar d.U _ hcp
  exact (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS (i ≫ g) G
    ⟨d.U, q, hq⟩ d.V d.g d.comm).1 (h d _)

/-- A quasi-coherent module whose direct image along a closed immersion is quasi-coherent and flat
over `T` is flat over `T`. -/
theorem isFlatOver_of_isFlatOver_chartDirectImage (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (g : X ⟶ T)
    (G : Modules.{u, u} B S hS Z.1 Z.2) [G.IsQuasicoherentOnSite]
    [(chartDirectImage B S hS i hi G).IsQuasicoherentOnSite]
    (h : IsFlatOver B S hS X.2 g.hom (chartDirectImage B S hS i hi G)) :
    IsFlatOver B S hS Z.2 (i ≫ g).hom G := by
  intro d z
  obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS d.U.obj.left z
  obtain ⟨zbar, hzbar⟩ := exists_geometricRepresentative B S hS Z.1
    (pointsMap B S hS (yoneda.obj d.U.obj.left) d.U.obj.hom
      (p.class B S hS (yoneda.obj d.U.obj.left)))
  obtain ⟨q, hq, rfl⟩ := exists_chartLift_of_chartPoint B S hS Z.2 zbar d.U z ⟨p, hp, hzbar.symm⟩
  refine (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS (i ≫ g) G
    ⟨d.U, q, hq⟩ d.V d.g d.comm).2 ?_
  refine (isFlatOverAtGeometricPoint_chartDirectImage_iff B S hS i hi g G zbar).1 ?_
  refine (isFlatOverAt_exists_chartDiagram_iff_isFlatOverAtGeometricPoint B S hS g
    (chartDirectImage B S hS i hi G) (geometricPointMap i.hom zbar)).1 ?_
  obtain ⟨d, u, hcp⟩ := exists_chartDiagram_chartPoint B S hS g (geometricPointMap i.hom zbar)
  exact ⟨d, u, hcp, h _ _⟩

end AlgebraicGeometry.Space

end

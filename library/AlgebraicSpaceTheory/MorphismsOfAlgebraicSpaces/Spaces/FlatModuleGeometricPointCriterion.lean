/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleGeometricPointCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MoreOnMorphisms.Fibres
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# Flatness over the target at all geometric points

Let `f : X ⟶ Y` be a morphism of algebraic spaces. A quasi-coherent `𝒪_X`-module `F` is flat over
`Y` if and only if the stalk `F_{x̄}` is flat over `𝒪_{Y, ȳ}` for every geometric point `x̄` of `X`.
It is enough to test flatness on one square of étale charts that is surjective on `X`.

## References

* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- A point of a chart lies above its image in `X`. -/
private theorem chartPoint_pointsToScheme_of_eq (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (y : points B S hS (yoneda.obj U)) {x : points B S hS X}
    (h : pointsMap B S hS (yoneda.obj U) a y = x) :
    ChartPoint B S hS U a (pointsToScheme B S hS U y) x :=
  h ▸ chartPoint_pointsToScheme B S hS U a y

/-- Every point of an étale chart of `X` is the image of a lift of a geometric point of `X`. -/
theorem exists_geometricPoint_chartLift (hX' : IsAlgebraicSpace B S hS X)
    (U : SmallEtale B S hS X) (u : chartScheme U) :
    ∃ (xbar : GeometricPoint B S hS X) (q : xbar.val.siteObject ⟶ U.obj.left)
      (_ : U.obj.hom.app (Opposite.op xbar.val.siteObject) q = xbar.val.value),
      ((BigFppfOver.toScheme B S hS).map q)
        (IsLocalRing.closedPoint xbar.val.carrier) = u := by
  obtain ⟨z, hz⟩ := surjective_pointsToScheme B S hS U.obj.left u
  obtain ⟨xbar, hxbar⟩ := exists_geometricRepresentative B S hS X
    (pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom z)
  exact ⟨xbar, exists_chartLift_of_chartPoint B S hS hX' xbar U u
    (hz ▸ chartPoint_pointsToScheme_of_eq B S hS U.obj.left U.obj.hom z hxbar.symm)⟩

/-- Let `F` be a quasi-coherent `𝒪_X`-module that is flat on one square of étale charts whose source
is surjective on the points of `X`. Then `F_{x̄}` is flat over `𝒪_{Y, ȳ}` for every geometric point
`x̄` of `X`. -/
theorem isFlatOver_of_isFlatOverOnChartDiagram_of_surjective
    {Xs Ys : AlgebraicSpaces B S hS} (f : Xs ⟶ Ys)
    (F : Modules.{u, u} B S hS Xs.1 Xs.2) [F.IsQuasicoherentOnSite]
    (d : ChartDiagram B S hS Xs.1 Ys.1 f.hom)
    (hd : Function.Surjective
      (pointsMap B S hS (yoneda.obj d.U.obj.left) d.U.obj.hom))
    (h : IsFlatOverOnChartDiagram B S hS Xs.2 F d) (xbar : GeometricPoint B S hS Xs.1) :
    IsFlatOverAtGeometricPoint B S hS f F xbar := by
  obtain ⟨y, hy⟩ := hd xbar.image
  obtain ⟨q, hq, -⟩ := exists_chartLift_of_chartPoint B S hS Xs.2 xbar d.U _
    (chartPoint_pointsToScheme_of_eq B S hS d.U.obj.left d.U.obj.hom y hy)
  exact (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f F
    ⟨d.U, q, hq⟩ d.V d.g d.comm).1 (h _)

/-- A quasi-coherent `𝒪_X`-module `F` is flat over `Y` if and only if `F_{x̄}` is flat over `𝒪_{Y,
ȳ}` for every geometric point `x̄` of `X`. -/
theorem isFlatOver_iff_forall_isFlatOverAtGeometricPoint {Xs Ys : AlgebraicSpaces B S hS}
    (f : Xs ⟶ Ys) (F : Modules.{u, u} B S hS Xs.1 Xs.2) [F.IsQuasicoherentOnSite] :
    IsFlatOver B S hS Xs.2 f.hom F ↔
      ∀ xbar : GeometricPoint B S hS Xs.1, IsFlatOverAtGeometricPoint B S hS f F xbar := by
  constructor
  · intro hflat xbar
    obtain ⟨V₀, b, hbSurjective, hbEtale⟩ := Ys.2.exists_atlas
    obtain ⟨U₀, a, g, hcomm, haSurjective, haEtale⟩ :=
      exists_surjective_etale_presentation_lift B S hS Xs.2 Ys.2 f.hom V₀ b
        hbSurjective hbEtale
    exact isFlatOver_of_isFlatOverOnChartDiagram_of_surjective B S hS f F
      { U := ⟨CostructuredArrow.mk a, haEtale⟩, V := ⟨CostructuredArrow.mk b, hbEtale⟩
        g := g, comm := hcomm }
      ((presheafSurjective_iff_isSurjective_yoneda B S hS Xs.1 Xs.2 U₀ a).mp haSurjective)
      (hflat _) xbar
  · intro h d u
    obtain ⟨xbar, q, hq, rfl⟩ := exists_geometricPoint_chartLift B S hS Xs.2 d.U u
    exact (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f F
      ⟨d.U, q, hq⟩ d.V d.g d.comm).2 (h xbar)

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModulePullbackPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChangeAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Morphisms.FaithfullyFlatLocalHom
public import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.Tags.StacksAttribute

/-!
# Relative flatness and flat pullback

Let $f \colon X \to Y$ and $g \colon Y \to Z$ be morphisms of algebraic spaces and let `G` be an
$\mathcal{O}_Y$-module.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtGeometricPoint_modulePullback_iff_of_isFlatAt`,
  `AlgebraicGeometry.Space.mem_flatLocus_modulePullback_iff_of_isFlatAt`: if `f` is flat at a point
  `x`, then $f^*G$ is flat over `Z` at `x` if and only if `G` is flat over `Z` at $f(x)$.
* `AlgebraicGeometry.Space.isFlatOver_modulePullback_iff_of_isSurjective_of_isFlat`: if `f` is flat
  and surjective, then $f^*G$ is flat over `Z` if and only if `G` is.

## References

* [Stacks Project, Tag 05VY](https://stacks.math.columbia.edu/tag/05VY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The homomorphism of étale local rings at a point where a morphism is flat is faithfully flat. -/
theorem faithfullyFlat_etaleLocalRingMap_of_isFlatAt
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (x : GeometricPoint B S hS F)
    (hf : IsFlatAt B S hS f x.image) :
    (etaleLocalRingMap hF f x).FaithfullyFlat := by
  have : IsLocalRing ↥(etaleLocalRing B S hS G (geometricPointMap f x)) :=
    isLocalRing_etaleLocalRing B S hS G hG (geometricPointMap f x)
  have : IsLocalRing ↥(etaleLocalRing B S hS F x) :=
    isLocalRing_etaleLocalRing B S hS F hF x
  have : IsLocalHom (etaleLocalRingMap hF f x) :=
    isLocalHom_etaleLocalRingMap B S hS hF hG f x
  exact ((isFlatAt_iff_etaleLocalRingMap_flat hF hG f x).mp hf).faithfullyFlat_of_isLocalHom

variable {X Y Z : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be flat at the image of a geometric point of `X`. An $\mathcal{O}_Y$-module `G`
is flat over `Z` at the image of the point in `Y` if and only if $f^*G$ is flat over `Z` at the
point. -/
theorem isFlatOverAtGeometricPoint_modulePullback_iff_of_isFlatAt (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (xbar : GeometricPoint B S hS X.1)
    (hf : IsFlatAt B S hS f.hom xbar.image) :
    IsFlatOverAtGeometricPoint B S hS g G (geometricPointMap f.hom xbar) ↔
      IsFlatOverAtGeometricPoint B S hS (f ≫ g) ((modulePullback B S hS f).obj G) xbar := by
  let ybar := geometricPointMap f.hom xbar
  let Rz := etaleLocalRing B S hS Z.1 (geometricPointMap g.hom ybar)
  let Ry := etaleLocalRing B S hS Y.1 ybar
  let Rx := etaleLocalRing B S hS X.1 xbar
  let M := geometricModuleStalk B S hS Y ybar G
  let : Algebra Ry Rx := (etaleLocalRingMap X.2 f.hom xbar).toAlgebra
  let : Algebra Rz Ry := (etaleLocalRingMap Y.2 g.hom ybar).toAlgebra
  let : Algebra Rz Rx := (etaleLocalRingMap X.2 (f ≫ g).hom xbar).toAlgebra
  let : IsScalarTower Rz Ry Rx :=
    IsScalarTower.of_algebraMap_eq' (etaleLocalRingMap_comp X.2 Y.2 f.hom g.hom xbar).symm
  let : Module Rz M := Module.compHom _ (etaleLocalRingMap Y.2 g.hom ybar)
  let : IsScalarTower Rz Ry M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.FaithfullyFlat Ry Rx :=
    faithfullyFlat_etaleLocalRingMap_of_isFlatAt B S hS X.2 Y.2 f.hom xbar hf
  refine Iff.trans ?_ (ModuleCat.flat_iff_of_iso (etaleLocalRingMap X.2 (f ≫ g).hom xbar)
    (geometricModuleStalkPullbackIso B S hS f xbar G)).symm
  refine Iff.trans ?_ (ModuleCat.flat_extendScalars_obj_iff (etaleLocalRingMap X.2 f.hom xbar)
    (etaleLocalRingMap X.2 (f ≫ g).hom xbar) M).symm
  exact Module.Flat.tensorProduct_iff_of_faithfullyFlat.symm

/-- Let `f : X ⟶ Y` be flat at a point `x`. A quasi-coherent $\mathcal{O}_Y$-module `G` is flat over
`Z` at the image of `x` if and only if $f^*G$ is flat over `Z` at `x`. -/
@[stacks 05VY "at a point"]
theorem mem_flatLocus_modulePullback_iff_of_isFlatAt (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : Modules.{u, u} B S hS Y.1 Y.2) [hG : G.IsQuasicoherentOnSite] (x : points B S hS X.1)
    (hf : IsFlatAt B S hS f.hom x) :
    pointsMap B S hS X.1 f.hom x ∈ flatLocus B S hS Y.2 g.hom G ↔
      x ∈ flatLocus B S hS X.2 (f ≫ g).hom ((modulePullback B S hS f).obj G) := by
  have : ((modulePullback B S hS f).obj G).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G hG
  obtain ⟨xbar, rfl⟩ := exists_geometricRepresentative B S hS X.1 x
  rw [← geometricPointMap_image f.hom xbar,
    mem_flatLocus_iff_isFlatOverAtGeometricPoint B S hS g G (geometricPointMap f.hom xbar),
    mem_flatLocus_iff_isFlatOverAtGeometricPoint B S hS (f ≫ g)
      ((modulePullback B S hS f).obj G) xbar]
  exact isFlatOverAtGeometricPoint_modulePullback_iff_of_isFlatAt B S hS f g G xbar hf

/-- Let `f : X ⟶ Y` be flat and surjective. A quasi-coherent $\mathcal{O}_Y$-module `G` is flat over
`Z` if and only if $f^*G$ is. -/
theorem isFlatOver_modulePullback_iff_of_isSurjective_of_isFlat (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : Modules.{u, u} B S hS Y.1 Y.2) [hG : G.IsQuasicoherentOnSite]
    (hsurj : IsSurjective B S hS f.hom) (hflat : IsFlat B S hS f.hom) :
    IsFlatOver B S hS Y.2 g.hom G ↔
      IsFlatOver B S hS X.2 (f ≫ g).hom ((modulePullback B S hS f).obj G) := by
  have : ((modulePullback B S hS f).obj G).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f G hG
  rw [isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS g G,
    isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS (f ≫ g)
      ((modulePullback B S hS f).obj G)]
  refine ⟨fun h xbar ↦ ?_, fun h ybar ↦ ?_⟩
  · exact (isFlatOverAtGeometricPoint_modulePullback_iff_of_isFlatAt B S hS f g G xbar
      (isFlatAt_of_isFlat B S hS f.hom hflat xbar.image)).mp (h _)
  · obtain ⟨x, hx⟩ := hsurj ybar.image
    obtain ⟨xbar, rfl⟩ := exists_geometricRepresentative B S hS X.1 x
    rw [← mem_flatLocus_iff_isFlatOverAtGeometricPoint B S hS g G ybar, ← hx]
    exact (mem_flatLocus_modulePullback_iff_of_isFlatAt B S hS f g G _
      (isFlatAt_of_isFlat B S hS f.hom hflat _)).mpr
      ((mem_flatLocus_iff_isFlatOverAtGeometricPoint B S hS (f ≫ g) _ xbar).mpr (h xbar))

end AlgebraicGeometry.Space

end

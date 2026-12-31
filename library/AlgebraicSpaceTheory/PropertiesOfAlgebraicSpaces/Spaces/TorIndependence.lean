/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/TorIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import Preliminaries.MoreOnAlgebra.Tor.Independence

/-!
# Tor-independent algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsEtaleLocalRingMap`: a homomorphism of étale local rings is that of a
  morphism if it is compatible with the germs for all diagrams of charts.
* `AlgebraicGeometry.Space.TorIndependent`: two algebraic spaces over `B` are Tor independent if the
  higher `Tor` of their étale local rings vanish at all geometric points.

## References

* [Stacks Project, Tag 08IP](https://stacks.math.columbia.edu/tag/08IP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A homomorphism of étale local rings is that of a morphism if it is compatible with the germs for
all diagrams of charts. -/
def IsEtaleLocalRingMap {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ H) (x : GeometricPoint B S hS F)
    (φ : etaleLocalRing B S hS H (geometricPointMap f x) →+*
      etaleLocalRing B S hS F x) : Prop :=
  ∀ (U : SmallEtaleNeighborhood x)
    (V : SmallEtaleNeighborhood (geometricPointMap f x))
    (g : U.chart.obj.left ⟶ V.chart.obj.left),
    U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom → U.point ≫ g = V.point →
    (etaleLocalRingGerm B S hS F x (Opposite.op U)).comp
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom) =
    φ.comp (etaleLocalRingGerm B S hS H (geometricPointMap f x) (Opposite.op V))

/-- Two algebraic spaces over `B` are Tor independent if the higher `Tor` of their étale local rings
vanish at all geometric points. -/
@[stacks 08IP]
def TorIndependent {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hF : IsAlgebraicSpace B S hS F) (_hG : IsAlgebraicSpace B S hS G)
    (_hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ H) (g : G ⟶ H) : Prop :=
  ∀ (x : GeometricPoint B S hS F)
    (y : GeometricPoint B S hS G)
    (h : geometricPointMap f x = geometricPointMap g y),
    let R := etaleLocalRing B S hS H (geometricPointMap f x)
    let A := etaleLocalRing B S hS F x
    let C := etaleLocalRing B S hS G y
    ∃ (φ : R →+* A) (ψ : etaleLocalRing B S hS H
      (geometricPointMap g y) →+* C),
      IsEtaleLocalRingMap f x φ ∧ IsEtaleLocalRingMap g y ψ ∧
        (letI : Algebra R A := φ.toAlgebra
         letI : Algebra R C := ((eqToHom (congrArg (etaleLocalRing B S hS H) h) ≫
           CommRingCat.ofHom ψ).hom).toAlgebra
         RingTheory.TorIndependence.TorIndependent R A C)

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleNeighborhoodBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The value of a germ at a geometric point of an algebraic space

Let $\bar x$ be a geometric point of an algebraic space with field $k$. A function on an étale
neighbourhood of $\bar x$ has a value in $k$. These values define a ring map $\mathcal O_{\bar x}
\to k$ from the étale local ring.

## Main definitions

* `AlgebraicGeometry.Space.geometricEvalApp`: the value of a function on an étale neighbourhood.
* `AlgebraicGeometry.Space.geometricEval`: the ring map $\mathcal O_{\bar x} \to k$.

## Main results

* `AlgebraicGeometry.Space.geometricEval_etaleLocalRingGerm`: the value of a germ.
* `AlgebraicGeometry.Space.geometricEval_isEtaleLocalRingMap_germ`: the compatibility with the maps
  of étale local rings.

## References

* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The value at a geometric point of a function on an étale neighbourhood. -/
@[sga "3 I 4.3.3.1" "special case"]
def geometricEvalApp {x : GeometricPoint B S hS F} (N : SmallEtaleNeighborhood x) :
    ((structurePresheaf B S hS F).obj (op N.chart)) →+* x.val.carrier :=
  (Scheme.ΓSpecIso (CommRingCat.of x.val.carrier)).hom.hom.comp
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map N.point).op).hom

/-- The pullback of global functions along a composite is the composite of the pullbacks. -/
private theorem Γ_map_toScheme_comp {X Y Z : BigFppfOver B S hS} (a : X ⟶ Y) (b : Y ⟶ Z)
    (c : X ⟶ Z) (h : a ≫ b = c) :
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map b).op) ≫
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map a).op) =
      Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map c).op := by
  rw [← Scheme.Γ.map_comp, ← op_comp, ← (BigFppfOver.toScheme B S hS).map_comp, h]

/-- The value at a geometric point does not change under restriction to a smaller neighbourhood. -/
theorem geometricEvalApp_comp {x : GeometricPoint B S hS F} {N M : SmallEtaleNeighborhood x}
    (k : M ⟶ N) :
    (geometricEvalApp B S hS F M).comp
        ((structurePresheaf B S hS F).map k.hom.op).hom =
      geometricEvalApp B S hS F N := by
  have hG := Γ_map_toScheme_comp B S hS _ _ _ k.point_comp
  ext a
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of x.val.carrier)).hom.hom
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hG) a)

/-- The values at a geometric point as a cocone on the functions on its étale neighbourhoods. -/
def geometricEvalCocone (x : GeometricPoint B S hS F) :
    Cocone (SmallEtaleNeighborhood.sections (x := x) (liftedStructurePresheaf B S hS F)) where
  pt := CommRingCat.of (ULift.{u + 1} x.val.carrier)
  ι :=
    { app := fun N ↦ CommRingCat.ofHom (geometricEvalApp B S hS F N.unop).ulift
      naturality := fun N M k ↦ by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun a ↦ ?_
        refine ULift.ext ?_
        exact DFunLike.congr_fun (geometricEvalApp_comp B S hS F k.unop) a.down }

/-- The ring map from the étale local ring of a geometric point to its field ([Stacks, Tag 04HX]).
-/
@[stacks 04HX "the geometric evaluation map, for an algebraic space"]
def geometricEval (x : GeometricPoint B S hS F) :
    ↥(etaleLocalRing B S hS F x) →+* x.val.carrier :=
  ULift.ringEquiv.toRingHom.comp
    (colimit.desc _ (geometricEvalCocone B S hS F x)).hom

/-- The value of the germ of a function at a geometric point is the value of the function. -/
theorem geometricEval_etaleLocalRingGerm (x : GeometricPoint B S hS F)
    (N : SmallEtaleNeighborhood x)
    (a : (structurePresheaf B S hS F).obj (op N.chart)) :
    geometricEval B S hS F x (etaleLocalRingGerm B S hS F x (op N) a) =
      geometricEvalApp B S hS F N a := by
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (colimit.ι_desc (geometricEvalCocone B S hS F x) (op N))) (ULift.up a)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  change ULift.ringEquiv ((colimit.desc _ (geometricEvalCocone B S hS F x)).hom
    ((colimit.ι (SmallEtaleNeighborhood.sections
      (liftedStructurePresheaf B S hS F)) (op N)).hom (ULift.up a))) = _
  exact congrArg ULift.ringEquiv h

/-- Let $f \colon F \to H$ be a morphism and $\bar x$ a geometric point of $F$. The value at $f(\bar
x)$ of a germ is the value at $\bar x$ of its image under the map of étale local rings. -/
theorem geometricEval_isEtaleLocalRingMap_germ {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ H) (x : GeometricPoint B S hS F)
    {φ : ↥(etaleLocalRing B S hS H (geometricPointMap f x)) →+* ↥(etaleLocalRing B S hS F x)}
    (hφ : IsEtaleLocalRingMap f x φ)
    (U : SmallEtaleNeighborhood x) (V : SmallEtaleNeighborhood (geometricPointMap f x))
    (g : U.chart.obj.left ⟶ V.chart.obj.left)
    (hover : U.chart.obj.hom ≫ f = yoneda.map g ≫ V.chart.obj.hom)
    (hpoint : U.point ≫ g = V.point)
    (a : (structurePresheaf B S hS H).obj (op V.chart)) :
    geometricEval B S hS F x
        (φ (etaleLocalRingGerm B S hS H (geometricPointMap f x) (op V) a)) =
      geometricEval B S hS H (geometricPointMap f x)
        (etaleLocalRingGerm B S hS H (geometricPointMap f x) (op V) a) := by
  have h : φ (etaleLocalRingGerm B S hS H (geometricPointMap f x) (op V) a) =
      etaleLocalRingGerm B S hS F x (op U)
        ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op).hom a) :=
    (DFunLike.congr_fun (hφ U V g hover hpoint) a).symm
  have hG := Γ_map_toScheme_comp B S hS _ _ _ hpoint
  rw [h, geometricEval_etaleLocalRingGerm]
  exact (geometricEval_etaleLocalRingGerm B S hS F x U _).trans
    (congrArg (Scheme.ΓSpecIso (CommRingCat.of x.val.carrier)).hom.hom
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hG) a))

end AlgebraicGeometry.Space

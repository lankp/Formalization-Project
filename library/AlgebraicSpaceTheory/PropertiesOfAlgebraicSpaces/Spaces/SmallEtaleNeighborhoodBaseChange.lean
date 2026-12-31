/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleNeighborhoodBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionChartLocalFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionEtaleLocalRing

/-!
# Base change of étale neighbourhoods

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeFiberInv`: the lift of a geometric point `x` of `X` to `X
  ×_Y V` given by a lift of `f(x)` to `V`.
* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.baseChange`: the base change along `f` of the
  étale neighbourhoods of `f(x)`.

## Main results

* `AlgebraicGeometry.Space.smallBaseChangeFiberMap_smallBaseChangeFiberInv`: the lift
  `smallBaseChangeFiberInv` lies over the given lift to `V`.
* `AlgebraicGeometry.Space.smallBaseChangeFiberInv_map`: the lifts `smallBaseChangeFiberInv` are
  compatible with morphisms of charts.
* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.exists_baseChange_factorization`: for a closed
  immersion, a morphism of base changes of étale neighbourhoods comes from one of étale
  neighbourhoods of `f(x)` after a refinement.

## References

* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The lift of a geometric point `x` of `X` to `X ×_Y V` given by a lift of `f(x)` to `V`. -/
noncomputable def smallBaseChangeFiberInv (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V) :
    GeometricFiber B S hS X.1 x ((smallBaseChange B S hS f hf).obj V) :=
  (Equiv.ofBijective _ (smallBaseChangeFiberMap_bijective B S hS f hf x V)).symm q

/-- The lift `smallBaseChangeFiberInv` lies over the given lift to `V`. -/
theorem smallBaseChangeFiberMap_smallBaseChangeFiberInv (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    (V : SmallEtale B S hS Y.1)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V) :
    (smallBaseChangeFiberMap B S hS f hf x).app V
        (smallBaseChangeFiberInv B S hS f hf x V q) = q :=
  (Equiv.ofBijective _ (smallBaseChangeFiberMap_bijective B S hS f hf x V)).apply_symm_apply q

/-- The map `smallBaseChangeFiberMap` is natural in the chart. -/
private theorem geometricFiber_map_smallBaseChangeFiberMap_app (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    {V W : SmallEtale B S hS Y.1} (k : V ⟶ W)
    (p : GeometricFiber B S hS X.1 x ((smallBaseChange B S hS f hf).obj V)) :
    (geometricFiber B S hS Y.1 (geometricPointMap f.hom x)).map k
        ((smallBaseChangeFiberMap B S hS f hf x).app V p) =
      (smallBaseChangeFiberMap B S hS f hf x).app W
        ((geometricFiber B S hS X.1 x).map ((smallBaseChange B S hS f hf).map k) p) :=
  (congrArg (fun φ ↦ φ p) ((smallBaseChangeFiberMap B S hS f hf x).naturality k)).symm

/-- The lifts `smallBaseChangeFiberInv` are compatible with morphisms of charts. -/
theorem smallBaseChangeFiberInv_map (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    {V W : SmallEtale B S hS Y.1} (k : V ⟶ W)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V) :
    (geometricFiber B S hS X.1 x).map ((smallBaseChange B S hS f hf).map k)
        (smallBaseChangeFiberInv B S hS f hf x V q) =
      smallBaseChangeFiberInv B S hS f hf x W
        ((geometricFiber B S hS Y.1 (geometricPointMap f.hom x)).map k q) := by
  refine (smallBaseChangeFiberMap_bijective B S hS f hf x W).1
    ((geometricFiber_map_smallBaseChangeFiberMap_app B S hS f hf x k _).symm.trans ?_)
  rw [smallBaseChangeFiberMap_smallBaseChangeFiberInv]
  exact (smallBaseChangeFiberMap_smallBaseChangeFiberInv B S hS f hf x W _).symm

/-- The base change along `f` of the étale neighbourhoods of `f(x)`. -/
noncomputable def SmallEtaleNeighborhood.baseChange (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1) :
    SmallEtaleNeighborhood (geometricPointMap f.hom x) ⥤ SmallEtaleNeighborhood x where
  obj V :=
    { chart := (smallBaseChange B S hS f hf).obj V.chart
      point := (smallBaseChangeFiberInv B S hS f hf x V.chart ⟨V.point, V.point_comp⟩).1
      point_comp :=
        (smallBaseChangeFiberInv B S hS f hf x V.chart ⟨V.point, V.point_comp⟩).2 }
  map {V W} k :=
    { hom := (smallBaseChange B S hS f hf).map k.hom
      point_comp := congrArg Subtype.val
        ((smallBaseChangeFiberInv_map B S hS f hf x k.hom ⟨V.point, V.point_comp⟩).trans
          (congrArg (smallBaseChangeFiberInv B S hS f hf x W.chart)
            (show (geometricFiber B S hS Y.1 (geometricPointMap f.hom x)).map k.hom
                ⟨V.point, V.point_comp⟩ = ⟨W.point, W.point_comp⟩ from
              Subtype.ext k.point_comp))) }
  map_id V := SmallEtaleNeighborhood.Hom.ext ((smallBaseChange B S hS f hf).map_id V.chart)
  map_comp k l := SmallEtaleNeighborhood.Hom.ext
    ((smallBaseChange B S hS f hf).map_comp k.hom l.hom)

/-- A morphism of charts of `Y` maps the lift to `W` below a lift `p` to `X ×_Y W` to `q` if its
base change maps `p` to the lift of `q`. -/
theorem geometricFiber_map_smallBaseChangeFiberMap (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    {W V : SmallEtale B S hS Y.1} (a : W ⟶ V)
    (pW : GeometricFiber B S hS X.1 x ((smallBaseChange B S hS f hf).obj W))
    (qV : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V)
    (h : (geometricFiber B S hS X.1 x).map ((smallBaseChange B S hS f hf).map a) pW =
      smallBaseChangeFiberInv B S hS f hf x V qV) :
    (geometricFiber B S hS Y.1 (geometricPointMap f.hom x)).map a
        ((smallBaseChangeFiberMap B S hS f hf x).app W pW) = qV := by
  refine (geometricFiber_map_smallBaseChangeFiberMap_app B S hS f hf x a pW).trans ?_
  rw [h, smallBaseChangeFiberMap_smallBaseChangeFiberInv]

/-- For a closed immersion, every étale neighbourhood of `x` is refined by the base change of one of
`f(x)`. -/
theorem SmallEtaleNeighborhood.exists_baseChange_hom (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (U : SmallEtaleNeighborhood x) :
    ∃ (V : SmallEtaleNeighborhood (geometricPointMap f.hom x)),
      Nonempty ((SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V ⟶ U) := by
  have hbc : (smallBaseChange B S hS f hf.rep).IsCoverDense
      (SmallEtale.topology B S hS X.1) :=
    smallBaseChange_isCoverDense_of_isClosedImmersion B S hS f hf
  obtain ⟨Vc, p, g, hg⟩ :=
    exists_hom_of_isCoverDense (smallBaseChange B S hS f hf.rep) X.2 x U
  refine ⟨⟨Vc, ((smallBaseChangeFiberMap B S hS f hf.rep x).app Vc p).1,
    ((smallBaseChangeFiberMap B S hS f hf.rep x).app Vc p).2⟩, ⟨⟨g, ?_⟩⟩⟩
  have hp : smallBaseChangeFiberInv B S hS f hf.rep x Vc
      ((smallBaseChangeFiberMap B S hS f hf.rep x).app Vc p) = p :=
    (smallBaseChangeFiberMap_bijective B S hS f hf.rep x Vc).1
      (smallBaseChangeFiberMap_smallBaseChangeFiberInv B S hS f hf.rep x Vc _)
  exact Eq.trans (congrArg (fun z : GeometricFiber B S hS X.1 x
    ((smallBaseChange B S hS f hf.rep).obj Vc) =>
      z.1 ≫ (SmallEtale.toOver B S hS X.1).map g) hp) hg

/-- For a closed immersion, a morphism of base changes of étale neighbourhoods comes from one of
étale neighbourhoods of `f(x)` after a refinement. -/
theorem SmallEtaleNeighborhood.exists_baseChange_factorization (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (V V' : SmallEtaleNeighborhood (geometricPointMap f.hom x))
    (φ : (SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V ⟶
      (SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).obj V') :
    ∃ (W : SmallEtaleNeighborhood (geometricPointMap f.hom x)) (a : W ⟶ V) (b : W ⟶ V'),
      (SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).map a ≫ φ =
        (SmallEtaleNeighborhood.baseChange B S hS f hf.rep x).map b := by
  obtain ⟨Wc, a, hiso, b, hab⟩ :=
    exists_isIso_smallBaseChange_map_of_isClosedImmersion B S hS f hf V.chart V'.chart φ.hom
  have := hiso
  have hbij : Function.Bijective ((geometricFiber B S hS X.1 x).map
      ((smallBaseChange B S hS f hf.rep).map a)) :=
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨pW, hA⟩ := hbij.2
    (smallBaseChangeFiberInv B S hS f hf.rep x V.chart ⟨V.point, V.point_comp⟩)
  have hB : (geometricFiber B S hS X.1 x).map ((smallBaseChange B S hS f hf.rep).map b) pW =
      smallBaseChangeFiberInv B S hS f hf.rep x V'.chart ⟨V'.point, V'.point_comp⟩ :=
    (congrArg (fun z : (smallBaseChange B S hS f hf.rep).obj Wc ⟶
          (smallBaseChange B S hS f hf.rep).obj V'.chart =>
        (geometricFiber B S hS X.1 x).map z pW) hab).trans
      ((ConcreteCategory.congr_hom ((geometricFiber B S hS X.1 x).map_comp
          ((smallBaseChange B S hS f hf.rep).map a) φ.hom) pW).trans
        ((congrArg (fun z ↦ (geometricFiber B S hS X.1 x).map φ.hom z) hA).trans
          (Subtype.ext φ.point_comp)))
  refine ⟨⟨Wc, ((smallBaseChangeFiberMap B S hS f hf.rep x).app Wc pW).1,
      ((smallBaseChangeFiberMap B S hS f hf.rep x).app Wc pW).2⟩,
    ⟨a, congrArg Subtype.val
      (geometricFiber_map_smallBaseChangeFiberMap B S hS f hf.rep x a pW _ hA)⟩,
    ⟨b, congrArg Subtype.val
      (geometricFiber_map_smallBaseChangeFiberMap B S hS f hf.rep x b pW _ hB)⟩, ?_⟩
  exact SmallEtaleNeighborhood.Hom.ext hab.symm

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkPullbackEtaleLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageFiberGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullbackRingMap
public import Preliminaries.ModulesOnSites.Sheaf.StalkPullbackGerm

/-!
# The homomorphism of stalks of a pullback of modules

Let $f : X → Y$ be a morphism of algebraic spaces over $S$, $x$ a geometric point of $X$ and $y$ its
image in $Y$. The stalk at $x$ of the pullback $f^*G$ of an $𝒪_Y$-module is $G_y ⊗ 𝒪_{X,x}$ for a
homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ of the stalks of the structure sheaves. This homomorphism is the
one of étale local rings induced by $f$.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleStructureSetFiberMap`: the map $𝒪_{Y,y} → 𝒪_{X,x}$ on sheaves
  of sets.
* `AlgebraicGeometry.Space.smallEtaleStalkPullbackRingMap`: the homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$
  along which scalars are extended.

## Main results

* `AlgebraicGeometry.Space.smallEtaleStalkPullbackRingMap_toPresheafFiber`: the homomorphism sends
  the germ of a function on a chart of $Y$ to the germ of its pullback to a chart of $X$.
* `AlgebraicGeometry.Space.smallEtaleStalkPullbackEtaleLocalRingMap_eq`: it is the homomorphism of
  étale local rings.

## References

* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology Opposite
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.StalkPullback DCAG.Sheaves.StalkTransport

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Let `a` be a map from $𝒪_X$ to a sheaf of sets $H$. On a commutative square of étale charts over
$f$, the composite of $f^♯$ and $f_*a$ is the pullback of functions followed by `a`. -/
theorem smallEtaleStructureSetHom_postcomp_chart
    (H : Sheaf (SpacesEtale.topology B S hS X) (Type u))
    (a : smallEtaleStructureSetSheaf B S hS X ⟶
      (smallEtaleComparisonRestriction B S hS X).obj H)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : (comparisonFunctor B S hS X).obj d.U ⟶ chartBaseChange B S hS f d.V)
    (hh : HEq (((SpacesEtale.toSpaces B S hS X).map h) ≫
        (spacesBaseChange B S hS f).projection.app
          ((comparisonFunctor B S hS Y).obj d.V)).hom
      (yoneda.map d.g))
    (s : (smallEtaleStructureSetSheaf B S hS Y).obj.obj (op d.V)) :
    H.obj.map h.op
        (((sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
            (smallEtaleRingedToposModulesHom B S hS f).fSharp ≫
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map a ≫
          (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app H).hom.app (op d.V) s) =
      a.hom.app (op d.U) (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  rw [setFSharp_eq_forgetRing_fSharp]
  exact structureSetHom_postcomp_chart B S hS f H a d h hh s

variable (x : GeometricPoint B S hS X.1)

/-- The map $𝒪_{Y,y} → (f^{-1}𝒪_Y)_x → 𝒪_{X,x}$ of fibres of sheaves of sets. -/
abbrev smallEtaleStructureSetFiberMap :
    ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber
        (A := Type u)).obj (smallEtaleStructureSetSheaf B S hS Y) ⟶
      smallEtaleStructureSetFiber B S hS x :=
  (smallEtaleInverseImageFiberIso B S hS f x).hom.app (smallEtaleStructureSetSheaf B S hS Y) ≫
    ((etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := Type u)).map
      ((sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})).map
        (smallEtaleRingedToposModulesHom B S hS f).fSharpInverseImage)

/-- The map from $𝒪_Y$ to the skyscraper sheaf at $y$ sends a function on a chart of $Y$ to the germ
of its pullback to a chart of $X$. -/
private theorem smallEtaleStructureSetSkyscraperHom_app_π
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (p : GeometricFiber B S hS X.1 x d.U)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V) (hpq : p.1 ≫ d.g = q.1)
    (s : (smallEtaleStructureSetSheaf B S hS Y).obj.obj (op d.V)) :
    Pi.π (fun _ : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V ↦
          smallEtaleStructureSetFiber B S hS x) q
        ((smallEtaleStructureSetSkyscraperHom B S hS f x).hom.app (op d.V) s) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber d.U p
        (smallEtaleStructureSetSheaf B S hS X).obj
        (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  have := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  refine Eq.trans (types_congr_hom (smallEtaleSkyscraperIso_hom_app_π B S hS f x
    (smallEtaleStructureSetFiber B S hS x) d.V q)
    (((smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.map
        (smallEtaleStructureSetUnit B S hS x)).hom.app (op d.V)
      (((sheafCompose (SmallEtale.topology B S hS Y.1) (forget RingCat.{u})).map
        (smallEtaleRingedToposModulesHom B S hS f).fSharp).hom.app (op d.V) s))) ?_
  rw [spacesBaseChangeFiberIso_inv_app B S hS f x d p q hpq]
  refine Eq.trans (types_congr_hom (Point.skyscraperPresheaf_map_π
    (spacesEtaleSitePoint x) (baseChangeArrowOfChartDiagram B S hS f d)
    (smallEtaleStructureSetFiber B S hS x) p) _).symm ?_
  refine Eq.trans (congrArg (Pi.π (fun _ : GeometricFiber B S hS X.1 x d.U ↦
      smallEtaleStructureSetFiber B S hS x) p)
    (smallEtaleStructureSetHom_postcomp_chart B S hS f
      ((spacesEtaleSitePoint x).skyscraperSheafFunctor.obj
        (smallEtaleStructureSetFiber B S hS x))
      (smallEtaleStructureSetUnit B S hS x) d (baseChangeArrowOfChartDiagram B S hS f d)
      (heq_of_eq (yoneda_map_baseChangeArrowOfChartDiagram B S hS f d)) s)) ?_
  exact types_congr_hom (Point.skyscraperSheafAdjunction_unit_π
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleStructureSetSheaf B S hS X) d.U p)
    (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s)

/-- The map $𝒪_{Y,y} → 𝒪_{X,x}$ sends the germ of a function on a chart of $Y$ to the germ of its
pullback to a chart of $X$. -/
theorem smallEtaleStructureSetFiberMap_toPresheafFiber
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (p : GeometricFiber B S hS X.1 x d.U)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V) (hpq : p.1 ≫ d.g = q.1)
    (s : (smallEtaleStructureSetSheaf B S hS Y).obj.obj (op d.V)) :
    smallEtaleStructureSetFiberMap B S hS f x
        ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber d.V q
          (smallEtaleStructureSetSheaf B S hS Y).obj s) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber d.U p
        (smallEtaleStructureSetSheaf B S hS X).obj
        (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  have hgerm : (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber
        d.V q (smallEtaleStructureSetSheaf B S hS Y).obj ≫
        smallEtaleStructureSetFiberMap B S hS f x =
      (smallEtaleStructureSetSkyscraperHom B S hS f x).hom.app (op d.V) ≫
        Pi.π (fun _ : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V ↦
          smallEtaleStructureSetFiber B S hS x) q := by
    rw [smallEtaleStructureSetFiberMap, fiberIso_comp_setFSharpInverseImage]
    exact Point.toPresheafFiber_comp_skyscraperSheafAdjunction_homEquiv_symm
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
      (smallEtaleStructureSetSheaf B S hS Y) (smallEtaleStructureSetFiber B S hS x)
      (smallEtaleStructureSetSkyscraperHom B S hS f x) d.V q
  exact (types_congr_hom hgerm s).trans
    (smallEtaleStructureSetSkyscraperHom_app_π B S hS f x d p q hpq s)

/-- The homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ along which scalars are extended in the stalk at $x$ of a
pullback of modules. -/
abbrev smallEtaleStalkPullbackRingMap :
    DCAG.ringFiber (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
        (smallEtaleRingedTopos B S hS Y).O.obj →+*
      DCAG.ringFiber (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O.obj :=
  stalkRingMap (smallEtaleRingedToposModulesHom B S hS f)
    (etaleSitePoint B S hS X.1 x X.2)
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
    (smallEtaleInverseImageFiberIso B S hS f x)

/-- The homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ sends the germ of a function on a chart of $Y$ to the germ
of its pullback to a chart of $X$. -/
theorem smallEtaleStalkPullbackRingMap_toPresheafFiber
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (p : GeometricFiber B S hS X.1 x d.U)
    (q : GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) d.V) (hpq : p.1 ≫ d.g = q.1)
    (s : (structurePresheaf B S hS Y.1).obj (op d.V)) :
    smallEtaleStalkPullbackRingMap B S hS f x
        ((etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber d.V q
          (smallEtaleRingedTopos B S hS Y).O.obj s) =
      (etaleSitePoint B S hS X.1 x X.2).toPresheafFiber d.U p
        (smallEtaleRingedTopos B S hS X).O.obj
        (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s) := by
  refine Eq.trans (stalkRingMap_toPresheafFiber (smallEtaleRingedToposModulesHom B S hS f)
    (etaleSitePoint B S hS X.1 x X.2)
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
    (smallEtaleInverseImageFiberIso B S hS f x) d.V q s) ?_
  refine Eq.trans (congrArg (fun z ↦ (DCAG.commRingPresheafFiberIso
      (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O.obj).hom.hom
    (ringStalkComparison (etaleSitePoint B S hS X.1 x X.2)
      (ringedToposStructureRingSheaf B S hS X) z))
    (smallEtaleStructureSetFiberMap_toPresheafFiber B S hS f x d p q hpq s)) ?_
  refine Eq.trans (congrArg (DCAG.commRingPresheafFiberIso
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O.obj).hom.hom
    (ringStalkComparison_ringGerm (etaleSitePoint B S hS X.1 x X.2)
      (ringedToposStructureRingSheaf B S hS X) d.U p
      (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s))) ?_
  exact DCAG.commRingPresheafFiberIso_hom_toPresheafFiber
    (etaleSitePoint B S hS X.1 x X.2) (smallEtaleRingedTopos B S hS X).O.obj d.U p
    (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map d.g)) s)

/-- Read on étale local rings, the homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ pulls back germs along every
commutative square of étale charts over $f$. -/
theorem isEtaleLocalRingMap_smallEtaleStalkPullbackRingMap :
    IsEtaleLocalRingMap f.hom x
      (((pointStalkRingEquiv B S hS X x).toRingHom.comp
          (smallEtaleStalkPullbackRingMap B S hS f x)).comp
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm.toRingHom) := by
  intro U V g hcomm hpoint
  refine RingHom.ext fun s ↦ ?_
  have hX := pointStalkRingEquiv_germ_neighborhood B S hS X x U
    (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map g)) s)
  have hY := pointStalkRingEquiv_germ_neighborhood B S hS Y (geometricPointMap f.hom x) V s
  have hg := smallEtaleStalkPullbackRingMap_toPresheafFiber B S hS f x
    ⟨U.chart, V.chart, g, hcomm⟩
    (⟨U.point, U.point_comp⟩ : GeometricFiber B S hS X.1 x U.chart)
    (⟨V.point, V.point_comp⟩ :
      GeometricFiber B S hS Y.1 (geometricPointMap f.hom x) V.chart) hpoint s
  have hY' : (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm
      (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op V) s) =
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).toPresheafFiber V.chart
        ⟨V.point, V.point_comp⟩ (smallEtaleRingedTopos B S hS Y).O.obj s := by
    rw [← hY]
    exact (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm_apply_apply _
  refine Eq.trans hX.symm (Eq.trans (congrArg (pointStalkRingEquiv B S hS X x) hg.symm) ?_)
  exact congrArg (fun z ↦ pointStalkRingEquiv B S hS X x
    (smallEtaleStalkPullbackRingMap B S hS f x z)) hY'.symm

/-- Read on étale local rings, the homomorphism $𝒪_{Y,y} → 𝒪_{X,x}$ is the one induced by $f$. -/
theorem smallEtaleStalkPullbackEtaleLocalRingMap_eq :
    (((pointStalkRingEquiv B S hS X x).toRingHom.comp
          (smallEtaleStalkPullbackRingMap B S hS f x)).comp
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm.toRingHom) =
      etaleLocalRingMap X.2 f.hom x :=
  (existsUnique_etaleLocalRingMap X.2 f.hom x).unique
    (isEtaleLocalRingMap_smallEtaleStalkPullbackRingMap B S hS f x)
    (etaleLocalRingMap_isEtaleLocalRingMap X.2 f.hom x)

end AlgebraicGeometry.Space

end

end

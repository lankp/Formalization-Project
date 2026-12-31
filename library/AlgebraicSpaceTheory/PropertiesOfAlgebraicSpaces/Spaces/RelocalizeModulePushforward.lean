/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeModulePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeDirectImage
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleRestrictionSquare

/-!
# Direct images of modules and change of the base scheme

Let $T \to S$ be a morphism of schemes and $f \colon X \to Y$ a morphism of algebraic spaces over
$T$, with $\Lambda f$ the same morphism over $S$. Under the equivalences of the modules on $X$ and
on $\Lambda X$, the direct images of modules along $f$ and $\Lambda f$ agree.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeModulePushforwardIso`: this isomorphism.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) {X Y : AlgebraicSpaces B T hT} (f : X ⟶ Y)

/-! ### Sections over étale charts -/

/-- An étale chart of $X$ over $X \times_Y V$ as an étale chart of $\Lambda X$ over $\Lambda X
\times_{\Lambda Y} V$. -/
abbrev relocalizeChartIndex (V : SmallEtale B T hT Y.1)
    (j : StructuredArrow (op (chartBaseChange B T hT f V)) (comparisonFunctor B T hT X).op) :
    StructuredArrow (op (chartBaseChange B S hS (relocalizeHom B hT hS g f)
        ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V)))
      (comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op :=
  (StructuredArrow.map ((NatIso.op (relocalizeChartBaseChangeIso B hT hS g f)).symm.hom.app
      (op V))).obj ((relocalizeRanIndex B hT hS g X (chartBaseChange B T hT f V)).obj j)

/-- The isomorphism of the direct images along $f$ and $\Lambda f$ commutes with the restrictions to
the étale charts over $X \times_Y V$. -/
theorem relocalizeDirectImageRanIso_hom_π
    (G : Sheaf (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1) (Type u))
    (V : SmallEtale B T hT Y.1)
    (j : StructuredArrow (op (chartBaseChange B T hT f V)) (comparisonFunctor B T hT X).op)
    (a : ((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G.obj).obj
      (op (chartBaseChange B S hS (relocalizeHom B hT hS g f)
        ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V)))) :
    (ranChartCone B T hT X ((SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙ G.obj)
        (chartBaseChange B T hT f V)).π.app j
        (((relocalizeDirectImageRanIso B hT hS g f).hom.app G).hom.app (op V) a) =
      (ranChartCone B S hS (relocalizeSpace B hT hS g X) G.obj
        (chartBaseChange B S hS (relocalizeHom B hT hS g f)
          ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V))).π.app
        (relocalizeChartIndex B hT hS g f V j) a := by
  have hfac := NatTrans.congr_app (relocalizeRanIso_hom_fac B hT hS g X G.obj) j.right
  have hnat := NatTrans.naturality (relocalizeRanIso B hT hS g X G.obj).hom j.hom
  have h₁ : ((relocalizeDirectImageRanIso B hT hS g f).hom.app G).hom.app (op V) a =
      (relocalizeRanIso B hT hS g X G.obj).hom.app (op (chartBaseChange B T hT f V))
        (((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ran.obj G.obj).map
          ((NatIso.op (relocalizeChartBaseChangeIso B hT hS g f)).symm.hom.app (op V)) a) := rfl
  rw [h₁, ranChartCone_π_apply]
  refine (congrArg (((comparisonFunctor B T hT X).op.ranCounit.app
    ((SmallEtale.relocalize B hT hS g X.1 X.2).functor.op ⋙ G.obj)).app j.right)
      (CategoryTheory.types_congr_hom hnat _).symm).trans ?_
  refine (CategoryTheory.types_congr_hom hfac _).trans ?_
  simp only [relocalizeRanCounit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    types_comp_apply, types_id_apply, Functor.comp_map]
  rw [ranChartCone_π_apply]
  refine congrArg (((comparisonFunctor B S hS (relocalizeSpace B hT hS g X)).op.ranCounit.app
    G.obj).app _) ?_
  have hm : (relocalizeChartIndex B hT hS g f V j).hom =
      (NatIso.op (relocalizeChartBaseChangeIso B hT hS g f)).symm.hom.app (op V) ≫
        (relocalizeSpacesEtale B hT hS g X).op.map j.hom ≫
          (relocalizeComparisonOpIso B hT hS g X).hom.app j.right := rfl
  refine Eq.trans ?_ (congrArg (fun k ↦ ((comparisonFunctor B S hS
    (relocalizeSpace B hT hS g X)).op.ran.obj G.obj).map k a) hm.symm)
  simp only [Functor.map_comp]
  exact (types_comp_apply _ _ _).symm

/-! ### Structure maps -/

/-- The isomorphism $\Lambda(X \times_Y W) \cong \Lambda X \times_{\Lambda Y} \Lambda W$ commutes
with the projections to $\Lambda W$. -/
theorem relocalizeSpacesEtaleBaseChangeIso_hom_projection (W : SpacesEtale B T hT Y) :
    (SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g X)).map
        ((relocalizeSpacesEtaleBaseChangeIso B hT hS g f).hom.app W) ≫
      (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).projection.app
        ((relocalizeSpacesEtale B hT hS g Y).obj W) =
      (relocalizeSpacesFunctor B hT hS g).map
        ((spacesBaseChange B T hT f).projection.app W) :=
  PreservesPullback.iso_hom_fst (relocalizeSpacesFunctor B hT hS g) W.1.hom f

/-- For an étale chart $V$ of $Y$, the isomorphism $\Lambda(X \times_Y V) \cong \Lambda X
\times_{\Lambda Y} V$ commutes with the projections to $V$. -/
theorem relocalizeChartBaseChangeIso_inv_projection (V : SmallEtale B T hT Y.1) :
    ((SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g X)).map
        ((relocalizeChartBaseChangeIso B hT hS g f).inv.app V)).hom ≫
      ((spacesBaseChange B S hS (relocalizeHom B hT hS g f)).projection.app
        ((comparisonFunctor B S hS (relocalizeSpace B hT hS g Y)).obj
          ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V))).hom =
      (OverShriek.relocalizePresheafFunctor g).map
          ((spacesBaseChange B T hT f).projection.app
            ((comparisonFunctor B T hT Y).obj V)).hom ≫
        ((SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g Y)).map
          ((relocalizeComparisonIso B hT hS g Y).inv.app V)).hom := by
  have hnat := (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).projection.naturality
    ((relocalizeComparisonIso B hT hS g Y).inv.app V)
  have hinv : (relocalizeChartBaseChangeIso B hT hS g f).inv.app V =
      (relocalizeSpacesEtaleBaseChangeIso B hT hS g f).hom.app
          ((comparisonFunctor B T hT Y).obj V) ≫
        (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).functor.map
          ((relocalizeComparisonIso B hT hS g Y).inv.app V) := by
    simp [relocalizeChartBaseChangeIso]
  have h₂ : ((spacesBaseChange B S hS (relocalizeHom B hT hS g f)).functor ⋙
        SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g X)).map
          ((relocalizeComparisonIso B hT hS g Y).inv.app V) ≫
        (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).projection.app
          ((comparisonFunctor B S hS (relocalizeSpace B hT hS g Y)).obj
            ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V)) =
      (spacesBaseChange B S hS (relocalizeHom B hT hS g f)).projection.app
          ((relocalizeSpacesEtale B hT hS g Y).obj ((comparisonFunctor B T hT Y).obj V)) ≫
        (SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g Y)).map
          ((relocalizeComparisonIso B hT hS g Y).inv.app V) := hnat
  rw [hinv, Functor.map_comp]
  change ((SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g X)).map _ ≫
    ((spacesBaseChange B S hS (relocalizeHom B hT hS g f)).functor ⋙
      SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g X)).map _ ≫ _).hom = _
  rw [h₂, ← Category.assoc, relocalizeSpacesEtaleBaseChangeIso_hom_projection]
  exact ObjectProperty.FullSubcategory.comp_hom (P := IsAlgebraicSpace B S hS) _ _

/-- The morphism to $V$ from an étale chart of $\Lambda X$ over $\Lambda X \times_{\Lambda Y} V$ is
that for $X \times_Y V$, over $S$. -/
theorem chartBaseChangeMap_relocalizeChartIndex (V : SmallEtale B T hT Y.1)
    (j : StructuredArrow (op (chartBaseChange B T hT f V)) (comparisonFunctor B T hT X).op) :
    chartBaseChangeMap B S hS (relocalizeHom B hT hS g f)
        ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V)
        (relocalizeChartIndex B hT hS g f V j) =
      (Over.map g).map (chartBaseChangeMap B T hT f V j) := by
  apply yoneda.map_injective
  have hY := (Iso.eq_inv_comp ((OverShriek.relocalizeYonedaIso g).app _)).2
    ((OverShriek.relocalizeYonedaIso g).hom.naturality (chartBaseChangeMap B T hT f V j)).symm
  rw [Functor.comp_map, Functor.comp_map, yoneda_map_chartBaseChangeMap] at hY
  refine (yoneda_map_chartBaseChangeMap _ _ _ _ _ _).trans (Eq.trans ?_ hY.symm)
  have h₁ := relocalizeChartBaseChangeIso_inv_projection B hT hS g f V
  change (OverShriek.relocalizeYonedaIso g).inv.app j.right.unop.obj.left ≫
      (OverShriek.relocalizePresheafFunctor g).map
        ((SpacesEtale.toSpaces B T hT X).map j.hom.unop).hom ≫
      ((SpacesEtale.toSpaces B S hS (relocalizeSpace B hT hS g X)).map
        ((relocalizeChartBaseChangeIso B hT hS g f).inv.app V)).hom ≫
      ((spacesBaseChange B S hS (relocalizeHom B hT hS g f)).projection.app
        ((comparisonFunctor B S hS (relocalizeSpace B hT hS g Y)).obj
          ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V))).hom = _
  refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h₁).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp
    (OverShriek.relocalizePresheafFunctor g) ((SpacesEtale.toSpaces B T hT X).map j.hom.unop).hom
    ((spacesBaseChange B T hT f).projection.app ((comparisonFunctor B T hT Y).obj V)).hom).symm)

/-- The pullbacks of functions from $V$ to an étale chart of $X$ over $X \times_Y V$ for $f$ and
$\Lambda f$ agree. -/
theorem chartPullback_relocalizeChartIndex (V : SmallEtale B T hT Y.1)
    (j : StructuredArrow (op (chartBaseChange B T hT f V)) (comparisonFunctor B T hT X).op)
    (x : ToType ((structureRingSheaf B T hT Y).obj.obj (op V))) :
    chartPullback B S hS (relocalizeHom B hT hS g f)
        ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.obj V)
        (relocalizeChartIndex B hT hS g f V j) x =
      chartPullback B T hT f V j x := by
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ (forget CommRingCat.{u}).map
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op))
    (chartBaseChangeMap_relocalizeChartIndex B hT hS g f V j)) x

/-- The structure maps of $f$ and $\Lambda f$ agree, on sheaves of sets. -/
theorem relocalizeDirectImageRanIso_structureSharpRan :
    (relocalizeSheafRestriction B hT hS g Y).map
        ((sheafCompose (SmallEtale.topology B S hS (relocalizeSpace B hT hS g Y).1)
          (forget RingCat.{u})).map (structureSharpRan B S hS (relocalizeHom B hT hS g f))) ≫
      (relocalizeDirectImageRanIso B hT hS g f).hom.app
        (structureSetSheaf B S hS (relocalizeSpace B hT hS g X)) =
    (sheafCompose (SmallEtale.topology B T hT Y.1) (forget RingCat.{u})).map
      (structureSharpRan B T hT f) := by
  apply Sheaf.hom_ext
  ext V x
  refine chartProjection_ext B T hT f V.unop (fun j ↦ ?_)
  refine Eq.trans ?_ (chartProjection_structureMapApp B T hT f V.unop j x).symm
  refine (chartProjection_app_apply B T hT f V.unop j _).trans ?_
  refine (relocalizeDirectImageRanIso_hom_π B hT hS g f
    (structureSetSheaf B S hS (relocalizeSpace B hT hS g X)) V.unop j _).trans ?_
  refine (chartProjection_app_apply B S hS (relocalizeHom B hT hS g f) _
    (relocalizeChartIndex B hT hS g f V.unop j) _).symm.trans ?_
  exact (chartProjection_structureMapApp B S hS (relocalizeHom B hT hS g f) _
    (relocalizeChartIndex B hT hS g f V.unop j) x).trans
    (chartPullback_relocalizeChartIndex B hT hS g f V.unop j x)

/-! ### The direct image of modules -/

/-- The direct image of sheaves of sets along $\Lambda f$ preserves finite products. -/
instance preservesFiniteProducts_smallEtaleDirectImage_relocalizeHom :
    PreservesFiniteProducts (smallEtaleDirectImage B S hS (relocalizeHom B hT hS g f)) :=
  smallEtaleDirectImage_preservesFiniteProducts B S hS _

/-- The direct image of sheaves of sets along $\Lambda f$, defined by right Kan extension, preserves
finite products. -/
instance preservesFiniteProducts_smallEtaleDirectImageRan_relocalizeHom :
    PreservesFiniteProducts (smallEtaleDirectImageRan B S hS (relocalizeHom B hT hS g f)) :=
  smallEtaleDirectImageRan_preservesFiniteProducts B S hS _

/-- The direct images of sheaves of sets along $f$ and $\Lambda f$ agree. -/
def relocalizeDirectImageIso :
    smallEtaleDirectImage B S hS (relocalizeHom B hT hS g f) ⋙
        relocalizeSheafRestriction B hT hS g Y ≅
      relocalizeSheafRestriction B hT hS g X ⋙ smallEtaleDirectImage B T hT f :=
  Functor.isoWhiskerRight (smallEtaleDirectImageRanIso B S hS (relocalizeHom B hT hS g f)) _ ≪≫
    relocalizeDirectImageRanIso B hT hS g f ≪≫
    Functor.isoWhiskerLeft _ (smallEtaleDirectImageRanIso B T hT f).symm

open DCAG.Sheaves.ToposPullback in
/-- The isomorphism of the direct images of the structure sheaf along $f$ and $\Lambda f$, as a
morphism of sheaves of rings. -/
abbrev relocalizeDirectImageRingMap :
    pullbackRingSheaf (SmallEtale.topology B T hT Y.1)
        (smallEtaleDirectImage B S hS (relocalizeHom B hT hS g f) ⋙
          relocalizeSheafRestriction B hT hS g Y)
        (structureRingSheaf B S hS (relocalizeSpace B hT hS g X)) ⟶
      pullbackRingSheaf (SmallEtale.topology B T hT Y.1)
        (relocalizeSheafRestriction B hT hS g X ⋙ smallEtaleDirectImage B T hT f)
        (structureRingSheaf B S hS (relocalizeSpace B hT hS g X)) :=
  pullbackRingSheafMapOfNatTrans (SmallEtale.topology B T hT Y.1)
    (structureRingSheaf B S hS (relocalizeSpace B hT hS g X))
    (relocalizeDirectImageIso B hT hS g f).hom

open DCAG.Sheaves.ToposPullback in
/-- The structure map of $f$ as a morphism of the restricted structure sheaves of $\Lambda Y$ and
$\Lambda X$. -/
abbrev relocalizeStructureSharp :
    ((SmallEtale.relocalize B hT hS g Y.1 Y.2).functor.sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B T hT Y.1)
        (SmallEtale.topology B S hS (relocalizeSpace B hT hS g Y).1)).obj
        (structureRingSheaf B S hS (relocalizeSpace B hT hS g Y)) ⟶
      pullbackRingSheaf (SmallEtale.topology B T hT Y.1) (smallEtaleDirectImage B T hT f)
        (((SmallEtale.relocalize B hT hS g X.1 X.2).functor.sheafPushforwardContinuous RingCat.{u}
          (SmallEtale.topology B T hT X.1)
          (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1)).obj
          (structureRingSheaf B S hS (relocalizeSpace B hT hS g X))) :=
  structureSharp B T hT f

open DCAG.Sheaves.ToposPullback in
/-- The structure maps of $f$ and $\Lambda f$ agree, as morphisms of sheaves of rings on $Y$. -/
theorem squareRingMapLeft_structureSharp :
    squareRingMapLeft (SmallEtale.topology B T hT Y.1)
        (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1)
        (SmallEtale.topology B S hS (relocalizeSpace B hT hS g Y).1)
        (SmallEtale.relocalize B hT hS g Y.1 Y.2).functor
        (smallEtaleDirectImage B S hS (relocalizeHom B hT hS g f))
        (structureRingSheaf B S hS (relocalizeSpace B hT hS g X))
        (structureSharp B S hS (relocalizeHom B hT hS g f)) ≫
      relocalizeDirectImageRingMap B hT hS g f =
    squareRingMapRight (SmallEtale.topology B T hT X.1) (SmallEtale.topology B T hT Y.1)
        (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1)
        (SmallEtale.topology B S hS (relocalizeSpace B hT hS g Y).1)
        (SmallEtale.relocalize B hT hS g X.1 X.2).functor
        (SmallEtale.relocalize B hT hS g Y.1 Y.2).functor
        (smallEtaleDirectImage B T hT f)
        (structureRingSheaf B S hS (relocalizeSpace B hT hS g X))
        (relocalizeStructureSharp B hT hS g f) := by
  let G := structureSetSheaf B S hS (relocalizeSpace B hT hS g X)
  let r := relocalizeSheafRestriction B hT hS g Y
  apply (sheafCompose (SmallEtale.topology B T hT Y.1) (forget RingCat.{u})).map_injective
  rw [Functor.map_comp, ringSheafMap_squareRingMapLeft, ringSheafMap_squareRingMapRight,
    ringSheafMap_pullbackRingSheafMapOfNatTrans]
  change r.map ((sheafCompose (SmallEtale.topology B S hS (relocalizeSpace B hT hS g Y).1)
        (forget RingCat.{u})).map (structureSharpRan B S hS (relocalizeHom B hT hS g f))) ≫
      r.map ((smallEtaleDirectImageRanIso B S hS (relocalizeHom B hT hS g f)).inv.app G) ≫
        r.map ((smallEtaleDirectImageRanIso B S hS (relocalizeHom B hT hS g f)).hom.app G) ≫
        (relocalizeDirectImageRanIso B hT hS g f).hom.app G ≫
          (smallEtaleDirectImageRanIso B T hT f).inv.app
            ((relocalizeSheafRestriction B hT hS g X).obj G) =
    (sheafCompose (SmallEtale.topology B T hT Y.1) (forget RingCat.{u})).map
        (structureSharpRan B T hT f) ≫
      (smallEtaleDirectImageRanIso B T hT f).inv.app
        ((relocalizeSheafRestriction B hT hS g X).obj G)
  have hcancel := Iso.inv_hom_id_map_assoc
    ((smallEtaleDirectImageRanIso B S hS (relocalizeHom B hT hS g f)).app G) r
    ((relocalizeDirectImageRanIso B hT hS g f).hom.app G ≫
      (smallEtaleDirectImageRanIso B T hT f).inv.app
        ((relocalizeSheafRestriction B hT hS g X).obj G))
  exact (congrArg (_ ≫ ·) hcancel).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (relocalizeDirectImageRanIso_structureSharpRan B hT hS g f)))

open DCAG.Sheaves.ToposPullback in
/-- The direct images of modules along $f$ and $\Lambda f$ agree. -/
def relocalizeModulePushforwardIso :
    modulePushforward B S hS (relocalizeHom B hT hS g f) ⋙
        (relocalizeModulesEquivalence B hT hS g Y.1 Y.2).inverse ≅
      (relocalizeModulesEquivalence B hT hS g X.1 X.2).inverse ⋙ modulePushforward B T hT f :=
  pullbackModuleRestrictionSquareIso (SmallEtale.topology B T hT X.1)
    (SmallEtale.topology B T hT Y.1)
    (SmallEtale.topology B S hS (relocalizeSpace B hT hS g X).1)
    (SmallEtale.topology B S hS (relocalizeSpace B hT hS g Y).1)
    (SmallEtale.relocalize B hT hS g X.1 X.2).functor
    (SmallEtale.relocalize B hT hS g Y.1 Y.2).functor
    (smallEtaleDirectImage B T hT f) (smallEtaleDirectImage B S hS (relocalizeHom B hT hS g f))
    (structureRingSheaf B S hS (relocalizeSpace B hT hS g X))
    (relocalizeDirectImageIso B hT hS g f) (relocalizeDirectImageRingMap B hT hS g f)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans _ _ _)
    (structureSharp B S hS (relocalizeHom B hT hS g f)) (relocalizeStructureSharp B hT hS g f)
    (squareRingMapLeft_structureSharp B hT hS g f)

end AlgebraicGeometry.Space

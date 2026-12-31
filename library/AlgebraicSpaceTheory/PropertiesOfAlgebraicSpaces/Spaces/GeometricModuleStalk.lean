/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSitePoint
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The stalk of a module at a geometric point

## Main definitions

* `DCAG.moduleStalkLarge`: the stalk of a sheaf of modules at a point of a site, with the universe
  of its elements raised.
* `AlgebraicGeometry.Space.pointStalkRingEquivData`: the isomorphism of the stalk of the structure
  sheaf at a geometric point with the étale local ring, with its values on germs.
* `AlgebraicGeometry.Space.pointStalkRingEquiv`: the stalk of the structure sheaf at a geometric
  point is the étale local ring.
* `AlgebraicGeometry.Space.geometricModuleStalk`: the stalk of an `𝒪_X`-module at a geometric point,
  as a module over the étale local ring.

## Main results

* `AlgebraicGeometry.Space.pointStalkRingEquiv_germ_neighborhood`: the isomorphism
  `pointStalkRingEquiv` is compatible with the germs of an étale neighbourhood.
* `AlgebraicGeometry.Space.pointStalkRingEquiv_germ`: the isomorphism `pointStalkRingEquiv` is
  compatible with the germs of a chart and a lift of the point.

## References

* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m v w t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The presheaf of abelian groups of `F`, in the universe of `moduleStalkLarge`. -/
noncomputable abbrev liftedSectionPresheaf (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{m} (commRingSheafToRingSheaf O)) : Cᵒᵖ ⥤ AddCommGrpCat.{max w m} :=
  F.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w}

/-- The sections of `liftedSectionPresheaf` over `U` are a module over the ring of `U`. -/
@[implicit_reducible]
noncomputable def liftedSectionModule (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{m} (commRingSheafToRingSheaf O)) (U : Cᵒᵖ) :
    Module ((commRingSheafToRingSheaf O).obj.obj U) ((liftedSectionPresheaf.{m} O F).obj U) :=
  letI : Module ((commRingSheafToRingSheaf O).obj.obj U) (F.val.obj U) := (F.val.obj U).isModule
  inferInstanceAs (Module _ (ULift (F.val.obj U)))

omit [LocallySmall.{w} C] in
/-- The restriction maps of `liftedSectionPresheaf` are semilinear. -/
theorem liftedSectionPresheaf_map_smul (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{m} (commRingSheafToRingSheaf O)) {U V : Cᵒᵖ} (f : U ⟶ V)
    (r : (commRingSheafToRingSheaf O).obj.obj U) (s : (liftedSectionPresheaf.{m} O F).obj U) :
    letI := liftedSectionModule O F U
    letI := liftedSectionModule O F V
    (liftedSectionPresheaf.{m} O F).map f (r • s) =
      (commRingSheafToRingSheaf O).obj.map f r • (liftedSectionPresheaf.{m} O F).map f s :=
  congrArg ULift.up (F.val.map_smul f r s.down)

/-- The functor from the small category that computes the stalks at `p` to the neighbourhoods of
`p`. -/
noncomputable abbrev stalkIndexFunctor (p : J.Point.{w}) :
    FinallySmall.FilteredFinalModel.{w} (p.fiber.Elementsᵒᵖ) ⥤ p.fiber.Elementsᵒᵖ :=
  FinallySmall.fromFilteredFinalModel _

/-- The stalk of the structure sheaf at `p` as a small filtered colimit of rings. -/
noncomputable def stalkRingColimitIso (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w}) :
    (colimit (stalkIndexFunctor p ⋙ (Functor.Elements.π p.fiber).op ⋙
      (commRingSheafToRingSheaf O).obj) : RingCat.{w}) ≅
      (forget₂ CommRingCat RingCat).obj ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  Functor.Final.colimitIso (stalkIndexFunctor p) _ ≪≫
    (preservesColimitIso (forget₂ CommRingCat RingCat)
      ((Functor.Elements.π p.fiber).op ⋙ O.obj)).symm

/-- The germs in the stalk of the structure sheaf are the maps to the colimit. -/
theorem stalkRingColimitIso_inv_toPresheafFiber (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
    (j : FinallySmall.FilteredFinalModel.{w} (p.fiber.Elementsᵒᵖ))
    (a : (commRingSheafToRingSheaf O).obj.obj (Opposite.op ((stalkIndexFunctor p).obj j).unop.1)) :
    (stalkRingColimitIso p O).inv (p.toPresheafFiber ((stalkIndexFunctor p).obj j).unop.1
        ((stalkIndexFunctor p).obj j).unop.2 O.obj a) =
      colimit.ι (stalkIndexFunctor p ⋙ (Functor.Elements.π p.fiber).op ⋙
        (commRingSheafToRingSheaf O).obj) j a := by
  apply (ConcreteCategory.bijective_of_isIso (stalkRingColimitIso p O).hom).1
  simp only [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  symm
  change _ = ((forget₂ CommRingCat RingCat).map
    (colimit.ι ((Functor.Elements.π p.fiber).op ⋙ O.obj) ((stalkIndexFunctor p).obj j))) a
  exact ConcreteCategory.congr_hom
    ((Functor.Final.ι_colimitIso_hom_assoc (stalkIndexFunctor p) _ j _).trans
      (ι_preservesColimitIso_inv (forget₂ CommRingCat RingCat)
        ((Functor.Elements.π p.fiber).op ⋙ O.obj) ((stalkIndexFunctor p).obj j))) a

/-- The stalk of a sheaf of modules at a point of a site, with the universe of its elements raised.
-/
noncomputable def moduleStalkLarge (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{m} (commRingSheafToRingSheaf O)) :
    ModuleCat.{max w m} ((p.presheafFiber (A := CommRingCat.{w})).obj O.obj) :=
  let R := stalkIndexFunctor p ⋙ (Functor.Elements.π p.fiber).op ⋙ (commRingSheafToRingSheaf O).obj
  let M := stalkIndexFunctor p ⋙ (Functor.Elements.π p.fiber).op ⋙ liftedSectionPresheaf.{m} O F
  letI (i : _) : Module (R.obj i) (M.obj i) := liftedSectionModule O F _
  letI : Module (colimit.cocone R).pt (colimit.cocone M).pt :=
    IsColimit.module R M (fun _ r x ↦ liftedSectionPresheaf_map_smul O F _ r x)
      (colimit.isColimit R) (colimit.isColimit M)
  (ModuleCat.restrictScalars (stalkRingColimitIso p O).inv.hom).obj
    (ModuleCat.of (colimit.cocone R).pt (colimit.cocone M).pt)

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The germs at a geometric point, as a cocone on the regular functions on its étale
neighbourhoods. -/
noncomputable def pointStalkCocone (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1) :
    Cocone (SmallEtaleNeighborhood.sections (x := x) (liftedStructurePresheaf B S hS X.1)) :=
  let p := etaleSitePoint B S hS X.1 x X.2
  let O := (smallEtaleRingedTopos B S hS X).O.obj
  { pt := CommRingCat.of (ULift.{u + 1} ((p.presheafFiber (A := CommRingCat.{u})).obj O))
    ι :=
      { app := fun U ↦ CommRingCat.ofHom
          (p.toPresheafFiber U.unop.chart ⟨U.unop.point, U.unop.point_comp⟩ O).hom.ulift
        naturality := by
          intro U V f
          ext a
          have hp : p.fiber.map f.unop.hom ⟨V.unop.point, V.unop.point_comp⟩ =
              ⟨U.unop.point, U.unop.point_comp⟩ := Subtype.ext f.unop.point_comp
          refine congrArg ULift.up ?_
          have h := p.toPresheafFiber_w_apply f.unop.hom ⟨V.unop.point, V.unop.point_comp⟩ O a.down
          rw [hp] at h
          exact h } }

/-- The map from the étale local ring to the stalk carries a germ to the germ. -/
theorem desc_pointStalkCocone_ι (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (U : (SmallEtaleNeighborhood x)ᵒᵖ)
    (a : (SmallEtaleNeighborhood.sections (x := x) (liftedStructurePresheaf B S hS X.1)).obj U) :
    (colimit.desc _ (pointStalkCocone B S hS X x)).hom
        (colimit.ι (SmallEtaleNeighborhood.sections (x := x)
          (liftedStructurePresheaf B S hS X.1)) U a) =
      ULift.up ((etaleSitePoint B S hS X.1 x X.2).toPresheafFiber U.unop.chart
        ⟨U.unop.point, U.unop.point_comp⟩ (smallEtaleRingedTopos B S hS X).O.obj a.down) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (pointStalkCocone B S hS X x) U) a

/-- The map from the étale local ring to the stalk of the structure sheaf is bijective. -/
theorem bijective_desc_pointStalkCocone (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) :
    Function.Bijective (colimit.desc _ (pointStalkCocone B S hS X x)).hom := by
  let p := etaleSitePoint B S hS X.1 x X.2
  let D := SmallEtaleNeighborhood.sections (x := x) (liftedStructurePresheaf B S hS X.1)
  have : IsCofiltered (SmallEtaleNeighborhood x) :=
    isCofiltered_smallEtaleNeighborhood B S hS X.1 X.2 x
  have : PreservesColimitsOfShape (SmallEtaleNeighborhood x)ᵒᵖ (forget CommRingCat.{u + 1}) :=
    preservesColimitsOfShape_of_equiv
      (AsSmall.equiv.{u, u + 1, u + 1} (C := (SmallEtaleNeighborhood x)ᵒᵖ)).symm _
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨U, a, b, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (isColimitOfPreserves (forget CommRingCat.{u + 1}) (colimit.isColimit D)) a b
    have hab' := congrArg ULift.down (((desc_pointStalkCocone_ι B S hS X x U a).symm.trans
      hab).trans (desc_pointStalkCocone_ι B S hS X x U b))
    obtain ⟨V, f, v, hv, hab''⟩ := (p.toPresheafFiber_eq_iff' U.unop.chart
      ⟨U.unop.point, U.unop.point_comp⟩ a.down b.down).mp hab'
    let g : (⟨V, v.1, v.2⟩ : SmallEtaleNeighborhood x) ⟶ U.unop := ⟨f, congrArg Subtype.val hv⟩
    exact (ConcreteCategory.congr_hom (colimit.w D g.op) a).symm.trans
      ((congrArg (colimit.ι D _)
        (show D.map g.op a = D.map g.op b from congrArg ULift.up hab'')).trans
        (ConcreteCategory.congr_hom (colimit.w D g.op) b))
  · obtain ⟨U, v, s, hs⟩ := p.toPresheafFiber_jointly_surjective a.down
    exact ⟨colimit.ι D (Opposite.op ⟨U, v.1, v.2⟩) (ULift.up s),
      (desc_pointStalkCocone_ι B S hS X x _ _).trans (congrArg ULift.up hs)⟩

/-- The isomorphism of the stalk of the structure sheaf at a geometric point with the étale local
ring, with its values on germs. -/
noncomputable def pointStalkRingEquivData (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) :
    { e : ((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
        (smallEtaleRingedTopos B S hS X).O.obj ≃+* etaleLocalRing B S hS X.1 x //
      ∀ (U : SmallEtaleNeighborhood x)
        (a : (structurePresheaf B S hS X.1).obj (Opposite.op U.chart)),
        e ((etaleSitePoint B S hS X.1 x X.2).toPresheafFiber U.chart ⟨U.point, U.point_comp⟩
            (smallEtaleRingedTopos B S hS X).O.obj a) =
          etaleLocalRingGerm B S hS X.1 x (Opposite.op U) a } := by
  let e := RingEquiv.ofBijective (colimit.desc _ (pointStalkCocone B S hS X x)).hom
    (bijective_desc_pointStalkCocone B S hS X x)
  refine ⟨ULift.ringEquiv.symm.trans e.symm, fun U a ↦ e.injective ?_⟩
  exact (e.apply_symm_apply _).trans
    (desc_pointStalkCocone_ι B S hS X x (Opposite.op U) (ULift.up a)).symm

/-- The stalk of the structure sheaf at a geometric point is the étale local ring. -/
noncomputable def pointStalkRingEquiv (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) :
    ((etaleSitePoint B S hS X.1 x X.2).presheafFiber (A := CommRingCat.{u})).obj
      (smallEtaleRingedTopos B S hS X).O.obj ≃+* etaleLocalRing B S hS X.1 x :=
  (pointStalkRingEquivData B S hS X x).1

/-- The isomorphism `pointStalkRingEquiv` is compatible with the germs of an étale neighbourhood. -/
theorem pointStalkRingEquiv_germ_neighborhood (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) (U : SmallEtaleNeighborhood x)
    (a : (structurePresheaf B S hS X.1).obj (Opposite.op U.chart)) :
    pointStalkRingEquiv B S hS X x
        ((etaleSitePoint B S hS X.1 x X.2).toPresheafFiber U.chart ⟨U.point, U.point_comp⟩
          (smallEtaleRingedTopos B S hS X).O.obj a) =
      etaleLocalRingGerm B S hS X.1 x (Opposite.op U) a :=
  (pointStalkRingEquivData B S hS X x).2 U a

/-- The isomorphism `pointStalkRingEquiv` is compatible with the germs of a chart and a lift of the
point. -/
theorem pointStalkRingEquiv_germ (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) (U : SmallEtale B S hS X.1)
    (p : GeometricFiber B S hS X.1 x U)
    (a : (structurePresheaf B S hS X.1).obj (Opposite.op U)) :
    pointStalkRingEquiv B S hS X x
        ((etaleSitePoint B S hS X.1 x X.2).toPresheafFiber U p
          (structurePresheaf B S hS X.1) a) =
      etaleLocalRingGerm B S hS X.1 x (Opposite.op ⟨U, p.1, p.2⟩) a :=
  pointStalkRingEquiv_germ_neighborhood B S hS X x ⟨U, p.1, p.2⟩ a

/-- The stalk of an `𝒪_X`-module at a geometric point, as a module over the étale local ring. -/
@[stacks 05VQ "the module stalk at a geometric point"]
noncomputable def geometricModuleStalk (X : AlgebraicSpaces B S hS)
    (x : GeometricPoint B S hS X.1) (F : Modules.{u, m} B S hS X.1 X.2) :
    ModuleCat (etaleLocalRing B S hS X.1 x) :=
  (ModuleCat.extendScalars (pointStalkRingEquiv B S hS X x).toRingHom).obj
    (DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F)

end AlgebraicGeometry.Space

end

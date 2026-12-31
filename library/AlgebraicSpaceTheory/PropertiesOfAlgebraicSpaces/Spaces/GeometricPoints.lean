/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalks at a geometric point of an algebraic space

A small étale neighbourhood of a geometric point `x` of a presheaf `F` is an étale chart of `F` with
a lift of `x`.  The stalk at `x` of a presheaf on the small étale site is the colimit of its
sections over these neighbourhoods.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtaleNeighborhood`: the category of small étale neighbourhoods of
  `x`.
* `AlgebraicGeometry.Space.stalk`, `AlgebraicGeometry.Space.stalkFunctor`: the stalk of a presheaf
  with values in a category with the necessary colimits.
* `AlgebraicGeometry.Space.stalkSet`, `AlgebraicGeometry.Space.stalkSetFunctor`: the stalk of a
  presheaf of sets in any universe.
* `AlgebraicGeometry.Space.geometricFiber`: the functor of lifts of `x` to étale charts.
* `AlgebraicGeometry.Space.neighborhoodFiberElementsEquiv`: the small étale neighbourhoods are the
  elements of `geometricFiber`.
* `AlgebraicGeometry.Space.etaleLocalRing`: the étale local ring at `x`, the stalk of the structure
  sheaf.
* `AlgebraicGeometry.Space.geometricPointMap`: the image of a geometric point under a morphism.

## Implementation notes

The category of small étale neighbourhoods has its objects in `Type (u + 1)`.  Hence the étale local
ring is a colimit in `CommRingCat.{u + 1}`.

## References

* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

/-! ### Small étale neighbourhoods -/

section Stalks

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A small étale neighbourhood of a geometric point `x` of `F` is an étale chart of `F` with a lift
of `x`. See also [SGA, 4 VIII 3.9], [SGA, 4½ Arcata 2.3.1]. -/
structure SmallEtaleNeighborhood (x : GeometricPoint B S hS F) where
  /-- The étale chart. -/
  chart : SmallEtale B S hS F
  /-- The lift of the geometric point to the chart. -/
  point : x.val.siteObject ⟶ chart.obj.left
  /-- The lift maps to the geometric point. -/
  point_comp : chart.obj.hom.app (Opposite.op x.val.siteObject) point = x.val.value

namespace SmallEtaleNeighborhood

variable {x : GeometricPoint B S hS F}

/-- A morphism of small étale neighbourhoods is a morphism of charts which respects the lifts. -/
@[ext]
structure Hom (U V : SmallEtaleNeighborhood x) where
  /-- The morphism of étale charts. -/
  hom : U.chart ⟶ V.chart
  /-- The morphism respects the lifts of the geometric point. -/
  point_comp : U.point ≫ (SmallEtale.toOver B S hS F).map hom = V.point

/-- The small étale neighbourhoods of a geometric point form a category. -/
instance : Category (SmallEtaleNeighborhood x) where
  Hom := Hom
  id U := { hom := 𝟙 U.chart, point_comp := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      point_comp := by
        rw [Functor.map_comp, ← Category.assoc, f.point_comp, g.point_comp] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- The morphism of charts of the identity is the identity. -/
@[simp]
theorem id_hom (U : SmallEtaleNeighborhood x) : Hom.hom (𝟙 U) = 𝟙 U.chart := rfl

/-- The morphism of charts of a composite is the composite. -/
@[simp]
theorem comp_hom {U V W : SmallEtaleNeighborhood x} (f : U ⟶ V) (g : V ⟶ W) :
    Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

/-- The sections of a presheaf on the small étale site over the small étale neighbourhoods of a
geometric point. -/
@[implicit_reducible]
def sections {C : Type w} [Category.{v} C] (P : (SmallEtale B S hS F)ᵒᵖ ⥤ C) :
    (SmallEtaleNeighborhood x)ᵒᵖ ⥤ C where
  obj U := P.obj (Opposite.op U.unop.chart)
  map f := P.map f.unop.hom.op
  map_id U := by simp
  map_comp f g := by simp

end SmallEtaleNeighborhood

/-- The field-valued point of the chart of a small étale neighbourhood which its lift defines. -/
def chartFieldValuedPoint {x : GeometricPoint B S hS F}
    (V : SmallEtaleNeighborhood x) :
    FieldValuedPoint B S hS (yoneda.obj V.chart.obj.left) where
  carrier := x.val.carrier
  contained := x.val.contained
  toBase := x.val.toBase
  value := V.point

/-- The point of the chart of a small étale neighbourhood lies over the image of the geometric
point. -/
theorem chartFieldValuedPoint_pointsMap {x : GeometricPoint B S hS F}
    (V : SmallEtaleNeighborhood x) :
    pointsMap B S hS (yoneda.obj V.chart.obj.left) V.chart.obj.hom
        ((chartFieldValuedPoint V).class B S hS (yoneda.obj V.chart.obj.left)) = x.image := by
  have h : FieldValuedPoint.map B S hS (yoneda.obj V.chart.obj.left) V.chart.obj.hom
      (chartFieldValuedPoint V) = x.val :=
    congrArg (fun v : F.obj (Opposite.op x.val.siteObject) ↦
      ({ carrier := x.val.carrier, field := x.val.field,
         contained := x.val.contained, toBase := x.val.toBase,
         value := v } : FieldValuedPoint B S hS F)) V.point_comp
  rw [pointsMap_class, h]

/-! ### Stalks at a geometric point -/

/-- The stalk at a geometric point of a presheaf on the small étale site: the colimit of its
sections over the small étale neighbourhoods. -/
@[stacks 04JY "category-valued stalk"]
noncomputable abbrev stalk {C : Type w} [Category.{v} C] (x : GeometricPoint B S hS F)
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ C)
    [HasColimit (SmallEtaleNeighborhood.sections (x := x) P)] : C :=
  colimit (SmallEtaleNeighborhood.sections (x := x) P)

/-- The stalk at a geometric point as a functor of the presheaf. -/
@[implicit_reducible, stacks 04JY "stalk functor"]
noncomputable def stalkFunctor (C : Type w) [Category.{v} C] (x : GeometricPoint B S hS F)
    [HasColimitsOfShape (SmallEtaleNeighborhood x)ᵒᵖ C] :
    ((SmallEtale B S hS F)ᵒᵖ ⥤ C) ⥤ C :=
  ((Functor.whiskeringLeft (SmallEtaleNeighborhood x)ᵒᵖ (SmallEtale B S hS F)ᵒᵖ C).obj
      { obj := fun U ↦ Opposite.op U.unop.chart
        map := fun f ↦ f.unop.hom.op
        map_id := by simp
        map_comp := by simp }) ⋙ colim

/-- The stalk functor sends a presheaf to its stalk. -/
@[simp]
theorem stalkFunctor_obj (C : Type w) [Category.{v} C] (x : GeometricPoint B S hS F)
    [HasColimitsOfShape (SmallEtaleNeighborhood x)ᵒᵖ C] (P : (SmallEtale B S hS F)ᵒᵖ ⥤ C) :
    (stalkFunctor C x).obj P = stalk x P := rfl

/-- A morphism of presheaves acts on germs by its action on sections. -/
@[simp]
theorem stalkFunctor_ι_map (C : Type w) [Category.{v} C] (x : GeometricPoint B S hS F)
    [HasColimitsOfShape (SmallEtaleNeighborhood x)ᵒᵖ C]
    {P Q : (SmallEtale B S hS F)ᵒᵖ ⥤ C} (α : P ⟶ Q)
    (U : (SmallEtaleNeighborhood x)ᵒᵖ) :
    colimit.ι (SmallEtaleNeighborhood.sections (x := x) P) U ≫ (stalkFunctor C x).map α =
      α.app (Opposite.op U.unop.chart) ≫
        colimit.ι (SmallEtaleNeighborhood.sections (x := x) Q) U := by
  simp [stalkFunctor, SmallEtaleNeighborhood.sections, Functor.comp]

/-- The stalk at a geometric point of a presheaf of sets in any universe, as a quotient of the pairs
of a neighbourhood and a section. -/
@[stacks 04JY "set-valued stalk"]
abbrev stalkSet (x : GeometricPoint B S hS F) (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w) :
    Type _ :=
  (SmallEtaleNeighborhood.sections (x := x) P).ColimitType

/-- The map on the stalks of presheaves of sets given by a morphism of presheaves. -/
def stalkSetMap (x : GeometricPoint B S hS F)
    {P Q : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w} (α : P ⟶ Q) :
    stalkSet x P → stalkSet x Q :=
  Quot.map
    (fun p ↦ ⟨p.1, α.app (Opposite.op p.1.unop.chart) p.2⟩)
    (by
      rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
      refine ⟨f, ?_⟩
      dsimp [SmallEtaleNeighborhood.sections] at h ⊢
      rw [h]
      simpa only [types_comp_apply] using
        congrArg (fun g ↦ g a) (α.naturality f.unop.hom.op))

/-- The map `stalkSetMap` sends the germ of a section to the germ of its image. -/
@[simp]
theorem stalkSetMap_ι (x : GeometricPoint B S hS F)
    {P Q : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w} (α : P ⟶ Q)
    (U : (SmallEtaleNeighborhood x)ᵒᵖ) (a : P.obj (Opposite.op U.unop.chart)) :
    stalkSetMap x α ((SmallEtaleNeighborhood.sections (x := x) P).ιColimitType U a) =
      (SmallEtaleNeighborhood.sections (x := x) Q).ιColimitType U
        (α.app (Opposite.op U.unop.chart) a) := rfl

/-- The stalk of a presheaf of sets as a functor of the presheaf. -/
@[implicit_reducible, stacks 04JY "set-valued stalk functor"]
def stalkSetFunctor (x : GeometricPoint B S hS F) :
    ((SmallEtale B S hS F)ᵒᵖ ⥤ Type w) ⥤ Type (max (u + 1) w) where
  obj P := stalkSet x P
  map α := TypeCat.ofHom (stalkSetMap x α)
  map_id P := by
    ext z
    induction z using Quot.inductionOn with
    | _ p => rfl
  map_comp α β := by
    ext z
    induction z using Quot.inductionOn with
    | _ p => rfl

/-- The functor `stalkSetFunctor` sends a presheaf to its stalk. -/
@[simp]
theorem stalkSetFunctor_obj (x : GeometricPoint B S hS F)
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w) :
    (stalkSetFunctor x).obj P = stalkSet x P := rfl

/-- The functor `stalkSetFunctor` acts on morphisms by `stalkSetMap`. -/
@[simp]
theorem stalkSetFunctor_map_apply (x : GeometricPoint B S hS F)
    {P Q : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w} (α : P ⟶ Q) (z : stalkSet x P) :
    (stalkSetFunctor x).map α z = stalkSetMap x α z := rfl

end Stalks

/-! ### Lifts of a geometric point -/

section GeometricFiber

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The set of lifts of a geometric point to an étale chart of `F`. -/
abbrev GeometricFiber (x : GeometricPoint B S hS F) (U : SmallEtale B S hS F) : Type _ :=
  {p : x.val.siteObject ⟶ U.obj.left //
    U.obj.hom.app (Opposite.op x.val.siteObject) p = x.val.value}

/-- The functor of lifts of a geometric point to the étale charts of `F`. -/
noncomputable def geometricFiber (x : GeometricPoint B S hS F) :
    SmallEtale B S hS F ⥤ Type u where
  obj U := GeometricFiber.{u} B S hS F x U
  map {U V} f := TypeCat.ofHom (fun p ↦
    ⟨p.1 ≫ (SmallEtale.toOver B S hS F).map f,
      (congrArg (fun α ↦ α.app (Opposite.op x.val.siteObject) p.1)
        (CostructuredArrow.w f.1)).trans p.2⟩)
  map_id U := by
    ext p
    simp
  map_comp f g := by
    ext p
    simp

/-- The functor from the small étale neighbourhoods of a geometric point to the elements of
`geometricFiber`. -/
noncomputable def neighborhoodToFiberElements (x : GeometricPoint B S hS F) :
    SmallEtaleNeighborhood x ⥤ (geometricFiber B S hS F x).Elements where
  obj U := (geometricFiber B S hS F x).elementsMk U.chart ⟨U.point, U.point_comp⟩
  map {U V} f := Functor.Elements.homMk f.hom (Subtype.ext f.point_comp)
  map_id U := by
    apply Functor.Elements.hom_ext
    rfl
  map_comp f g := by
    apply Functor.Elements.hom_ext
    rfl

/-- The functor from the elements of `geometricFiber` to the small étale neighbourhoods. -/
noncomputable def fiberElementsToNeighborhood (x : GeometricPoint B S hS F) :
    (geometricFiber B S hS F x).Elements ⥤ SmallEtaleNeighborhood x where
  obj U := ⟨U.obj, U.val.1, U.val.2⟩
  map {U V} f := ⟨f.hom, congrArg Subtype.val f.map_val⟩
  map_id U := by
    apply SmallEtaleNeighborhood.Hom.ext
    rfl
  map_comp f g := by
    apply SmallEtaleNeighborhood.Hom.ext
    rfl

/-- The category of small étale neighbourhoods of a geometric point is equivalent to the category of
elements of `geometricFiber`. -/
noncomputable def neighborhoodFiberElementsEquiv (x : GeometricPoint B S hS F) :
    SmallEtaleNeighborhood x ≌ (geometricFiber B S hS F x).Elements where
  functor := neighborhoodToFiberElements B S hS F x
  inverse := fiberElementsToNeighborhood B S hS F x
  unitIso := NatIso.ofComponents (fun U ↦ Iso.refl U) (by
    intro U V f
    apply SmallEtaleNeighborhood.Hom.ext
    rfl)
  counitIso := NatIso.ofComponents (fun U ↦ Iso.refl U) (by
    intro U V f
    apply Functor.Elements.hom_ext
    rfl)
  functor_unitIso_comp := by
    intro U
    apply Functor.Elements.hom_ext
    rfl

end GeometricFiber

/-! ### Étale local rings -/

section EtaleLocalRing

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The category of commutative rings in the universe `u + 1` has colimits over the small étale
neighbourhoods of a geometric point. -/
noncomputable instance (x : GeometricPoint B S hS F) :
    HasColimitsOfShape (SmallEtaleNeighborhood x)ᵒᵖ CommRingCat.{u + 1} :=
  hasColimitsOfShape_of_equivalence
    (AsSmall.equiv.{u, u + 1, u + 1} (C := (SmallEtaleNeighborhood x)ᵒᵖ)).symm

/-- The structure presheaf of the small étale site with its rings of sections raised to the universe
`u + 1`. -/
@[implicit_reducible]
def liftedStructurePresheaf : (SmallEtale B S hS F)ᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := CommRingCat.of (ULift.{u + 1} ((structurePresheaf B S hS F).obj U))
  map f := CommRingCat.ofHom (((structurePresheaf B S hS F).map f).hom.ulift)
  map_id U := by ext x; simp
  map_comp f g := by ext x; simp [RingHom.ulift_apply]

/-- The étale local ring of `F` at a geometric point: the stalk of the structure sheaf of the small
étale site. -/
@[stacks 04KG "étale local ring"]
noncomputable abbrev etaleLocalRing (x : GeometricPoint B S hS F) : CommRingCat.{u + 1} :=
  stalk x (liftedStructurePresheaf B S hS F)

/-- The homomorphism from the functions on a small étale neighbourhood to the étale local ring. -/
noncomputable def etaleLocalRingGerm (x : GeometricPoint B S hS F)
    (U : (SmallEtaleNeighborhood x)ᵒᵖ) :
    ((structurePresheaf B S hS F).obj (Opposite.op U.unop.chart)) →+*
      etaleLocalRing B S hS F x :=
  (colimit.ι (SmallEtaleNeighborhood.sections (liftedStructurePresheaf B S hS F)) U).hom.comp
    ULift.ringEquiv.symm.toRingHom

end EtaleLocalRing

/-! ### Images of geometric points -/

/-- The image of a geometric point under a morphism of presheaves. -/
noncomputable def geometricPointMap {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (z : GeometricPoint B S hS F) : GeometricPoint B S hS G :=
  ⟨FieldValuedPoint.map B S hS F f z.val, z.property⟩

/-- The point underlying `geometricPointMap f z` is the image of the point underlying `z`. -/
@[simp]
theorem geometricPointMap_image {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (z : GeometricPoint B S hS F) :
    (geometricPointMap f z).image = pointsMap B S hS F f z.image := rfl

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafUnder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import Preliminaries.Categories.Images.Sheaf
public import SchemeTheory.ConstructionsOfSchemes.FiniteTypeSubalgebra.Coproducts
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.CommRingImages
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.FunctorImages

/-!
# Algebra sheaves as sheaves of rings under the structure sheaf

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.underEquivalence`: algebra sheaves with sections in the
  universe of the schemes are the sheaves of rings under the structure sheaf.

## Main results

* `AlgebraicGeometry.Space.hasImages_algebraSheaf`,
  `AlgebraicGeometry.Space.hasBinaryCoproducts_algebraSheaf`: these algebra sheaves have images and
  binary coproducts.

## References

* [Stacks Project, Tag 082B](https://stacks.math.columbia.edu/tag/082B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F)

/-- Sheaves of commutative rings on the small étale site have images. -/
theorem hasImages_sheafSmallEtale :
    HasImages (Sheaf (SmallEtale.topology B S hS F) CommRingCat.{u}) :=
  DCAG.SheafImages.hasImages _ _

namespace AlgebraSheaf

variable {B S hS F hF}

/-- An algebra sheaf as a sheaf of rings under the structure sheaf. -/
def toUnder : AlgebraSheaf.{u, u} B S hS F hF ⥤ Under (structureSheaf B S hS F hF) where
  obj A := Under.mk A.hom
  map {A C} f := Under.homMk f.right
    (Sheaf.hom_ext (NatTrans.ext (funext fun U ↦
      CommRingCat.hom_ext (RingHom.ext fun r ↦ f.comm U r))))

/-- A sheaf of rings under the structure sheaf as an algebra sheaf. -/
def ofUnder : Under (structureSheaf B S hS F hF) ⥤ AlgebraSheaf.{u, u} B S hS F hF where
  obj X := ofHom X.hom
  map {X Y} g :=
    { right := g.right
      comm := fun U r ↦
        congrArg (fun t : structureSheaf B S hS F hF ⟶ Y.right ↦ (t.hom.app U).hom r)
          (Under.w g) }

/-- The sheaf of rings underlying `toUnder.obj A` is that of `A`. -/
@[simp]
theorem toUnder_obj_right (A : AlgebraSheaf.{u, u} B S hS F hF) :
    (toUnder.obj A).right = A.right :=
  rfl

/-- The structure morphism of `toUnder.obj A` is `A.hom`. -/
@[simp]
theorem toUnder_obj_hom (A : AlgebraSheaf.{u, u} B S hS F hF) :
    (toUnder.obj A).hom = A.hom :=
  rfl

/-- The morphism of sheaves of rings underlying `toUnder.map f` is that of `f`. -/
@[simp]
theorem toUnder_map_right {A C : AlgebraSheaf.{u, u} B S hS F hF} (f : A ⟶ C) :
    (toUnder.map f).right = f.right :=
  rfl

/-- The algebra sheaf `ofUnder.obj X` has underlying sheaf of rings `X.right`. -/
@[simp]
theorem ofUnder_obj_right (X : Under (structureSheaf B S hS F hF)) :
    (ofUnder.obj X).right = X.right :=
  rfl

/-- The structure map of `ofUnder.obj X` over `U` is the component of `X.hom` at `U`. -/
@[simp]
theorem ofUnder_obj_algebraMap (X : Under (structureSheaf B S hS F hF))
    (U : (SmallEtale B S hS F)ᵒᵖ) :
    (ofUnder.obj X).algebraMap U = (X.hom.hom.app U).hom :=
  rfl

/-- The morphism of sheaves of rings underlying `ofUnder.map g` is that of `g`. -/
@[simp]
theorem ofUnder_map_right {X Y : Under (structureSheaf B S hS F hF)} (g : X ⟶ Y) :
    (ofUnder.map g).right = g.right :=
  rfl

/-- `toUnder` commutes with the functors to sheaves of rings. -/
theorem toUnder_comp_forget :
    toUnder (B := B) (S := S) (hS := hS) (F := F) (hF := hF) ⋙
        Under.forget (structureSheaf B S hS F hF) =
      forget :=
  rfl

/-- Algebra sheaves are equivalent to sheaves of rings under the structure sheaf. -/
def underEquivalence :
    AlgebraSheaf.{u, u} B S hS F hF ≌ Under (structureSheaf B S hS F hF) where
  functor := toUnder
  inverse := ofUnder
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- `toUnder` is an equivalence of categories. -/
instance toUnder_isEquivalence :
    (toUnder (B := B) (S := S) (hS := hS) (F := F) (hF := hF)).IsEquivalence :=
  underEquivalence.isEquivalence_functor

/-- `ofUnder` is an equivalence of categories. -/
instance ofUnder_isEquivalence :
    (ofUnder (B := B) (S := S) (hS := hS) (F := F) (hF := hF)).IsEquivalence :=
  underEquivalence.isEquivalence_inverse

end AlgebraSheaf

/-- Algebra sheaves have images. -/
instance hasImages_algebraSheaf : HasImages (AlgebraSheaf.{u, u} B S hS F hF) :=
  have := hasImages_sheafSmallEtale B S hS F
  have : HasImages (Under (structureSheaf B S hS F hF)) := DCAG.UnderImages.hasImages
  DCAG.ReflectiveImages.hasImages_of_reflective AlgebraSheaf.underEquivalence.symm.toAdjunction

/-- Algebra sheaves have binary coproducts. -/
instance hasBinaryCoproducts_algebraSheaf :
    HasBinaryCoproducts (AlgebraSheaf.{u, u} B S hS F hF) :=
  have : HasColimitsOfShape (Discrete WalkingPair) (Under (structureSheaf B S hS F hF)) :=
    DCAG.UnderCoproducts.hasBinaryCoproducts
  Adjunction.hasColimitsOfShape_of_equivalence
    (AlgebraSheaf.toUnder (B := B) (S := S) (hS := hS) (F := F) (hF := hF))

end AlgebraicGeometry.Space

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraImageSurjective/CommRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.AlgebraImageSurjective.Transport
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.CommRingImages
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.FunctorImages

/-!
# The map onto the image of a morphism of presheaves of commutative rings

The map from the source of a morphism of commutative rings, or of presheaves of commutative rings,
onto its categorical image is surjective.

## Main results

* `surjective_factorThruImage_commRingCat`: the map onto the image of a morphism of commutative
  rings is surjective.
* `surjective_app_factorThruImage`: the map onto the image of a morphism of functors into
  commutative rings is surjective at every object.
* `presheaf_isLocallySurjective_factorThruImage`: the map onto the image of a morphism of presheaves
  of commutative rings is locally surjective for every topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG.AlgebraImageSurjective

/-- The map onto the image of a morphism of commutative rings is surjective. -/
theorem surjective_factorThruImage_commRingCat {R S : CommRingCat.{w}} (f : R ⟶ S) :
    Function.Surjective (factorThruImage f) :=
  surjective_factorThruImage (DCAG.CommRingImages.isImage f) f.hom.rangeRestrict_surjective

/-- The map onto the image of a morphism of functors into commutative rings is surjective at every
object. -/
theorem surjective_app_factorThruImage {D : Type u} [Category.{v} D] {F G : D ⥤ CommRingCat.{w}}
    (f : F ⟶ G) (j : D) : Function.Surjective ((factorThruImage f).app j) :=
  have h : (DCAG.FunctorImages.monoFactorisation f).e
      ≫ (IsImage.isoExt (DCAG.FunctorImages.isImage f) (Image.isImage f)).hom
      = factorThruImage f := IsImage.e_isoExt_hom _ _
  have hj : factorThruImage (f.app j)
      ≫ (IsImage.isoExt (DCAG.FunctorImages.isImage f) (Image.isImage f)).hom.app j
      = (factorThruImage f).app j := NatTrans.congr_app h j
  have ha : Function.Surjective
      ((IsImage.isoExt (DCAG.FunctorImages.isImage f) (Image.isImage f)).hom.app j) :=
    (ConcreteCategory.bijective_of_isIso _).2
  surjective_of_fac hj (surjective_factorThruImage_commRingCat (f.app j)) ha

/-- The map onto the image of a morphism of presheaves of commutative rings is locally surjective
for every topology. -/
theorem presheaf_isLocallySurjective_factorThruImage {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ CommRingCat.{w}} (f : F ⟶ G) :
    Presheaf.IsLocallySurjective J (factorThruImage f) :=
  Presheaf.isLocallySurjective_of_surjective J _ fun U ↦ surjective_app_factorThruImage f U

end DCAG.AlgebraImageSurjective

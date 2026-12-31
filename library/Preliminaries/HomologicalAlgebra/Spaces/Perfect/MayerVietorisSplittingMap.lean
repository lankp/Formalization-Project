/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisSplittingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import Preliminaries.DerivedCategories.MayerVietorisSplitting

/-!
# The image of a Mayer–Vietoris short complex under an additive functor

A Mayer–Vietoris short complex is a complex `M ⟶ N ⊞ V ⟶ A` given by a commutative square.

## Main definitions

* `CategoryTheory.ShortComplex.mapMayerVietorisIso`: its image under an additive functor is the
  Mayer–Vietoris short complex of the images.

## Main results

* `CategoryTheory.ShortComplex.shortExact_map_of_isIso`,
  `CategoryTheory.ShortComplex.shortExact_map_of_isZero`: two criteria for the image to be short
  exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {M N V A : C} (a : M ⟶ N) (b : M ⟶ V) (g : N ⟶ A) (d : V ⟶ A)
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasBinaryBiproducts C']
  (Φ : C ⥤ C') [Φ.Additive]

omit [Φ.Additive] in
/-- The images of the four morphisms of a Mayer–Vietoris short complex again give a complex. -/
theorem zero_map_mayerVietoris (h : biprod.lift a (-b) ≫ biprod.desc g d = 0) :
    biprod.lift (Φ.map a) (-(Φ.map b)) ≫ biprod.desc (Φ.map g) (Φ.map d) = 0 := by
  have hab : a ≫ g = b ≫ d := comp_eq_comp_of_mayerVietoris a b g d h
  rw [biprod.lift_desc, Preadditive.neg_comp, ← Φ.map_comp, ← Φ.map_comp, hab, add_neg_cancel]

/-- The image of a Mayer–Vietoris short complex under an additive functor is the Mayer–Vietoris
short complex of the images. -/
def mapMayerVietorisIso (h : biprod.lift a (-b) ≫ biprod.desc g d = 0) :
    (mayerVietoris a b g d h).map Φ ≅
      mayerVietoris (Φ.map a) (Φ.map b) (Φ.map g) (Φ.map d)
        (zero_map_mayerVietoris a b g d Φ h) :=
  have : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
  ShortComplex.isoMk (Iso.refl _) (Φ.mapBiprod N V) (Iso.refl _)
    (by
      dsimp [mayerVietoris]
      rw [Category.id_comp, biprod.map_lift_mapBiprod, Φ.map_neg])
    (by
      dsimp [mayerVietoris]
      rw [Category.comp_id, ← biprod.mapBiprod_inv_map_desc Φ N V,
        Iso.hom_inv_id_assoc])

variable [HasZeroObject C']

/-- The image of a Mayer–Vietoris short complex under an additive functor `Φ` is short exact if
`Φ` maps `M ⟶ V` and `N ⟶ A` to isomorphisms. -/
theorem shortExact_map_of_isIso (h : biprod.lift a (-b) ≫ biprod.desc g d = 0)
    (hb : IsIso (Φ.map b)) (hg : IsIso (Φ.map g)) :
    ((mayerVietoris a b g d h).map Φ).ShortExact :=
  have := hb
  have := hg
  ShortComplex.shortExact_of_iso (mapMayerVietorisIso a b g d Φ h).symm
    (mayerVietoris_shortExact_of_isIso (Φ.map a) (Φ.map b) (Φ.map g) (Φ.map d)
      (zero_map_mayerVietoris a b g d Φ h))

/-- The image of a Mayer–Vietoris short complex under an additive functor `Φ` is short exact if
`Φ(M)` and `Φ(N)` are zero and `Φ` maps `V ⟶ A` to an isomorphism. -/
theorem shortExact_map_of_isZero (h : biprod.lift a (-b) ≫ biprod.desc g d = 0)
    (hM : IsZero (Φ.obj M)) (hN : IsZero (Φ.obj N)) (hd : IsIso (Φ.map d)) :
    ((mayerVietoris a b g d h).map Φ).ShortExact :=
  have := hd
  ShortComplex.shortExact_of_iso (mapMayerVietorisIso a b g d Φ h).symm
    (mayerVietoris_shortExact_of_isZero (Φ.map a) (Φ.map b) (Φ.map g) (Φ.map d)
      (zero_map_mayerVietoris a b g d Φ h) hM hN)

end CategoryTheory.ShortComplex

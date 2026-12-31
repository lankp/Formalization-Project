/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/ClosedImmersionPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: a part of the file; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward

/-!
# Derived stalks of a direct image off a closed immersion

The derived stalks of `Ri_* K` vanish at the points outside the image of a closed immersion `i`.
-/
@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

noncomputable section

namespace DCAG.ClosedImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

section RingedSpace

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- **The derived stalk of `i_* K` vanishes off the image of a closed embedding.** Every
cohomology sheaf of `i_* K` is `i_*` of a cohomology sheaf of `K`, whose stalk off the image is
zero by `isZero_stalk_modulePushforward_of_notMemRange`; an object of the derived category whose
homology vanishes in every degree is zero.

With `derivedPushforwardIsoMapDerivedCategory` this says the derived stalk of `Ri_* K` vanishes
off the image. -/
theorem isZero_derivedStalk_mapDerivedCategory_of_notMemRange
    [PreservesFiniteColimits (modulePushforward i)]
    (hi : Topology.IsClosedEmbedding (ConcreteCategory.hom i.hom.base))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z))) (x : X.carrier)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.hom.base)) :
    IsZero ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor (structureSheafRing X) x).obj
      ((modulePushforward i).mapDerivedCategory.obj K)) := by
  set Y := (AlgebraicGeometry.SheafOfModules.derivedStalkFunctor (structureSheafRing X) x).obj
    ((modulePushforward i).mapDerivedCategory.obj K) with hY
  have hz : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor _ n).obj Y) := by
    intro n
    refine IsZero.of_iso (isZero_stalk_modulePushforward_of_notMemRange i hi
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheafRing Z)) n).obj K)
        x hx) ?_
    exact ((AlgebraicGeometry.SheafOfModules.derivedStalkHomologyIso (structureSheafRing X) x n).app
        ((modulePushforward i).mapDerivedCategory.obj K)) ≪≫
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X) x).mapIso
        (((modulePushforward i).mapDerivedCategoryHomologyIso n).app K)
  have hiso : IsIso (0 : Y ⟶ Y) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    rw [(hz n).eq_of_src ((DerivedCategory.homologyFunctor _ n).map (0 : Y ⟶ Y)) (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  calc (𝟙 Y) = CategoryTheory.inv (0 : Y ⟶ Y) ≫ (0 : Y ⟶ Y) := (IsIso.inv_hom_id _).symm
    _ = 0 := Limits.comp_zero

end RingedSpace

section Scheme

/-- The derived stalk of `Ri_* K` vanishes off the image, for a closed immersion of schemes. -/
theorem isZero_derivedStalk_derivedPushforward_of_notMemRange {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i]
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (x : X.toRingedSpace.carrier)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.toLRSHom.toShHom.hom.base)) :
    IsZero ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor
        (structureSheafRing X.toRingedSpace) x).obj
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i.toLRSHom.toShHom).obj
        K)) :=
  IsZero.of_iso
    (isZero_derivedStalk_mapDerivedCategory_of_notMemRange i.toLRSHom.toShHom
      (isClosedEmbedding_base_toShHom i) K x hx)
    ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor
      (structureSheafRing X.toRingedSpace) x).mapIso
      ((derivedPushforwardIsoMapDerivedCategoryOfSchemes i).app K))

end Scheme

end DCAG.ClosedImmersion

end

end

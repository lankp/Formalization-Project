/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictPushforward.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedRestrictPushforward.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.SheavesOnSpaces.RingedSpace.RestrictMorphism
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Pushforward of modules commutes with restriction to an open subspace

Let `i : Z ⟶ X` be a morphism of ringed spaces, let `U` be an open subspace of `X` and let `V` be
its preimage in `Z`. The restriction of `i_*F` to `U` is the pushforward of the restriction of `F`
to `V` along the restricted morphism `V ⟶ U`. The same holds for `Ri_*` if `i` is a closed
embedding.

## Main definitions

* `AlgebraicGeometry.RingedSpace.restrictPushforwardIso`: the isomorphism for modules.
* `AlgebraicGeometry.RingedSpace.derivedRestrictPushforwardIso`: the isomorphism on derived
  categories.

## Main results

* `AlgebraicGeometry.RingedSpace.isZero_derivedRestrict_derivedPushforward_of_preimage_eq_bot`:
  `Ri_*E` vanishes on an open subspace which does not meet the image of `i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) (U : Opens X.carrier)

/-- The functor taking an open `W` of `U` to its preimage in `Z`. -/
def restrictPushforwardOpens :
    Opens (X.restrict U.isOpenEmbedding).carrier ⥤ Opens Z.carrier :=
  restrictOpensInclusion X U ⋙ Opens.map i.hom.base

/-- The functor taking an open `W` of `U` to its preimage under the restricted morphism, as an open
of `Z`. -/
def pushforwardRestrictOpens :
    Opens (X.restrict U.isOpenEmbedding).carrier ⥤ Opens Z.carrier :=
  Opens.map (restrictHom i U).hom.base ⋙
    ((Opens.map i.hom.base).obj U).isOpenEmbedding.functor

/-- The two functors on opens agree. -/
def restrictPushforwardOpensIso :
    pushforwardRestrictOpens i U ≅ restrictPushforwardOpens i U :=
  restrictOpensIso i U

/-- The functor taking an open of `U` to its preimage in `Z` is continuous. -/
instance isContinuous_restrictPushforwardOpens :
    (restrictPushforwardOpens i U).IsContinuous
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology Z.carrier) :=
  Functor.isContinuous_comp (restrictOpensInclusion X U) (Opens.map i.hom.base)
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
    (Opens.grothendieckTopology X.carrier)
    (Opens.grothendieckTopology Z.carrier)

/-- The functor taking an open of `U` to its preimage under the restricted morphism is
continuous. -/
instance isContinuous_pushforwardRestrictOpens :
    (pushforwardRestrictOpens i U).IsContinuous
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology Z.carrier) :=
  Functor.isContinuous_of_iso (restrictPushforwardOpensIso i U).symm
    (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
    (Opens.grothendieckTopology Z.carrier)

/-- The morphism of sheaves of rings from `O_U` to the pushforward of `O_Z` along
`restrictPushforwardOpens`, given by `i`. -/
def restrictPushforwardData :
    structureSheafRing (X.restrict U.isOpenEmbedding) ⟶
      ((restrictPushforwardOpens i U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
        (Opens.grothendieckTopology Z.carrier)).obj (structureSheafRing Z) :=
  𝟙 (structureSheafRing (X.restrict U.isOpenEmbedding)) ≫
    ((restrictOpensInclusion X U).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.carrier)).map (structureSheafHom i)

/-- The morphism of sheaves of rings from `O_U` to the pushforward of `O_Z` along
`pushforwardRestrictOpens`, given by the restricted morphism. -/
def pushforwardRestrictData :
    structureSheafRing (X.restrict U.isOpenEmbedding) ⟶
      ((pushforwardRestrictOpens i U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
        (Opens.grothendieckTopology Z.carrier)).obj (structureSheafRing Z) :=
  structureSheafHom (restrictHom i U) ≫
    ((Opens.map (restrictHom i U).hom.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology
        (Z.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding).carrier)).map
      (𝟙 (structureSheafRing (Z.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding)))

/-- The restriction of `i_*F` to `U` as one pushforward. -/
theorem pushforward_comp_restrictModules_eq :
    pushforwardOXMod i ⋙ restrictModules X U =
      SheafOfModules.pushforward.{u} (F := restrictPushforwardOpens i U)
        (restrictPushforwardData i U) :=
  rfl

/-- The pushforward to `U` of the restriction of `F` as one pushforward. -/
theorem restrictModules_comp_pushforward_eq :
    restrictModules Z ((Opens.map i.hom.base).obj U) ⋙ pushforwardOXMod (restrictHom i U) =
      SheafOfModules.pushforward.{u} (F := pushforwardRestrictOpens i U)
        (pushforwardRestrictData i U) :=
  rfl

/-- The two morphisms of sheaves of rings agree. -/
theorem restrictPushforwardData_eq :
    restrictPushforwardData i U ≫
        (Functor.sheafPushforwardContinuousNatTrans
          (restrictPushforwardOpensIso i U).hom RingCat.{u}
          (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
          (Opens.grothendieckTopology Z.carrier)).app (structureSheafRing Z) =
      pushforwardRestrictData i U :=
  rfl

/-- The restriction of `i_*F` to `U` is the pushforward of the restriction of `F` to the preimage of
`U`. -/
def restrictPushforwardIso :
    pushforwardOXMod i ⋙ restrictModules X U ≅
      restrictModules Z ((Opens.map i.hom.base).obj U) ⋙ pushforwardOXMod (restrictHom i U) :=
  eqToIso (pushforward_comp_restrictModules_eq i U) ≪≫
    SheafOfModules.pushforwardCongr₂ (restrictPushforwardData i U)
      (restrictPushforwardOpensIso i U) (restrictPushforwardData_eq i U) ≪≫
    eqToIso (restrictModules_comp_pushforward_eq i U).symm

/-- The restriction of `i_*O_Z` to `U` is the pushforward of the structure sheaf of the preimage of
`U`. -/
def restrictPushforwardStructureModuleIso :
    (restrictModules X U).obj (pushforwardStructureModule i) ≅
      pushforwardStructureModule (restrictHom i U) :=
  (restrictPushforwardIso i U).app (structureModule Z)

/-- If the preimage of `U` in `Z` is empty, `i_*F` vanishes on `U`. -/
theorem isZero_restrictModules_pushforward_of_preimage_eq_bot
    (hU : (Opens.map i.hom.base).obj U = ⊥) (F : OXMod.{u, u} Z) :
    IsZero ((restrictModules X U).obj ((pushforwardOXMod i).obj F)) := by
  refine isZero_iff_forall_subsingleton_sections.mpr fun W ↦ AddCommGrpCat.subsingleton_of_isZero
    (TopCat.Sheaf.isTerminalOfEqEmpty (⟨F.val.presheaf, F.isSheaf⟩ : TopCat.Sheaf _ Z.carrier)
      (U := (restrictPushforwardOpens i U).obj W.unop) (eq_bot_iff.mpr ?_)).isZero
  rw [← hU]
  rintro x ⟨y, -, hy⟩
  exact (congrArg (· ∈ U) hy).mp y.2

section Derived

variable [HasDerivedCategory.{d} (OXMod.{u, u} Z)] [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]

/-- If the preimage of `U` in `Z` is empty, `Ri_*E` vanishes on `U`. -/
theorem isZero_derivedRestrict_derivedPushforward_of_preimage_eq_bot
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hU : (Opens.map i.hom.base).obj U = ⊥) (E : DerivedCategory (OXMod.{u, u} Z)) :
    IsZero ((derivedRestrictModules X U).obj ((derivedPushforwardOXMod i hi).obj E)) := by
  let K := DerivedCategory.Q.objPreimage E
  have h : IsZero (restrictComplex
      (((pushforwardOXMod i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) U) :=
    (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _ fun j ↦
      (isZero_restrictModules_pushforward_of_preimage_eq_bot i U hU (K.X j)).eq_of_src _ _)
  exact (DerivedCategory.Q.map_isZero h).of_iso
    ((derivedRestrictModules X U).mapIso
        ((derivedPushforwardOXMod i hi).mapIso (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
          (derivedPushforwardOXModFactors i hi).app K) ≪≫
      derivedRestrictModulesObjQIso X U _)

variable [HasDerivedCategory.{d'}
  (OXMod.{u, u} (Z.restrict ((Opens.map i.hom.base).obj U).isOpenEmbedding))]

/-- The restriction of `Ri_*E` to `U` is the derived pushforward of the restriction of `E` to the
preimage of `U`. -/
def derivedRestrictPushforwardIso (hi : Topology.IsClosedEmbedding i.hom.base) :
    derivedPushforwardOXMod i hi ⋙ derivedRestrictModules X U ≅
      derivedRestrictModules Z ((Opens.map i.hom.base).obj U) ⋙
        derivedPushforwardOXMod (restrictHom i U) (isClosedEmbedding_restrictHom i U hi) :=
  haveI := preservesFiniteColimits_pushforwardOXMod i hi
  haveI := preservesFiniteColimits_pushforwardOXMod (restrictHom i U)
    (isClosedEmbedding_restrictHom i U hi)
  haveI := comp_preservesFiniteLimits (restrictModules.{u, u, u} Z ((Opens.map i.hom.base).obj U))
    (pushforwardOXMod (restrictHom i U))
  haveI := comp_preservesFiniteColimits (restrictModules.{u, u, u} Z ((Opens.map i.hom.base).obj U))
    (pushforwardOXMod (restrictHom i U))
  Dualizing.mapDerivedCategoryCompNatIso _ _ _ (restrictPushforwardIso i U) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _

/-- The restriction of `Ri_*E` to `U`, for a given `E`. -/
def derivedRestrictPushforwardObjIso (hi : Topology.IsClosedEmbedding i.hom.base)
    (E : DerivedCategory (OXMod.{u, u} Z)) :
    (derivedRestrictModules X U).obj ((derivedPushforwardOXMod i hi).obj E) ≅
      (derivedPushforwardOXMod (restrictHom i U) (isClosedEmbedding_restrictHom i U hi)).obj
        ((derivedRestrictModules Z ((Opens.map i.hom.base).obj U)).obj E) :=
  (derivedRestrictPushforwardIso i U hi).app E

end Derived

end AlgebraicGeometry.RingedSpace

end

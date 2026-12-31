/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeDerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor

/-!
# The relocalization of derived categories and the derived tensor product

Let `g : T ⟶ S` be a morphism of a big fppf site and `X` an algebraic space over `T`. The
equivalence `ρ : D(𝒪_X) ≌ D(𝒪_{Λ X})` of `AlgebraicGeometry.Space.relocalizeDerivedFunctor` is a
derived pullback, so it is compatible with the derived tensor product.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeRingedToposHom`: the morphism of small étale ringed topoi
  `(Λ X)_{étale} ⟶ X_{étale}` given by the equivalence of sites.
* `AlgebraicGeometry.Space.relocalizeDerivedPullbackIso`: its derived pullback is `ρ`.
* `AlgebraicGeometry.Space.relocalizeDerivedTensorIso`: `ρ(K ⊗^L L) ≅ ρ K ⊗^L ρ L`, naturally in
  `(K, L)`.

## References

* [Stacks, Tag 07A4], [Stacks, Tag 06YY]

## Tags

algebraic space, derived tensor product, change of base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) (X : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
  (hX : IsAlgebraicSpace B T hT X)

/-- The equivalence `(Λ X)_{étale} ⟶ X_{étale}` as a morphism of ringed sites. -/
def relocalizeRingedSiteHom :
    RingedSite.HomGeneral
      (smallEtaleRingedSite B S hS _ (isAlgebraicSpace_relocalize' B hT hS g X hX))
      (smallEtaleRingedSite B T hT X hX) :=
  DCAG.SheafOfModules.reindexRingedSiteHom (SmallEtale.topology B S hS _)
    (SmallEtale.relocalize B hT hS g X hX).symm (structureSheaf B T hT X hX)

/-- The morphism of small étale ringed topoi underlying `relocalizeRingedSiteHom`. -/
abbrev relocalizeRingedToposHom :
    RingedToposHom (smallEtaleRingedTopos B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩)
      (smallEtaleRingedTopos B T hT ⟨X, hX⟩) :=
  (relocalizeRingedSiteHom B hT hS g X hX).toRingedToposHom

/-- The pushforward of modules along `relocalizeRingedToposHom` is the inverse of the
relocalization of modules. -/
def relocalizePushforwardModulesIso :
    (relocalizeRingedToposHom B hT hS g X hX).pushforwardModules ≅
      ((relocalizeModulesEquivalenceSymm B hT hS g X hX).inverse :
        SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩) ⥤
          SheafOfModules.{u} (ringedToposStructureRingSheaf B T hT ⟨X, hX⟩)) :=
  (relocalizeRingedSiteHom B hT hS g X hX).pushforwardToposIsoGeneral ≪≫ Iso.refl _

/-- The pullback of modules along `relocalizeRingedToposHom` is the relocalization of modules. -/
def relocalizePullbackModulesIso :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩)
        (Y := smallEtaleRingedTopos B T hT ⟨X, hX⟩)
        (relocalizeRingedToposHom B hT hS g X hX).toModulesHom ≅
      (relocalizeModulesEquivalence B hT hS g X hX).functor :=
  Adjunction.leftAdjointUniq
    ((RingedToposHom.pullbackAdjPushforwardModules
      (relocalizeRingedToposHom B hT hS g X hX)).ofNatIsoRight
        (relocalizePushforwardModulesIso B hT hS g X hX))
    (relocalizeModulesEquivalenceSymm B hT hS g X hX).toAdjunction ≪≫
  relocalizeModulesEquivalenceSymmFunctorIso B hT hS g X hX

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- The derived pullback along `relocalizeRingedToposHom` exists ([Stacks, Tag 06YY]). -/
instance hasLeftDerivedFunctor_relocalizePullbackOnHomotopy :
    (pullbackOnHomotopy (relocalizeRingedToposHom B hT hS g X hX)).HasLeftDerivedFunctor
    (quasiIsoTarget (Y := smallEtaleRingedTopos B T hT ⟨X, hX⟩)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy
    (X := smallEtaleRingedTopos B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩)
    (Y := smallEtaleRingedTopos B T hT ⟨X, hX⟩) (relocalizeRingedToposHom B hT hS g X hX)

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- **The relocalization of derived categories is a derived pullback**, that along
`relocalizeRingedToposHom`. -/
def relocalizeDerivedPullbackIso :
    derivedPullback (X := smallEtaleRingedTopos B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩)
        (Y := smallEtaleRingedTopos B T hT ⟨X, hX⟩) (relocalizeRingedToposHom B hT hS g X hX) ≅
      relocalizeDerivedFunctor B hT hS g X hX :=
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩)
    (Y := smallEtaleRingedTopos B T hT ⟨X, hX⟩)
    (relocalizeRingedToposHom B hT hS g X hX).toModulesHom
  let G : type_of% F := (relocalizeModulesEquivalence B hT hS g X hX).functor
  haveI : F.Additive :=
    RingedToposHom.pullbackModules_additive (relocalizeRingedToposHom B hT hS g X hX)
  haveI : G.Additive := relocalizeModulesEquivalence_functor_additive B hT hS g X hX
  haveI : G.IsEquivalence :=
    inferInstanceAs (relocalizeModulesEquivalence B hT hS g X hX).functor.IsEquivalence
  DCAG.Homology.leftDerivedIsoMapDerivedCategoryOfIso F G _
    (derivedPullbackComparison (relocalizeRingedToposHom B hT hS g X hX))
    (relocalizePullbackModulesIso B hT hS g X hX)

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- **Relocalization and the derived tensor product**: `ρ(K ⊗^L L) ≅ ρ K ⊗^L ρ L`, naturally in `(K,
L)`.  The functor `ρ` is the derived pullback along the morphism of ringed topoi
`relocalizeRingedToposHom`, and derived pullbacks commute with derived tensor products ([Stacks, Tag
07A4]). -/
def relocalizeDerivedTensorIso :
    Functor.uncurry.obj (smallEtaleDerivedTensor B T hT ⟨X, hX⟩) ⋙
        relocalizeDerivedFunctor B hT hS g X hX ≅
      (relocalizeDerivedFunctor B hT hS g X hX).prod (relocalizeDerivedFunctor B hT hS g X hX) ⋙
        Functor.uncurry.obj
          (smallEtaleDerivedTensor B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩) :=
  Functor.isoWhiskerLeft _ (relocalizeDerivedPullbackIso B hT hS g X hX).symm ≪≫
    derivedPullbackTensorIso (relocalizeRingedToposHom B hT hS g X hX)
      (smallEtaleDerivedTensorProduct B S hS
        ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩)
      (smallEtaleDerivedTensorProduct B T hT ⟨X, hX⟩) ≪≫
    Functor.isoWhiskerRight (NatIso.prod (relocalizeDerivedPullbackIso B hT hS g X hX)
      (relocalizeDerivedPullbackIso B hT hS g X hX)) _

/-- `relocalizeDerivedTensorIso` at one pair of objects. -/
def relocalizeDerivedTensorObjIso (K L : DerivedCategory (Modules.{u, u} B T hT X hX)) :
    (relocalizeDerivedFunctor B hT hS g X hX).obj
        (((smallEtaleDerivedTensor B T hT ⟨X, hX⟩).obj K).obj L) ≅
      ((smallEtaleDerivedTensor B S hS
          ⟨_, isAlgebraicSpace_relocalize' B hT hS g X hX⟩).obj
        ((relocalizeDerivedFunctor B hT hS g X hX).obj K)).obj
          ((relocalizeDerivedFunctor B hT hS g X hX).obj L) :=
  (relocalizeDerivedTensorIso B hT hS g X hX).app (K, L)

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/OpenImmersionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.RestrictionAlongAnOpenImmersion
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# Pullback along an open immersion of ringed spaces preserves injectives

An open immersion `i : U ⟶ X` of ringed spaces is an isomorphism onto the open subspace on its
image, followed by the inclusion.  Pullback along the inclusion is restriction to an open subset.
Hence pullback along `i` preserves injective objects.

## Main definitions

* `openImmersionImageIso i`: the isomorphism of `U` with the open subspace on the image of `i`.
* `modulePullbackOpenInclusionIso X U`: restriction to `U` is pullback along the inclusion.
* `modulePullbackOpenImmersionIso i`: `i^*` is restriction to the image, followed by an equivalence.
* `restrictedPushforwardOpenImmersionIso i f`: `(i ≫ f)_* i^*` depends on the image of `i` only.

## Main results

* `modulePullbackIso_isEquivalence`: pullback along an isomorphism is an equivalence.
* `modulePullback_preservesInjectiveObjects`: pullback along an open immersion preserves injective
  objects.
* `openImmersionImages_cover_intersection`: covers by the ranges of open immersions, in terms of
  open subsets. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace DCAG.Cohomology

/-- Pullback of sheaves of modules along an isomorphism of ringed spaces is an equivalence. -/
theorem modulePullbackIso_isEquivalence {X Y : RingedSpace.{u, u}} (e : X ≅ Y) :
    (modulePullback e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (modulePullback e.inv)
    ((DCAG.PullbackPseudofunctor.modulePullbackIdIso Y).symm ≪≫
      (eqToIso (congrArg modulePullback e.inv_hom_id)).symm ≪≫ modulePullbackComp e.inv e.hom)
    ((modulePullbackComp e.hom e.inv).symm ≪≫
      eqToIso (congrArg modulePullback e.hom_inv_id) ≪≫
      DCAG.PullbackPseudofunctor.modulePullbackIdIso X)

namespace RelativeMayerVietoris

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

/-! ### Pushforward and pullback along an isomorphism -/

/-- For an isomorphism `e` of ringed spaces, `e^* ⋙ e_*` is isomorphic to the identity. -/
def modulePullbackPushforwardIso
    {X Y : RingedSpace.{u, u}} (e : X ≅ Y) :
    modulePullback e.hom ⋙ modulePushforward e.hom ≅
      𝟭 (SheafOfModules (structureSheafRing Y)) := by
  have := DCAG.Cohomology.modulePullbackIso_isEquivalence e
  let adj := modulePullbackPushforwardAdjunction e.hom
  have : IsIso adj.unit := Adjunction.unit_isIso_of_L_fully_faithful adj
  exact (asIso adj.unit).symm

/-! ### The concrete restriction to an open subset as a pullback -/

/-- Restriction of sheaves of modules to an open subset `U` of `X` is left adjoint to
pushforward along the canonical inclusion of the open subspace. -/
def moduleRestrictionAdjunction
    (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    moduleRestriction X U ⊣ modulePushforward (X.ofRestrict U.isOpenEmbedding) :=
  ExtensionByZeroModules.jStarAdjunction U (structureSheafRing X)

/-- Restriction to an open subset is isomorphic to the pullback along the canonical inclusion
of the corresponding open subspace. -/
def modulePullbackOpenInclusionIso
    (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    moduleRestriction X U ≅ modulePullback (X.ofRestrict U.isOpenEmbedding) :=
  (moduleRestrictionAdjunction X U).leftAdjointUniq
    (modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding))

/-- Pullback along the canonical inclusion of an open subspace preserves injective objects. -/
theorem modulePullbackOpenInclusion_preservesInjective
    (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (I : SheafOfModules (structureSheafRing X)) [Injective I] :
    Injective ((modulePullback (X.ofRestrict U.isOpenEmbedding)).obj I) :=
  Injective.of_iso ((modulePullbackOpenInclusionIso X U).app I)
    ((moduleRestriction_preservesInjectiveObjects X U).injective_obj inferInstance)

/-! ### Reducing an abstract open immersion to the inclusion of its image -/

/-- The range of an open immersion is the range of the inclusion of its image. -/
private theorem range_eq_range_openSubspaceInclusion {X U : RingedSpace.{u, u}} (i : U ⟶ X)
    [SheafedSpace.IsOpenImmersion i] :
    Set.range i.hom.base = Set.range (openSubspaceInclusion X (immImage i)).hom.base :=
  (Opens.set_range_inclusion' (immImage i)).symm

/-- An open immersion of ringed spaces is an isomorphism onto the open subspace on its image. -/
def openImmersionImageIso {X U : RingedSpace.{u, u}} (i : U ⟶ X)
    [SheafedSpace.IsOpenImmersion i] : U ≅ restrictToOpen X (immImage i) :=
  have : SheafedSpace.IsOpenImmersion (openSubspaceInclusion X (immImage i)) :=
    SheafedSpace.IsOpenImmersion.ofRestrict X (immImage i).isOpenEmbedding
  SheafedSpace.isoMk (PresheafedSpace.IsOpenImmersion.isoOfRangeEq i.hom
    (openSubspaceInclusion X (immImage i)).hom (by exact range_eq_range_openSubspaceInclusion i))

/-- The open immersion `i` is `openImmersionImageIso i`, followed by the inclusion of its image. -/
theorem openImmersionImageIso_hom_comp {X U : RingedSpace.{u, u}} (i : U ⟶ X)
    [SheafedSpace.IsOpenImmersion i] :
    (openImmersionImageIso i).hom ≫ openSubspaceInclusion X (immImage i) = i :=
  have : SheafedSpace.IsOpenImmersion (openSubspaceInclusion X (immImage i)) :=
    SheafedSpace.IsOpenImmersion.ofRestrict X (immImage i).isOpenEmbedding
  SheafedSpace.forgetToPresheafedSpace_faithful.map_injective
    (PresheafedSpace.IsOpenImmersion.lift_fac _ i.hom (range_eq_range_openSubspaceInclusion i).le)

/-- The pullback along an open immersion is the pullback along the inclusion of its image
followed by the pullback along `openImmersionImageIso`. -/
def modulePullbackOpenImmersionIso
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i] :
    modulePullback i ≅
      modulePullback (openSubspaceInclusion X (immImage i)) ⋙
        modulePullback (openImmersionImageIso i).hom :=
  (eqToIso (congrArg (fun k : U ⟶ X ↦ modulePullback k)
      (openImmersionImageIso_hom_comp i).symm)).trans
    (modulePullbackComp (openImmersionImageIso i).hom
      (openSubspaceInclusion X (immImage i)))

/-- Pullback along an open immersion preserves injective objects. -/
theorem modulePullback_preservesInjectiveObjects
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i] :
    (modulePullback i).PreservesInjectiveObjects := by
  constructor
  intro I _
  have := DCAG.Cohomology.modulePullbackIso_isEquivalence (openImmersionImageIso i)
  have : (modulePullback (openImmersionImageIso i).hom).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_isEquivalence
  exact (Injective.iso_iff ((modulePullbackOpenImmersionIso i).app I)).2 <|
    (modulePullback (openImmersionImageIso i).hom).injective_obj_of_injective
      (modulePullbackOpenInclusion_preservesInjective X (immImage i) I)

/-- Restriction to an open subset `U` of `X`, followed by pushforward along the inclusion of
the open subspace and then along `f`, is the pullback-pushforward composite attached to the
inclusion. -/
def restrictedPushforwardIso
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (U : Opens X.carrier) :
    (moduleRestriction X U ⋙
        modulePushforward (X.ofRestrict U.isOpenEmbedding)) ⋙ modulePushforward f ≅
      modulePullback (X.ofRestrict U.isOpenEmbedding) ⋙
        modulePushforward (X.ofRestrict U.isOpenEmbedding ≫ f) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (moduleRestriction X U)
      (modulePushforwardComp (X.ofRestrict U.isOpenEmbedding) f) ≪≫
    Functor.isoWhiskerRight (modulePullbackOpenInclusionIso X U)
      (modulePushforward (X.ofRestrict U.isOpenEmbedding ≫ f))

/-- The restricted direct image attached to the image of an open immersion `i` is isomorphic to
the one attached to `i` itself. -/
def restrictedPushforwardOpenImmersionIso
    {X Y U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i] (f : X ⟶ Y) :
    modulePullback (openSubspaceInclusion X (immImage i)) ⋙
        modulePushforward (openSubspaceInclusion X (immImage i) ≫ f) ≅
      modulePullback i ⋙ modulePushforward (i ≫ f) := by
  let e := openImmersionImageIso i
  let j := openSubspaceInclusion X (immImage i)
  have : SheafedSpace.IsOpenImmersion j :=
    SheafedSpace.IsOpenImmersion.ofRestrict X (immImage i).isOpenEmbedding
  have he : e.hom ≫ j = i := openImmersionImageIso_hom_comp i
  have hipush : i ≫ f = e.hom ≫ (j ≫ f) := by rw [← Category.assoc, he]
  have epullback : modulePullback i ≅ modulePullback j ⋙ modulePullback e.hom :=
    (eqToIso (congrArg (fun k : U ⟶ X ↦ modulePullback k) he.symm)).trans
      (modulePullbackComp e.hom j)
  have epushforward : modulePushforward (i ≫ f) ≅
      modulePushforward e.hom ⋙ modulePushforward (j ≫ f) :=
    (eqToIso (congrArg modulePushforward hipush)).trans
      (modulePushforwardComp e.hom (j ≫ f)).symm
  let ecancel := modulePullbackPushforwardIso e
  let eAssoc₁ := Functor.associator (modulePullback j) (modulePullback e.hom)
    (modulePushforward e.hom ⋙ modulePushforward (j ≫ f))
  let eAssoc₂ := Functor.isoWhiskerLeft (modulePullback j)
    (Functor.associator (modulePullback e.hom) (modulePushforward e.hom)
      (modulePushforward (j ≫ f))).symm
  let eCancel := Functor.isoWhiskerLeft (modulePullback j)
    (Functor.isoWhiskerRight ecancel (modulePushforward (j ≫ f)))
  let eUnit := Functor.isoWhiskerLeft (modulePullback j)
    (Functor.leftUnitor (modulePushforward (j ≫ f)))
  exact eUnit.symm ≪≫ eCancel.symm ≪≫ eAssoc₂ ≪≫ eAssoc₁.symm ≪≫
    (Functor.isoWhiskerRight epullback
      (modulePushforward e.hom ⋙ modulePushforward (j ≫ f))).symm ≪≫
    Functor.isoWhiskerLeft (modulePullback i) epushforward.symm

/-- A cover of `X` by the ranges of two open immersions, with a third cutting out their
intersection, is a cover of `X` by the two images with their meet. -/
theorem openImmersionImages_cover_intersection
    {X U V W : RingedSpace.{u, u}} (iU : U ⟶ X) (iV : V ⟶ X) (iW : W ⟶ X)
    [SheafedSpace.IsOpenImmersion iU] [SheafedSpace.IsOpenImmersion iV]
    [SheafedSpace.IsOpenImmersion iW]
    (cover : Set.range iU.hom.base ∪ Set.range iV.hom.base = Set.univ)
    (intersection : Set.range iW.hom.base =
      Set.range iU.hom.base ∩ Set.range iV.hom.base) :
    immImage iU ⊔ immImage iV = ⊤ ∧
      immImage iW = immImage iU ⊓ immImage iV := by
  constructor
  · ext x
    change x ∈ Set.range iU.hom.base ∪ Set.range iV.hom.base ↔ x ∈ Set.univ
    simpa using congrArg (fun s : Set X.carrier ↦ x ∈ s) cover
  · ext x
    change x ∈ Set.range iW.hom.base ↔
      x ∈ Set.range iU.hom.base ∩ Set.range iV.hom.base
    simpa using congrArg (fun s : Set X.carrier ↦ x ∈ s) intersection

end RelativeMayerVietoris

end DCAG.Cohomology

end

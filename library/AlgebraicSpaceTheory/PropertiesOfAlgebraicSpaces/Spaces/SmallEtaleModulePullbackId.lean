/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackId.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleBaseChangeUnitors
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp

/-!
# Direct image and pullback of modules along an identity

For an algebraic space $X$ over $S$ the direct image and the pullback of $𝒪_X$-modules along the
identity of $X$ are isomorphic to the identity functor.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDirectImageIdIso`: the direct image of sheaves of sets along
  the identity is the identity.
* `AlgebraicGeometry.Space.modulePushforwardIdIso`: the direct image of modules along the identity
  is the identity.
* `AlgebraicGeometry.Space.modulePullbackIdIso`: the pullback of modules along the identity is the
  identity.

## Main results

* `AlgebraicGeometry.Space.structureSharpSet_id`: the map $𝒪_X → (id_X)_*𝒪_X$ is the canonical
  isomorphism.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The direct image of sheaves of sets -/

/-- On the site of algebraic spaces étale over $X$ the direct image of sheaves of sets along the
identity is the identity. -/
def spacesDirectImageIdIso (X : AlgebraicSpaces B S hS) :
    spacesDirectImage B S hS (𝟙 X) ≅ 𝟭 (Sheaf (SpacesEtale.topology B S hS X) (Type u)) :=
  Functor.sheafPushforwardContinuousId' (spacesBaseChangeId B S hS X) (Type u)
    (SpacesEtale.topology B S hS X)

/-- The counit of the adjunction of restriction to étale charts and right Kan extension is an
isomorphism. -/
instance isIso_comparisonCounit_app (X : AlgebraicSpaces B S hS)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    IsIso ((comparisonAdjunction B S hS X).counit.app F) := by
  rw [← restriction_map_ranIso_inv_comp_counitIso B S hS X F]
  exact IsIso.comp_isIso' (((smallEtaleComparisonRestriction B S hS X).mapIso
      ((smallEtaleComparisonRanIso B S hS X).app F).symm).isIso_hom)
    (((smallEtaleComparisonRestriction B S hS X).asEquivalence.counitIso.app F).isIso_hom)

/-- The right Kan extension of a sheaf of sets from the étale charts, restricted to the étale
charts, is the sheaf. -/
def comparisonRanRestrictionIso (X : AlgebraicSpaces B S hS) :
    smallEtaleComparisonRan B S hS X ⋙ smallEtaleComparisonRestriction B S hS X ≅
      𝟭 (Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :=
  NatIso.ofComponents (fun F ↦ asIso ((comparisonAdjunction B S hS X).counit.app F))
    (fun φ ↦ (comparisonAdjunction B S hS X).counit.naturality φ)

/-- The direct image of sheaves of sets along the identity, in the form of a right Kan extension, is
the identity. -/
def smallEtaleDirectImageRanIdIso (X : AlgebraicSpaces B S hS) :
    smallEtaleDirectImageRan B S hS (𝟙 X) ≅
      𝟭 (Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :=
  Functor.isoWhiskerLeft (smallEtaleComparisonRan B S hS X)
      (Functor.isoWhiskerRight (spacesDirectImageIdIso B S hS X)
        (smallEtaleComparisonRestriction B S hS X)) ≪≫
    comparisonRanRestrictionIso B S hS X

/-- The direct image of sheaves of sets on the small étale site along the identity is the identity.
-/
def smallEtaleDirectImageIdIso (X : AlgebraicSpaces B S hS) :
    smallEtaleDirectImage B S hS (𝟙 X) ≅
      𝟭 (Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :=
  smallEtaleDirectImageRanIso B S hS (𝟙 X) ≪≫ smallEtaleDirectImageRanIdIso B S hS X

/-- On sections over an étale chart $V$, the isomorphism of the direct image along the identity with
the identity is the projection to the chart $V$ of $X ×_X V$. -/
theorem smallEtaleDirectImageRanIdIso_hom_app_apply (X : AlgebraicSpaces B S hS)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS X.1)
    (a : ((smallEtaleDirectImageRan B S hS (𝟙 X)).obj F).obj.obj (op V)) :
    ((smallEtaleDirectImageRanIdIso B S hS X).hom.app F).hom.app (op V) a =
      (chartProjection B S hS (𝟙 X) V
        (StructuredArrow.mk ((spacesBaseChangeId B S hS X).inv.app
          ((comparisonFunctor B S hS X).obj V)).op)).app F a :=
  rfl

/-- The direct image of sheaves of sets along the identity is an equivalence. -/
instance isEquivalence_smallEtaleDirectImage_id (X : AlgebraicSpaces B S hS) :
    (smallEtaleDirectImage B S hS (𝟙 X)).IsEquivalence :=
  Functor.isEquivalence_of_iso (smallEtaleDirectImageIdIso B S hS X).symm

/-! ### The map of structure sheaves -/

/-- The projection $X ×_X W → W$ is the isomorphism of base change along the identity with the
identity. -/
theorem toSpaces_map_spacesBaseChange_id_hom (X : AlgebraicSpaces B S hS)
    (W : SpacesEtale B S hS X) :
    (SpacesEtale.toSpaces B S hS X).map ((spacesBaseChangeId B S hS X).hom.app W) =
      (spacesBaseChange B S hS (𝟙 X)).projection.app W := by
  dsimp only [spacesBaseChangeId, spacesBaseChange, SpacesEtale.toSpaces]
  simp [Over.pullbackId, SpacesEtale.inclusion, ObjectProperty.lift]

/-- The inverse of the isomorphism $X ×_X W → W$, followed by the projection, is the identity. -/
theorem toSpaces_map_spacesBaseChange_id_inv_comp_projection (X : AlgebraicSpaces B S hS)
    (W : SpacesEtale B S hS X) :
    (SpacesEtale.toSpaces B S hS X).map ((spacesBaseChangeId B S hS X).inv.app W) ≫
        (spacesBaseChange B S hS (𝟙 X)).projection.app W =
      𝟙 ((SpacesEtale.toSpaces B S hS X).obj W) := by
  rw [← toSpaces_map_spacesBaseChange_id_hom]
  exact ((SpacesEtale.toSpaces B S hS X).map_comp _ _).symm.trans
    ((congrArg _ (Iso.inv_hom_id_app _ W)).trans (CategoryTheory.Functor.map_id _ _))

/-- The morphism from the chart $V$ of $X ×_X V$ to $V$ is the identity. -/
theorem chartBaseChangeMap_id (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.1) :
    chartBaseChangeMap B S hS (𝟙 X) V
        (StructuredArrow.mk ((spacesBaseChangeId B S hS X).inv.app
          ((comparisonFunctor B S hS X).obj V)).op) =
      𝟙 ((SmallEtale.toOver B S hS X.1).obj V) := by
  apply yoneda.map_injective
  rw [yoneda_map_chartBaseChangeMap]
  refine Eq.trans (congrArg (fun m ↦ m.hom)
    (toSpaces_map_spacesBaseChange_id_inv_comp_projection B S hS X
      ((comparisonFunctor B S hS X).obj V))) ?_
  exact (CategoryTheory.Functor.map_id yoneda _).symm

/-- The pullback of functions from $V$ to the chart $V$ of $X ×_X V$ is the identity. -/
theorem chartPullback_id (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.1)
    (x : (structureSetSheaf B S hS X).obj.obj (op V)) :
    chartPullback B S hS (𝟙 X) V
        (StructuredArrow.mk ((spacesBaseChangeId B S hS X).inv.app
          ((comparisonFunctor B S hS X).obj V)).op) x = x :=
  congrArg (fun g ↦ (forget CommRingCat.{u}).map
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op) x)
    (chartBaseChangeMap_id B S hS X V)

/-- The map $𝒪_X → (id_X)_*𝒪_X$, followed by the isomorphism of the direct image with the identity,
is the identity, with the direct image as a right Kan extension. -/
theorem structureSharpRanSet_id (X : AlgebraicSpaces B S hS) :
    structureSharpRanSet B S hS (𝟙 X) ≫
        (smallEtaleDirectImageRanIdIso B S hS X).hom.app (structureSetSheaf B S hS X) =
      𝟙 (structureSetSheaf B S hS X) := by
  refine Sheaf.hom_ext_sections (fun W x ↦ ?_)
  obtain ⟨V⟩ := W
  exact (smallEtaleDirectImageRanIdIso_hom_app_apply B S hS X (structureSetSheaf B S hS X) V
      (structureMapApp B S hS (𝟙 X) V x)).trans
    ((chartProjection_structureMapApp B S hS (𝟙 X) V _ x).trans
      (chartPullback_id B S hS X V x))

/-- The map $𝒪_X → (id_X)_*𝒪_X$, followed by the isomorphism of the direct image with the identity,
is the identity. -/
theorem structureSharpSet_comp_idIso (X : AlgebraicSpaces B S hS) :
    structureSharpSet B S hS (𝟙 X) ≫
        (smallEtaleDirectImageIdIso B S hS X).hom.app (structureSetSheaf B S hS X) =
      𝟙 (structureSetSheaf B S hS X) := by
  have h : (smallEtaleDirectImageIdIso B S hS X).hom.app (structureSetSheaf B S hS X) =
      (smallEtaleDirectImageRanIso B S hS (𝟙 X)).hom.app (structureSetSheaf B S hS X) ≫
        (smallEtaleDirectImageRanIdIso B S hS X).hom.app (structureSetSheaf B S hS X) := rfl
  rw [h, ← Category.assoc, structureSharpSet_comp_ranIso, structureSharpRanSet_id]

/-- The map $𝒪_X → (id_X)_*𝒪_X$ is on sheaves of sets the canonical isomorphism. -/
theorem structureSharpSet_id (X : AlgebraicSpaces B S hS) :
    structureSharpSet B S hS (𝟙 X) =
      (smallEtaleDirectImageIdIso B S hS X).inv.app (structureSetSheaf B S hS X) :=
  (Iso.comp_hom_eq_id
    ((smallEtaleDirectImageIdIso B S hS X).app (structureSetSheaf B S hS X))).mp
    (structureSharpSet_comp_idIso B S hS X)

/-- The map $𝒪_X → (id_X)_*𝒪_X$ is an isomorphism of sheaves of rings. -/
instance isIso_structureSharp_id (X : AlgebraicSpaces B S hS) :
    IsIso (structureSharp B S hS (𝟙 X)) := by
  have h : IsIso ((sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})).map
      (structureSharp B S hS (𝟙 X))) := by
    rw [show (sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u})).map
        (structureSharp B S hS (𝟙 X)) =
        (smallEtaleDirectImageIdIso B S hS X).inv.app (structureSetSheaf B S hS X) from
      structureSharpSet_id B S hS X]
    exact ((smallEtaleDirectImageIdIso B S hS X).app
      (structureSetSheaf B S hS X)).isIso_inv
  exact isIso_of_reflects_iso (structureSharp B S hS (𝟙 X))
    (sheafCompose (SmallEtale.topology B S hS X.1) (forget RingCat.{u}))

/-! ### Modules -/

/-- The direct image of $𝒪_X$-modules along the identity is the identity. -/
@[stacks 03LU "the unit law for the direct image"]
def modulePushforwardIdIso (X : AlgebraicSpaces B S hS) :
    modulePushforward B S hS (𝟙 X) ≅ 𝟭 (Modules.{u, u} B S hS X.1 X.2) :=
  eqToIso (pushforwardModules_eq_modulePushforward B S hS (𝟙 X)).symm ≪≫
    (RingedToposHom.pushforwardModulesIsoId (smallEtaleRingedToposHom B S hS (𝟙 X))
      (smallEtaleDirectImageIdIso B S hS X).symm
      ((forgetRing_map_fSharp B S hS (𝟙 X)).trans (structureSharpSet_id B S hS X))).symm

/-- The pullback of $𝒪_X$-modules along the identity is the identity. -/
@[stacks 03LU
  "the unit law: the inverse image of modules along an identity is the identity functor"]
def modulePullbackIdIso (X : AlgebraicSpaces B S hS) :
    modulePullback B S hS (𝟙 X) ≅ 𝟭 (Modules.{u, u} B S hS X.1 X.2) :=
  Adjunction.leftAdjointIdIso (modulePullbackAdjunction B S hS (𝟙 X))
    (modulePushforwardIdIso B S hS X)

/-- The pullback of $𝒪_X$-modules along the identity is an equivalence. -/
instance isEquivalence_modulePullback_id (X : AlgebraicSpaces B S hS) :
    (modulePullback B S hS (𝟙 X)).IsEquivalence :=
  Functor.isEquivalence_of_iso (modulePullbackIdIso B S hS X).symm

end AlgebraicGeometry.Space

end

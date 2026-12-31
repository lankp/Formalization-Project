/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleOpenCoverQuasicoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite

/-!
# The associated module on the small étale site is quasi-coherent

Let `S` be a scheme of a big étale site. The associated module `𝓕^a` on the small étale site of a
quasi-coherent `𝒪_S`-module `𝓕` is quasi-coherent. A presentation of `𝓕` over an open `V` of `S`
gives a presentation of `𝓕^a` over `V`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.opensStarIso`: the intersection with an open `V` is the product with
  `V` in the small étale site, as functors to the localization at `V`.
* `AlgebraicGeometry.SmallEtale.associatedModuleOverIso`: the associated module of a restriction to
  `V` is the restriction of the associated module.

## Main results

* `AlgebraicGeometry.SmallEtale.coversTop_opensToSmallEtale`: a Zariski covering of `S` covers the
  final object of the small étale site.
* `AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_associatedModule_of_isQuasicoherent`: the
  associated module of a quasi-coherent module is quasi-coherent.

## References

* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The inclusion of the small Zariski site of `S` into the small étale site preserves finite
limits. -/
instance preservesFiniteLimits_opensToSmallEtale :
    PreservesFiniteLimits (opensToSmallEtale B S hS) :=
  preservesFiniteLimits_of_flat _

/-- The inclusion of the small Zariski site of `S` into the small étale site preserves
`1`-hypercovers. -/
instance preservesOneHypercovers_opensToSmallEtale :
    (opensToSmallEtale B S hS).PreservesOneHypercovers.{u}
      (Opens.grothendieckTopology ↥S) (topology B S hS) :=
  Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_opensToSmallEtale B S hS)

/-- The open `⊤` of `S` is a final object of the small étale site of `S`. -/
noncomputable def isTerminalOpensObjTop : IsTerminal (opensObj B S hS ⊤) :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfRangeLe B S hS ⊤ (by simp))
    (fun Z _ ↦ Subsingleton.elim
      (h := subsingleton_hom_opensToSmallEtale B S hS Z ⊤) _ _)

/-- A Zariski covering of `S` covers the final object of the small étale site of `S`. -/
theorem coversTop_opensToSmallEtale {I : Type*} (V : I → S.Opens)
    (hV : (Opens.grothendieckTopology ↥S).CoversTop V) :
    (topology B S hS).CoversTop (fun i ↦ (opensToSmallEtale B S hS).obj (V i)) := by
  rw [(topology B S hS).coversTop_iff_of_isTerminal _ (isTerminalOpensObjTop B S hS)]
  refine (topology B S hS).superset_covering ?_
    ((coverPreserving_opensToSmallEtale B S hS).cover_preserve (hV ⊤))
  rintro Z f ⟨W, g, h, ⟨i, ⟨c⟩⟩, rfl⟩
  exact ⟨i, ⟨h ≫ (opensToSmallEtale B S hS).map c⟩⟩

/-- A Zariski covering of `S`, with its index type lifted to the universe of the objects of the
small étale site, covers the final object of the small étale site. -/
theorem coversTop_opensToSmallEtale_ulift {I : Type*} (V : I → S.Opens)
    (hV : (Opens.grothendieckTopology ↥S).CoversTop V) :
    (topology B S hS).CoversTop
      (fun i : ULift.{u + 1} I ↦ (opensToSmallEtale B S hS).obj (V i.down)) := by
  refine coversTop_opensToSmallEtale B S hS (fun i : ULift.{u + 1} I ↦ V i.down) (fun U ↦ ?_)
  refine (Opens.grothendieckTopology ↥S).superset_covering ?_ (hV U)
  rintro Z f ⟨i, hi⟩
  exact ⟨ULift.up i, hi⟩

/-- The small étale site of `S` has a final object. -/
instance hasTerminal_smallEtale : HasTerminal (SmallEtale B S hS) :=
  (isTerminalOpensObjTop B S hS).hasTerminal

/-- The small étale site of `S` has binary products. -/
instance hasBinaryProducts_smallEtale : HasBinaryProducts (SmallEtale B S hS) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks _

/-- There is at most one morphism from an object of the small étale site of `S` to the product of
two opens of `S`. -/
theorem subsingleton_hom_prodOpens (Z : SmallEtale B S hS) (V W : S.Opens)
    [HasBinaryProduct ((opensToSmallEtale B S hS).obj V)
      ((opensToSmallEtale B S hS).obj W)] :
    Subsingleton (Z ⟶ (opensToSmallEtale B S hS).obj V ⨯
      (opensToSmallEtale B S hS).obj W) :=
  ⟨fun _ _ ↦ prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The two functors from the opens of `S` to the localization of the small étale site at an open
`V` are isomorphic: the intersection with `V`, and the product with `V` in the small étale site. -/
noncomputable def opensStarIso (V : S.Opens) :
    Over.star V ⋙ Over.post (opensToSmallEtale B S hS) ≅
      opensToSmallEtale B S hS ⋙ Over.star ((opensToSmallEtale B S hS).obj V) :=
  have hp : ∀ W : S.Opens, IsIso (prodComparison (opensToSmallEtale B S hS) V W) :=
    fun _ ↦ inferInstance
  NatIso.ofComponents
    (fun W ↦ Over.isoMk (@asIso _ _ _ _ _ (hp W))
      (Subsingleton.elim (h := subsingleton_hom_opensToSmallEtale B S hS _ V) _ _))
    (fun {_ Y} _ ↦ Over.OverMorphism.ext
      (Subsingleton.elim (h := subsingleton_hom_prodOpens B S hS _ V Y) _ _))

/-- The isomorphism `opensStarIso` is the comparison morphism of products for the inclusion of
the opens. -/
theorem opensStarIso_hom_app_left (V W : S.Opens) :
    ((opensStarIso B S hS V).hom.app W).left
      = prodComparison (opensToSmallEtale B S hS) V W := rfl

/-! ### The localization at an open -/

/-- Abelian presheaves on a localization of the small étale site of `S` have a left exact
sheafification. -/
instance hasSheafify_smallEtaleOver (X : SmallEtale B S hS) :
    HasSheafify ((topology B S hS).over X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The weak equivalences of abelian presheaves on a localization of the small étale site of `S`
are the locally bijective morphisms. -/
instance wEqualsLocallyBijective_smallEtaleOver (X : SmallEtale B S hS) :
    ((topology B S hS).over X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The intersection with an open `V` of `S`, followed by the inclusion into the localization of
the small étale site at `V`, is continuous. -/
instance isContinuous_starPost (V : S.Opens) :
    (Over.star V ⋙ Over.post (opensToSmallEtale B S hS)).IsContinuous
      (Opens.grothendieckTopology ↥S)
      ((topology B S hS).over ((opensToSmallEtale B S hS).obj V)) :=
  Functor.isContinuous_comp _ _ _ ((Opens.grothendieckTopology ↥S).over V) _

/-- The inclusion of the opens into the small étale site, followed by the product with an open
`V`, is continuous. -/
instance isContinuous_opensToSmallEtaleStar (V : S.Opens) :
    (opensToSmallEtale B S hS ⋙ Over.star ((opensToSmallEtale B S hS).obj V)).IsContinuous
      (Opens.grothendieckTopology ↥S)
      ((topology B S hS).over ((opensToSmallEtale B S hS).obj V)) :=
  Functor.isContinuous_comp _ _ _ (topology B S hS) _

/-- The comparison of structure sheaves for the localization at an open `V` of `S` of the
morphism of ringed sites `S_étale ⟶ S_Zar`. -/
noncomputable abbrev sliceStructureMap (V : S.Opens) :
    (S.ringCatSheaf).over V ⟶
      ((Over.post (opensToSmallEtale B S hS)).sheafPushforwardContinuous RingCat.{u}
        ((Opens.grothendieckTopology ↥S).over V)
        ((topology B S hS).over ((opensToSmallEtale B S hS).obj V))).obj
        ((structureSheaf B S hS).over ((opensToSmallEtale B S hS).obj V)) :=
  SheafOfModules.overComparison (structureMap B S hS) V

/-- The pushforward of presheaves of modules along the localized comparison has a left adjoint. -/
instance presheafPushforward_sliceStructureMap_isRightAdjoint (V : S.Opens) :
    (PresheafOfModules.pushforward.{u} (sliceStructureMap B S hS V).hom).IsRightAdjoint :=
  DCAG.ModulePullback.isRightAdjoint_pushforward _

/-- The pushforward of sheaves of modules along the localized comparison has a left adjoint. -/
instance sheafPushforward_sliceStructureMap_isRightAdjoint (V : S.Opens) :
    (SheafOfModules.pushforward.{u} (sliceStructureMap B S hS V)).IsRightAdjoint :=
  (SheafOfModules.PullbackConstruction.adjunction.{u} (sliceStructureMap B S hS V)).isRightAdjoint

/-! ### The associated module over an open -/

/-- The associated module of the restriction of an `𝒪_S`-module to an open `V` is the restriction
of its associated module to the localization at `V`, as an isomorphism of functors. -/
noncomputable def associatedModuleOverIso (V : S.Opens) :
    SheafOfModules.overFunctor.{u} S.ringCatSheaf V ⋙
        SheafOfModules.pullback.{u} (sliceStructureMap B S hS V) ≅
      SheafOfModules.pullback.{u} (structureMap B S hS) ⋙
        SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
          ((opensToSmallEtale B S hS).obj V) :=
  SheafOfModules.overFunctorPullbackIso.{u} (structureMap B S hS) V
    (opensStarIso B S hS V) (opensStarIso_hom_app_left B S hS V)

/-- The isomorphism `associatedModuleOverIso` at an `𝒪_S`-module. -/
noncomputable def associatedModuleOverObjIso (V : S.Opens) (𝓕 : S.Modules) :
    (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)).obj
        (SheafOfModules.over.{u} (R := S.ringCatSheaf) 𝓕 V) ≅
      ((associatedModule B S hS).obj 𝓕).over ((opensToSmallEtale B S hS).obj V) :=
  (associatedModuleOverIso B S hS V).app 𝓕

/-- The presentation of the associated module `𝓕^a` over an open `V` of `S` given by a
presentation of `𝓕` over `V`. -/
noncomputable def presentationAssociatedModuleOver (V : S.Opens) {𝓕 : S.Modules}
    (P : (SheafOfModules.over.{u} (R := S.ringCatSheaf) 𝓕 V).Presentation) :
    (((associatedModule B S hS).obj 𝓕).over
      ((opensToSmallEtale B S hS).obj V)).Presentation :=
  (P.map (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V))
      (asIso (SheafOfModules.pullbackObjUnitToUnit.{u} (sliceStructureMap B S hS V))).symm).ofIsIso
    (associatedModuleOverObjIso B S hS V 𝓕).hom

/-- A Zariski covering of `S` with a presentation of `𝓕` on each member gives a covering of the
small étale site with a presentation of `𝓕^a` on each member. -/
noncomputable def quasicoherentDataAssociatedModule {𝓕 : S.Modules}
    (q : SheafOfModules.QuasicoherentData.{u} (R := S.ringCatSheaf) 𝓕) :
    SheafOfModules.QuasicoherentData.{u + 1} ((associatedModule B S hS).obj 𝓕) where
  I := ULift.{u + 1} q.I
  X i := (opensToSmallEtale B S hS).obj (q.X i.down)
  coversTop := coversTop_opensToSmallEtale_ulift B S hS q.X q.coversTop
  presentation i :=
    presentationAssociatedModuleOver B S hS (q.X i.down) (q.presentation i.down)

/-- The associated module on the small étale site of a quasi-coherent `𝒪_S`-module is
quasi-coherent. -/
@[stacks 03DV "part (2) at τ = étale"]
theorem isQuasicoherentOnSite_associatedModule_of_isQuasicoherent (𝓕 : S.Modules)
    (h : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) 𝓕) :
    ((associatedModule B S hS).obj 𝓕).IsQuasicoherentOnSite :=
  (quasicoherentDataAssociatedModule B S hS
    h.nonempty_quasicoherentData.some).isQuasicoherentOnSite

end SmallEtale

end AlgebraicGeometry

end

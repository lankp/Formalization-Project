/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleMorphismBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite
public import SchemeTheory.Descent.AssociatedModulePullback
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom

/-!
# The associated module on the small étale site commutes with pullback

Let `a : X ⟶ Y` be a morphism of schemes of a big étale site and `ε_a` the morphism of ringed sites
from the small étale site of `X` to that of `Y`. For an `𝒪_Y`-module `𝓕` there is a natural
isomorphism `(a^*𝓕)^a ≅ ε_a^*(𝓕^a)`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso`: the base change along `a` of an open `V` of
  `Y` is the open `a⁻¹(V)` of `X`, in the small étale site of `X`.
* `AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing`: the structure map of `ε_a` as a
  morphism of sheaves of rings.
* `AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso`: the isomorphism
  `(a^*𝓕)^a ≅ ε_a^*(𝓕^a)`, natural in `𝓕`.

## Main results

* `AlgebraicGeometry.SmallEtale.structureMap_comp_baseChangeOpensIso`: the two composite maps of
  structure sheaves from the small Zariski site of `Y` to the small étale site of `X` agree.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (a : X ⟶ Y)

/-- The morphism of schemes underlying a morphism of the big étale site. -/
abbrev schemeHom : X.obj ⟶ Y.obj := B.inclusion.map a

/-! ### The base change of an open of the target -/

section Opens

variable (V : Y.obj.Opens)

/-- The open immersion of an open `V` of `Y`, as a morphism of the big étale site. -/
abbrev opensSchemeι :
    B.obj (V : Scheme.{u}) (BigEtaleOver.contains_opens B Y.property V) ⟶ Y :=
  ObjectProperty.homMk V.ι

/-- The preimage of an open `V` of `Y` along `a`, as an object of the big étale site. -/
abbrev preimageSchemeObj : B.Scheme :=
  B.obj ((schemeHom B a ⁻¹ᵁ V : X.obj.Opens) : Scheme.{u})
    (BigEtaleOver.contains_opens B X.property (schemeHom B a ⁻¹ᵁ V))

/-- The fibre product of an open `V` of `Y` with `X` is the open `a⁻¹(V)`, in the category of
schemes. -/
def openPullbackSchemeIso :
    B.inclusion.obj (preimageSchemeObj B a V) ≅
      B.inclusion.obj (pullback (opensSchemeι B V) a) :=
  (isPullback_morphismRestrict (schemeHom B a) V).isoPullback ≪≫
    (PreservesPullback.iso B.inclusion (opensSchemeι B V) a).symm

/-- The fibre product of an open `V` of `Y` with `X` is the open `a⁻¹(V)`, in the big étale site. -/
def openPullbackIso :
    preimageSchemeObj B a V ≅ pullback (opensSchemeι B V) a :=
  B.inclusion.preimageIso (openPullbackSchemeIso B a V)

/-- The morphism of schemes underlying `openPullbackIso`. -/
theorem inclusion_map_openPullbackIso_hom :
    B.inclusion.map (openPullbackIso B a V).hom =
      (isPullback_morphismRestrict (schemeHom B a) V).isoPullback.hom ≫
        (PreservesPullback.iso B.inclusion (opensSchemeι B V) a).inv :=
  B.inclusion.map_preimage _

/-- The isomorphism `openPullbackIso` followed by the projection to `X` is the inclusion of
`a⁻¹(V)`. -/
theorem openPullbackIso_hom_snd :
    (openPullbackIso B a V).hom ≫ pullback.snd (opensSchemeι B V) a =
      ObjectProperty.homMk (schemeHom B a ⁻¹ᵁ V).ι := by
  apply B.inclusion.map_injective
  rw [Functor.map_comp, inclusion_map_openPullbackIso_hom, Category.assoc,
    PreservesPullback.iso_inv_snd]
  exact (isPullback_morphismRestrict (schemeHom B a) V).isoPullback_hom_snd

/-- The isomorphism `openPullbackIso` followed by the projection to `V` is the restriction of `a`
to `V`. -/
theorem openPullbackIso_hom_fst :
    B.inclusion.map (openPullbackIso B a V).hom ≫
        B.inclusion.map (pullback.fst (opensSchemeι B V) a) =
      schemeHom B a ∣_ V := by
  rw [inclusion_map_openPullbackIso_hom, Category.assoc, PreservesPullback.iso_inv_fst]
  exact (isPullback_morphismRestrict (schemeHom B a) V).isoPullback_hom_fst

/-- The base change along `a` of an open `V` of `Y` is the open `a⁻¹(V)` of `X`, as objects of
the small étale site of `X`. -/
def baseChangeOpensObjIso :
    opensObj B X.obj X.property (schemeHom B a ⁻¹ᵁ V) ≅
      (smallEtaleBaseChange B a).obj (opensObj B Y.obj Y.property V) :=
  ObjectProperty.isoMk _ (Over.isoMk (openPullbackIso B a V) (openPullbackIso_hom_snd B a V))

/-- The isomorphism `baseChangeOpensObjIso` followed by the projection to `V` is the restriction
of `a` to `V`. -/
theorem inclusion_map_baseChangeOpensObjIso_hom_fst :
    B.inclusion.map (baseChangeOpensObjIso B a V).hom.hom.left ≫
        B.inclusion.map (pullback.fst (opensSchemeι B V) a) =
      schemeHom B a ∣_ V :=
  openPullbackIso_hom_fst B a V

/-- The open immersion of an open of `Y` is a monomorphism in the big étale site. -/
instance mono_opensSchemeι : Mono (opensSchemeι B V) :=
  B.inclusion.mono_of_mono_map (show Mono V.ι from inferInstance)

/-- The structure morphism of the base change of an open of `Y` is a monomorphism. -/
instance mono_baseChangeOpens_hom :
    Mono ((smallEtaleBaseChange B a).obj
      ((opensToSmallEtale B Y.obj Y.property).obj V)).obj.hom :=
  inferInstanceAs (Mono (pullback.snd (opensSchemeι B V) a))

/-- There is at most one morphism from an object of the small étale site of `X` to the base
change of an open of `Y`. -/
instance subsingleton_hom_baseChangeOpens (Z : SmallEtale B X.obj X.property) :
    Subsingleton (Z ⟶ (smallEtaleBaseChange B a).obj
      ((opensToSmallEtale B Y.obj Y.property).obj V)) := by
  refine ⟨fun f g ↦ ?_⟩
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  rw [← cancel_mono ((smallEtaleBaseChange B a).obj
    ((opensToSmallEtale B Y.obj Y.property).obj V)).obj.hom, Over.w, Over.w]

end Opens

/-- The preimage of the opens of `Y`, as objects of the small étale site of `X`, is their base
change along `a`, as functors. -/
def baseChangeOpensIso :
    Opens.map (schemeHom B a).base ⋙ opensToSmallEtale B X.obj X.property ≅
      opensToSmallEtale B Y.obj Y.property ⋙ smallEtaleBaseChange B a :=
  NatIso.ofComponents (fun V ↦ baseChangeOpensObjIso B a V)
    fun {_ W} _ ↦ (subsingleton_hom_baseChangeOpens B a W _).allEq _ _

/-- The components of `baseChangeOpensIso`. -/
@[simp]
theorem baseChangeOpensIso_hom_app (V : Y.obj.Opens) :
    (baseChangeOpensIso B a).hom.app V = (baseChangeOpensObjIso B a V).hom :=
  rfl

/-- The preimage functor `V ↦ a⁻¹(V)` of the small Zariski sites is continuous. -/
instance isContinuous_opensMap :
    (Opens.map (schemeHom B a).base).IsContinuous
      (Opens.grothendieckTopology ↥Y.obj) (Opens.grothendieckTopology ↥X.obj) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map _)
    (coverPreserving_opens_map _)

/-- The functor from the opens of `Y` to the small étale site of `X` given by the preimages is
continuous. -/
instance isContinuous_opensMap_comp_opensToSmallEtale :
    (Opens.map (schemeHom B a).base ⋙
        opensToSmallEtale B X.obj X.property).IsContinuous
      (Opens.grothendieckTopology ↥Y.obj) (topology B X.obj X.property) :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ _ _ (isContinuous_opensMap B a)
    (isContinuous_opensToSmallEtale B X.obj X.property)

/-- The functor from the opens of `Y` to the small étale site of `X` given by the base changes is
continuous. -/
instance isContinuous_opensToSmallEtale_comp_baseChange :
    (opensToSmallEtale B Y.obj Y.property ⋙ smallEtaleBaseChange B a).IsContinuous
      (Opens.grothendieckTopology ↥Y.obj) (topology B X.obj X.property) :=
  Functor.isContinuous_comp _ _ _ (topology B Y.obj Y.property) _

/-- The structure map of `ε_a` as a morphism of sheaves of rings. At an étale `W ⟶ Y` it is the
pullback of functions along the projection `X ×_Y W ⟶ W`. -/
def smallEtaleStructureMapRing :
    structureSheaf B Y.obj Y.property ⟶
      ((smallEtaleBaseChange B a).sheafPushforwardContinuous RingCat.{u}
          (topology B Y.obj Y.property) (topology B X.obj X.property)).obj
        (structureSheaf B X.obj X.property) :=
  ObjectProperty.homMk (Functor.whiskerRight (smallEtaleRingedSiteHom B a).fsharp.hom
    (forget₂ CommRingCat.{u} RingCat.{u}))

/-- The structure map of `ε_a` is the pullback of functions along the projection. -/
@[simp]
theorem smallEtaleStructureMapRing_hom_app (W : SmallEtale B Y.obj Y.property) :
    (smallEtaleStructureMapRing B a).hom.app (Opposite.op W) =
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (Scheme.Γ.map (Opposite.op (B.inclusion.map (pullback.fst W.obj.hom a)))) :=
  rfl

/-- The morphism `a⁻¹(V) ⟶ V` given by the isomorphism `baseChangeOpensObjIso`, followed by the
inclusion of `V`, is the restriction of `a`. -/
theorem baseChangeOpensObjIso_hom_fst_comp_ι (V : Y.obj.Opens) :
    (B.inclusion.map (baseChangeOpensObjIso B a V).hom.hom.left ≫
        B.inclusion.map (pullback.fst (opensSchemeι B V) a)) ≫ V.ι =
      (schemeHom B a ⁻¹ᵁ V).ι ≫ schemeHom B a := by
  rw [inclusion_map_baseChangeOpensObjIso_hom_fst, morphismRestrict_ι]

/-- The pullback of a section of `𝒪_Y` over `V` to the base change of `V`, read on `a⁻¹(V)`, is
its pullback along `a`. -/
theorem topIso_inv_appTop_baseChangeOpens (V : Y.obj.Opens) :
    (V.topIso).inv ≫ (B.inclusion.map (baseChangeOpensObjIso B a V).hom.hom.left ≫
        B.inclusion.map (pullback.fst (opensSchemeι B V) a)).appTop =
      (schemeHom B a).app V ≫ ((schemeHom B a) ⁻¹ᵁ V).topIso.inv :=
  Scheme.Opens.topIso_inv_appTop_of_comp (schemeHom B a) V _
    (baseChangeOpensObjIso_hom_fst_comp_ι B a V)

/-- The two composite maps of structure sheaves from the small Zariski site of `Y` to the small
étale site of `X` agree under `baseChangeOpensIso`. -/
theorem structureMap_comp_baseChangeOpensIso :
    SheafOfModules.comparisonComp (structureMap B Y.obj Y.property)
          (smallEtaleStructureMapRing B a) ≫
        (Functor.sheafPushforwardContinuousNatTrans (baseChangeOpensIso B a).hom RingCat.{u}
          (Opens.grothendieckTopology ↥Y.obj) (topology B X.obj X.property)).app
          (structureSheaf B X.obj X.property) =
      SheafOfModules.comparisonComp (schemeHom B a).toRingCatSheafHom
        (structureMap B X.obj X.property) := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun V ↦ ?_)
  exact congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
    (topIso_inv_appTop_baseChangeOpens B a V.unop)

/-! ### Base change of the associated module -/

/-- The pushforward of sheaves of modules along `ε_a` has a left adjoint. -/
instance pushforward_smallEtaleStructureMapRing_isRightAdjoint :
    (SheafOfModules.pushforward.{u} (smallEtaleStructureMapRing B a)).IsRightAdjoint :=
  SheafOfModules.pushforward_isRightAdjoint_of_essentiallySmall.{u} _

/-- The pushforward of sheaves of modules along `a` has a left adjoint. -/
instance pushforward_toRingCatSheafHom_isRightAdjoint :
    (SheafOfModules.pushforward.{u} (schemeHom B a).toRingCatSheafHom).IsRightAdjoint :=
  inferInstanceAs (Scheme.Modules.pushforward (schemeHom B a)).IsRightAdjoint

/-- The associated module of the pullback `a^*𝓕` is the pullback `ε_a^*(𝓕^a)` of the associated
module, naturally in the `𝒪_Y`-module `𝓕`. -/
@[stacks 03LC "(1), small étale sites", stacks 03FH "(2), small étale sites"]
def associatedModuleBaseChangeIso :
    Scheme.Modules.pullback (schemeHom B a) ⋙ associatedModule B X.obj X.property ≅
      associatedModule B Y.obj Y.property ⋙
        SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a) :=
  SheafOfModules.pullbackSquareIso.{u} (schemeHom B a).toRingCatSheafHom
    (structureMap B X.obj X.property) (structureMap B Y.obj Y.property)
    (smallEtaleStructureMapRing B a) (baseChangeOpensIso B a)
    (structureMap_comp_baseChangeOpensIso B a)

/-- The isomorphism `associatedModuleBaseChangeIso` at an `𝒪_Y`-module. -/
def associatedModuleObjBaseChangeIso (𝓕 : Y.obj.Modules) :
    (associatedModule B X.obj X.property).obj
        ((Scheme.Modules.pullback (schemeHom B a)).obj 𝓕) ≅
      (SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).obj
        ((associatedModule B Y.obj Y.property).obj 𝓕) :=
  (associatedModuleBaseChangeIso B a).app 𝓕

end AlgebraicGeometry.SmallEtale

end

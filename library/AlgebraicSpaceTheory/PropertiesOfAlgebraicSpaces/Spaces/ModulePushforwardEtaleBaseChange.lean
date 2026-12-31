/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePushforwardChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompCocontinuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction

/-!
# Étale base change for the direct image of modules

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackModuleRestrictScalarsHom`: the identity of the sections, from
  the transport of the restriction of scalars of `M` to the restriction of scalars of its transport.
* `DCAG.Sheaves.ToposPullback.pullbackModuleRestrictScalarsHomInv`: the inverse of
  `pullbackModuleRestrictScalarsHom`.
* `DCAG.Sheaves.ToposPullback.pullbackModuleRestrictScalarsObjIso`: restriction of scalars commutes
  with the transport of modules, on sections.
* `DCAG.Sheaves.ToposPullback.pullbackModuleRestrictScalarsSheafIso`: restriction of scalars
  commutes with the transport of modules, on a sheaf of modules.
* `DCAG.Sheaves.ToposPullback.pullbackModuleFunctorRestrictScalarsIso`: restriction of scalars
  commutes with the transport of modules.
* `AlgebraicGeometry.Space.smallEtaleSetRestriction`: the restriction of sheaves of sets along an
  étale morphism, on the small étale sites.
* `AlgebraicGeometry.Space.spacesEtaleSetRestriction`: the restriction of sheaves of sets along an
  étale morphism, on the sites of étale spaces.
* `AlgebraicGeometry.Space.spacesSetBaseChange`: the direct image of sheaves of sets on the sites of
  étale spaces.
* `AlgebraicGeometry.Space.smallEtaleSetRestrictionConjIso`: the restriction on the small étale
  sites is that on étale spaces, conjugated by the equivalences of the two sites.
* `AlgebraicGeometry.Space.spacesSetPushforwardBaseChangeIso`: Étale base change for direct images
  of sheaves of sets on étale spaces.
* `AlgebraicGeometry.Space.smallEtaleSetPushforwardBaseChangeIso`: Étale base change for direct
  images of sheaves of sets on the small étale sites.
* `AlgebraicGeometry.Space.smallEtaleRingRestriction`: the restriction of sheaves of rings along an
  étale morphism.
* `AlgebraicGeometry.Space.etaleRestrictionRingSheaf`: the restriction of `𝒪_V` along an étale
  morphism `U ⟶ V`, as the transport along the restriction of sheaves of sets.
* `AlgebraicGeometry.Space.etaleStructureRingIso`: the restriction of `𝒪_V` along an étale morphism
  `U ⟶ V` is `𝒪_U`.
* `AlgebraicGeometry.Space.baseChangeIteratedRingSheaf`: the direct image along `f'` of the
  restriction of `𝒪_X` to `X'`.
* `AlgebraicGeometry.Space.baseChangeLeftRingSheaf`: the transport of `𝒪_X` along the restriction to
  `X'` followed by the direct image of `f'`.
* `AlgebraicGeometry.Space.baseChangeRightRingSheaf`: the transport of `𝒪_X` along the direct image
  of `f` followed by the restriction to `Y'`.
* `AlgebraicGeometry.Space.baseChangeLeftTransport`: the transport of `𝒪_X`-modules along the
  restriction to `X'` followed by the direct image of `f'`.
* `AlgebraicGeometry.Space.baseChangeRightTransport`: the transport of `𝒪_X`-modules along the
  direct image of `f` followed by the restriction to `Y'`.
* `AlgebraicGeometry.Space.etaleBaseChangeRingComparison`: the isomorphism of the direct image of
  `𝒪_X|_{X'}` with `f'_*𝒪_{X'}`.
* `AlgebraicGeometry.Space.etaleBaseChangeRingCompIso`: the transport of `𝒪_X` in two steps is that
  along the composition.
* `AlgebraicGeometry.Space.baseChangeStructureSharp`: the homomorphism `𝒪_{Y'} ⟶ f'_*𝒪_{X'}`, with
  values in `baseChangeLeftRingSheaf`.
* `AlgebraicGeometry.Space.baseChangeRingMap`: the homomorphism of the transports of `𝒪_X` along the
  two sides of base change.
* `AlgebraicGeometry.Space.modulePushforwardEtaleBaseChangeLeftIso`: the restriction of modules to
  `X'` followed by the direct image of `f'` is `baseChangeLeftTransport` with restricted scalars.
* `AlgebraicGeometry.Space.modulePushforwardEtaleBaseChangeIsoOfStructureSharp`: Étale base change
  for the direct image of modules, if the homomorphisms of structure sheaves are compatible with
  base change.

## Main results

* `AlgebraicGeometry.Space.spacesEtaleSetRestriction_comp_comparisonRestriction`: the restrictions
  along an étale morphism agree on charts and on étale spaces.
* `AlgebraicGeometry.Space.modulePushforward_comp_etaleModulePullback_eq`: the direct image of
  modules followed by the restriction to `Y'` is `baseChangeRightTransport` with restricted scalars.
* `AlgebraicGeometry.Space.etaleModulePullback_additive`: the restriction of modules along an étale
  morphism is additive.
* `AlgebraicGeometry.Space.preservesFiniteLimits_etaleModulePullback`: the restriction of modules
  along an étale morphism preserves finite limits.
* `AlgebraicGeometry.Space.preservesFiniteColimits_etaleModulePullback`: the restriction of modules
  along an étale morphism preserves finite colimits.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback

universe u m

/-! ### Restriction of scalars and the transport of modules -/

namespace DCAG.Sheaves.ToposPullback

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [Limits.PreservesFiniteProducts Φ]
  {O O' : Sheaf K RingCat.{ww'}}

/-- The identity of the sections, from the transport of the restriction of scalars of `M` to the
restriction of scalars of its transport. -/
noncomputable def pullbackModuleRestrictScalarsHom (a : O ⟶ O')
    (M : SheafOfModules.{ww'} O') (X : Cᵒᵖ) :
    (pullbackModuleObj J Φ O ((SheafOfModules.restrictScalars a).obj M)).val.obj X ⟶
      ((SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ a)).obj
        (pullbackModuleObj J Φ O' M)).val.obj X :=
  letI : Module ((pullbackRingSheaf J Φ O).obj.obj X)
      ((pullbackModuleAb J Φ O ((SheafOfModules.restrictScalars a).obj M)).obj X) :=
    Sheaf.moduleObjModule O ((SheafOfModules.restrictScalars a).obj M)
      (Φ ⋙ Sheaf.sectionsFunctor J X)
  ModuleCat.ofHom
    (X := ModuleCat.of ((pullbackRingSheaf J Φ O).obj.obj X)
      ((pullbackModuleAb J Φ O ((SheafOfModules.restrictScalars a).obj M)).obj X))
    (Y := (ModuleCat.restrictScalars ((pullbackRingSheafMap J Φ a).hom.app X).hom).obj
      ((pullbackModuleObj J Φ O' M).val.obj X))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦
        DCAG.Sheaves.RingedToposModules.moduleSMulObj_restrictScalars a M
          (Φ ⋙ Sheaf.sectionsFunctor J X) r x }

/-- The inverse of `pullbackModuleRestrictScalarsHom`. -/
noncomputable def pullbackModuleRestrictScalarsHomInv (a : O ⟶ O')
    (M : SheafOfModules.{ww'} O') (X : Cᵒᵖ) :
    ((SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ a)).obj
        (pullbackModuleObj J Φ O' M)).val.obj X ⟶
      (pullbackModuleObj J Φ O ((SheafOfModules.restrictScalars a).obj M)).val.obj X :=
  letI : Module ((pullbackRingSheaf J Φ O).obj.obj X)
      ((pullbackModuleAb J Φ O ((SheafOfModules.restrictScalars a).obj M)).obj X) :=
    Sheaf.moduleObjModule O ((SheafOfModules.restrictScalars a).obj M)
      (Φ ⋙ Sheaf.sectionsFunctor J X)
  ModuleCat.ofHom
    (Y := ModuleCat.of ((pullbackRingSheaf J Φ O).obj.obj X)
      ((pullbackModuleAb J Φ O ((SheafOfModules.restrictScalars a).obj M)).obj X))
    (X := (ModuleCat.restrictScalars ((pullbackRingSheafMap J Φ a).hom.app X).hom).obj
      ((pullbackModuleObj J Φ O' M).val.obj X))
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦
        (DCAG.Sheaves.RingedToposModules.moduleSMulObj_restrictScalars a M
          (Φ ⋙ Sheaf.sectionsFunctor J X) r x).symm }

/-- Restriction of scalars commutes with the transport of modules, on sections. -/
noncomputable def pullbackModuleRestrictScalarsObjIso (a : O ⟶ O')
    (M : SheafOfModules.{ww'} O') (X : Cᵒᵖ) :
    (pullbackModuleObj J Φ O ((SheafOfModules.restrictScalars a).obj M)).val.obj X ≅
      ((SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ a)).obj
        (pullbackModuleObj J Φ O' M)).val.obj X where
  hom := pullbackModuleRestrictScalarsHom J Φ a M X
  inv := pullbackModuleRestrictScalarsHomInv J Φ a M X
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Restriction of scalars commutes with the transport of modules, on a sheaf of modules. -/
noncomputable def pullbackModuleRestrictScalarsSheafIso (a : O ⟶ O')
    (M : SheafOfModules.{ww'} O') :
    pullbackModuleObj J Φ O ((SheafOfModules.restrictScalars a).obj M) ≅
      (SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ a)).obj
        (pullbackModuleObj J Φ O' M) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (pullbackModuleRestrictScalarsObjIso J Φ a M) (fun _ _ _ ↦ rfl))

/-- Restriction of scalars commutes with the transport of modules. -/
noncomputable def pullbackModuleFunctorRestrictScalarsIso (a : O ⟶ O') :
    SheafOfModules.restrictScalars a ⋙ pullbackModuleFunctor J Φ O ≅
      pullbackModuleFunctor J Φ O' ⋙
        SheafOfModules.restrictScalars (pullbackRingSheafMap J Φ a) :=
  NatIso.ofComponents (pullbackModuleRestrictScalarsSheafIso J Φ a) (fun _ ↦ rfl)

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-! ### Restriction functors at the universe of the structure rings -/

/-- The restriction of sheaves of sets along an étale morphism, on the small étale sites. -/
noncomputable abbrev smallEtaleSetRestriction {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    Sheaf (SmallEtale.topology B S hS V.1) (Type u) ⥤
      Sheaf (SmallEtale.topology B S hS U.1) (Type u) :=
  (smallEtalePostcomp B S hS h hh).sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B S hS U.1) (SmallEtale.topology B S hS V.1)

/-- The restriction of sheaves of sets along an étale morphism, on the sites of étale spaces. -/
noncomputable abbrev spacesEtaleSetRestriction {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    Sheaf (SpacesEtale.topology B S hS V) (Type u) ⥤
      Sheaf (SpacesEtale.topology B S hS U) (Type u) :=
  (spacesEtalePostcomp B S hS h hh).sheafPushforwardContinuous (Type u)
    (SpacesEtale.topology B S hS U) (SpacesEtale.topology B S hS V)

/-- The direct image of sheaves of sets on the sites of étale spaces. -/
noncomputable abbrev spacesSetBaseChange {U V : AlgebraicSpaces B S hS} (h : U ⟶ V) :
    Sheaf (SpacesEtale.topology B S hS U) (Type u) ⥤
      Sheaf (SpacesEtale.topology B S hS V) (Type u) :=
  (spacesBaseChange B S hS h).functor.sheafPushforwardContinuous (Type u)
    (SpacesEtale.topology B S hS V) (SpacesEtale.topology B S hS U)

/-- The restrictions along an étale morphism agree on charts and on étale spaces. -/
theorem spacesEtaleSetRestriction_comp_comparisonRestriction
    {U V : AlgebraicSpaces B S hS} (h : U ⟶ V) (hh : IsEtale B S hS h.hom) :
    spacesEtaleSetRestriction B S hS h hh ⋙ smallEtaleComparisonRestriction B S hS U =
      smallEtaleComparisonRestriction B S hS V ⋙ smallEtaleSetRestriction B S hS h hh :=
  rfl

/-- The restriction on the small étale sites is that on étale spaces, conjugated by the equivalences
of the two sites. -/
noncomputable def smallEtaleSetRestrictionConjIso {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    smallEtaleSetRestriction B S hS h hh ≅
      (smallEtaleComparisonRestriction B S hS V).asEquivalence.inverse ⋙
        spacesEtaleSetRestriction B S hS h hh ⋙ smallEtaleComparisonRestriction B S hS U :=
  let e : Sheaf (SpacesEtale.topology B S hS V) (Type u) ≌
      Sheaf (SmallEtale.topology B S hS V.1) (Type u) :=
    (smallEtaleComparisonRestriction B S hS V).asEquivalence
  let b₁ : smallEtaleSetRestriction B S hS h hh ≅
      𝟭 (Sheaf (SmallEtale.topology B S hS V.1) (Type u)) ⋙
        smallEtaleSetRestriction B S hS h hh :=
    (Functor.leftUnitor (smallEtaleSetRestriction B S hS h hh)).symm
  let b₂ : 𝟭 (Sheaf (SmallEtale.topology B S hS V.1) (Type u)) ⋙
        smallEtaleSetRestriction B S hS h hh ≅
      (e.inverse ⋙ e.functor) ⋙ smallEtaleSetRestriction B S hS h hh :=
    Functor.isoWhiskerRight e.counitIso.symm (smallEtaleSetRestriction B S hS h hh)
  let b₃ : (e.inverse ⋙ e.functor) ⋙ smallEtaleSetRestriction B S hS h hh ≅
      e.inverse ⋙ (e.functor ⋙ smallEtaleSetRestriction B S hS h hh) :=
    Functor.associator e.inverse e.functor (smallEtaleSetRestriction B S hS h hh)
  let b₄ : e.inverse ⋙ (smallEtaleComparisonRestriction B S hS V ⋙
        smallEtaleSetRestriction B S hS h hh) ≅
      e.inverse ⋙ (spacesEtaleSetRestriction B S hS h hh ⋙
        smallEtaleComparisonRestriction B S hS U) :=
    eqToIso (congrArg (fun F ↦ e.inverse ⋙ F)
      (spacesEtaleSetRestriction_comp_comparisonRestriction B S hS h hh).symm)
  b₁ ≪≫ b₂ ≪≫ b₃ ≪≫ b₄ ≪≫
    (Functor.associator e.inverse (spacesEtaleSetRestriction B S hS h hh)
      (smallEtaleComparisonRestriction B S hS U)).symm

/-! ### Base change on the spaces-étale sites, at the universe of the structure rings -/

/-- Étale base change for direct images of sheaves of sets on étale spaces. -/
noncomputable def spacesSetPushforwardBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    spacesEtaleSetRestriction B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
        spacesSetBaseChange B S hS f' ≅
      spacesSetBaseChange B S hS f ⋙ spacesEtaleSetRestriction B S hS g hg :=
  haveI := Functor.isContinuous_comp (spacesEtalePostcomp B S hS g hg)
    (spacesBaseChange B S hS f).functor (SpacesEtale.topology B S hS Y')
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  Functor.sheafPushforwardContinuousComp'
      (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg) (Type u)
      (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X')
      (SpacesEtale.topology B S hS X) ≪≫
    (Functor.sheafPushforwardContinuousComp (spacesEtalePostcomp B S hS g hg)
      (spacesBaseChange B S hS f).functor (Type u)
      (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y)
      (SpacesEtale.topology B S hS X)).symm

/-! ### Base change for the direct image of sheaves of sets on the small étale sites -/

/-- Étale base change for direct images of sheaves of sets on the small étale sites. -/
noncomputable def smallEtaleSetPushforwardBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    smallEtaleSetRestriction B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
        smallEtaleDirectImage B S hS f' ≅
      smallEtaleDirectImage B S hS f ⋙ smallEtaleSetRestriction B S hS g hg :=
  let hi := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  let eX := (smallEtaleComparisonRestriction B S hS X).asEquivalence
  let eX' := (smallEtaleComparisonRestriction B S hS X').asEquivalence
  let eY := (smallEtaleComparisonRestriction B S hS Y).asEquivalence
  let eY' := (smallEtaleComparisonRestriction B S hS Y').asEquivalence
  Functor.isoWhiskerRight (smallEtaleSetRestrictionConjIso B S hS i hi)
      (smallEtaleDirectImage B S hS f') ≪≫
    Equivalence.conjugateCompIso eX eX' eY' (spacesEtaleSetRestriction B S hS i hi)
      (spacesSetBaseChange B S hS f') ≪≫
    Functor.isoWhiskerLeft eX.inverse (Functor.isoWhiskerRight
      (spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg) eY'.functor) ≪≫
    (Equivalence.conjugateCompIso eX eY eY' (spacesSetBaseChange B S hS f)
      (spacesEtaleSetRestriction B S hS g hg)).symm ≪≫
    Functor.isoWhiskerLeft (smallEtaleDirectImage B S hS f)
      (smallEtaleSetRestrictionConjIso B S hS g hg).symm

/-! ### Modules: the two sides as transports along the composite -/

/-- The restriction of sheaves of rings along an étale morphism. -/
noncomputable abbrev smallEtaleRingRestriction {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    Sheaf (SmallEtale.topology B S hS V.1) RingCat.{u} ⥤
      Sheaf (SmallEtale.topology B S hS U.1) RingCat.{u} :=
  (smallEtalePostcomp B S hS h hh).sheafPushforwardContinuous RingCat.{u}
    (SmallEtale.topology B S hS U.1) (SmallEtale.topology B S hS V.1)

/-- The restriction of `𝒪_V` along an étale morphism `U ⟶ V`, as the transport along the restriction
of sheaves of sets. -/
noncomputable abbrev etaleRestrictionRingSheaf {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) : Sheaf (SmallEtale.topology B S hS U.1) RingCat.{u} :=
  pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS U.1)
    (smallEtaleSetRestriction B S hS h hh) (structureRingSheaf B S hS V)

/-- The restriction of `𝒪_V` along an étale morphism `U ⟶ V` is `𝒪_U`. -/
noncomputable abbrev etaleStructureRingIso {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    etaleRestrictionRingSheaf B S hS h hh ≅ structureRingSheaf B S hS U :=
  restrictionRingIso (SmallEtale.topology B S hS U.1) (SmallEtale.topology B S hS V.1)
    (smallEtalePostcomp B S hS h hh) (structureRingSheaf B S hS V)

/-- The direct image along `f'` of the restriction of `𝒪_X` to `X'`. -/
noncomputable abbrev baseChangeIteratedRingSheaf (hi : IsEtale B S hS i.hom) :
    Sheaf (SmallEtale.topology B S hS Y'.1) RingCat.{u} :=
  pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y'.1)
    (smallEtaleDirectImage B S hS f') (etaleRestrictionRingSheaf B S hS i hi)

/-- The transport of `𝒪_X` along the restriction to `X'` followed by the direct image of `f'`. -/
noncomputable abbrev baseChangeLeftRingSheaf (hi : IsEtale B S hS i.hom) :
    Sheaf (SmallEtale.topology B S hS Y'.1) RingCat.{u} :=
  pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y'.1)
    (smallEtaleSetRestriction B S hS i hi ⋙ smallEtaleDirectImage B S hS f')
    (structureRingSheaf B S hS X)

/-- The transport of `𝒪_X` along the direct image of `f` followed by the restriction to `Y'`. -/
noncomputable abbrev baseChangeRightRingSheaf (hg : IsEtale B S hS g.hom) :
    Sheaf (SmallEtale.topology B S hS Y'.1) RingCat.{u} :=
  pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y'.1)
    (smallEtaleDirectImage B S hS f ⋙ smallEtaleSetRestriction B S hS g hg)
    (structureRingSheaf B S hS X)

/-- The transport of `𝒪_X`-modules along the restriction to `X'` followed by the direct image of
`f'`. -/
noncomputable abbrev baseChangeLeftTransport (hi : IsEtale B S hS i.hom) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} (baseChangeLeftRingSheaf B S hS i f' hi) :=
  pullbackModuleFunctor (SmallEtale.topology B S hS Y'.1)
    (smallEtaleSetRestriction B S hS i hi ⋙ smallEtaleDirectImage B S hS f')
    (structureRingSheaf B S hS X)

/-- The transport of `𝒪_X`-modules along the direct image of `f` followed by the restriction to
`Y'`. -/
noncomputable abbrev baseChangeRightTransport (hg : IsEtale B S hS g.hom) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} (baseChangeRightRingSheaf B S hS f g hg) :=
  pullbackModuleFunctor (SmallEtale.topology B S hS Y'.1)
    (smallEtaleDirectImage B S hS f ⋙ smallEtaleSetRestriction B S hS g hg)
    (structureRingSheaf B S hS X)

/-- The direct image of modules followed by the restriction to `Y'` is `baseChangeRightTransport`
with restricted scalars. -/
theorem modulePushforward_comp_etaleModulePullback_eq (hg : IsEtale B S hS g.hom) :
    modulePushforward B S hS f ⋙ etaleModulePullback B S hS g hg =
      baseChangeRightTransport B S hS f g hg ⋙
        SheafOfModules.restrictScalars.{u}
          ((smallEtaleRingRestriction B S hS g hg).map (structureSharp B S hS f)) :=
  rfl

/-- The isomorphism of the direct image of `𝒪_X|_{X'}` with `f'_*𝒪_{X'}`. -/
noncomputable abbrev etaleBaseChangeRingComparison (hi : IsEtale B S hS i.hom) :
    baseChangeIteratedRingSheaf B S hS i f' hi ≅ structureRingSheafDirectImage B S hS f' :=
  (pullbackRingSheafFunctor (SmallEtale.topology B S hS Y'.1)
    (smallEtaleDirectImage B S hS f')).mapIso (etaleStructureRingIso B S hS i hi)

/-- The transport of `𝒪_X` in two steps is that along the composition. -/
noncomputable abbrev etaleBaseChangeRingCompIso (hi : IsEtale B S hS i.hom) :
    baseChangeIteratedRingSheaf B S hS i f' hi ≅ baseChangeLeftRingSheaf B S hS i f' hi :=
  pullbackRingSheafCompIso (SmallEtale.topology B S hS Y'.1)
    (SmallEtale.topology B S hS X'.1) (smallEtaleDirectImage B S hS f')
    (smallEtaleSetRestriction B S hS i hi) (structureRingSheaf B S hS X)

/-- The homomorphism `𝒪_{Y'} ⟶ f'_*𝒪_{X'}`, with values in `baseChangeLeftRingSheaf`. -/
noncomputable def baseChangeStructureSharp (hi : IsEtale B S hS i.hom) :
    structureRingSheaf B S hS Y' ⟶ baseChangeLeftRingSheaf B S hS i f' hi :=
  (structureSharp B S hS f' ≫ (etaleBaseChangeRingComparison B S hS i f' hi).inv) ≫
    (etaleBaseChangeRingCompIso B S hS i f' hi).hom

/-- The homomorphism of the transports of `𝒪_X` along the two sides of base change. -/
noncomputable def baseChangeRingMap (sq : IsPullback i f' f g) (hg : IsEtale B S hS g.hom) :
    baseChangeLeftRingSheaf B S hS i f'
        (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⟶
      baseChangeRightRingSheaf B S hS f g hg :=
  pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y'.1)
    (structureRingSheaf B S hS X)
    (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom

/-- The restriction of modules to `X'` followed by the direct image of `f'` is
`baseChangeLeftTransport`, over the direct image of the restriction of `𝒪_X`. -/
noncomputable def restrictionModulesDirectImageIso (hi : IsEtale B S hS i.hom) :
    restrictionModules (SmallEtale.topology B S hS X'.1) (SmallEtale.topology B S hS X.1)
        (smallEtalePostcomp B S hS i hi) (structureRingSheaf B S hS X) ⋙
      (pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y'.1)
          (smallEtaleDirectImage B S hS f') (structureRingSheaf B S hS X') ⋙
        SheafOfModules.restrictScalars (etaleBaseChangeRingComparison B S hS i f' hi).hom) ≅
      baseChangeLeftTransport B S hS i f' hi ⋙
        SheafOfModules.restrictScalars (etaleBaseChangeRingCompIso B S hS i f' hi).hom :=
  let r : etaleRestrictionRingSheaf B S hS i hi ⟶ structureRingSheaf B S hS X' :=
    (etaleStructureRingIso B S hS i hi).hom
  let M : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS X'.1 X'.2 :=
    restrictionModules (SmallEtale.topology B S hS X'.1) (SmallEtale.topology B S hS X.1)
      (smallEtalePostcomp B S hS i hi) (structureRingSheaf B S hS X)
  let P : Modules.{u, u} B S hS X'.1 X'.2 ⥤
      SheafOfModules.{u} (etaleRestrictionRingSheaf B S hS i hi) :=
    SheafOfModules.restrictScalars r
  let T : SheafOfModules.{u} (etaleRestrictionRingSheaf B S hS i hi) ⥤
      SheafOfModules.{u} (baseChangeIteratedRingSheaf B S hS i f' hi) :=
    pullbackModuleFunctor (SmallEtale.topology B S hS Y'.1) (smallEtaleDirectImage B S hS f')
      (etaleRestrictionRingSheaf B S hS i hi)
  Functor.isoWhiskerLeft M
      (pullbackModuleFunctorRestrictScalarsIso (SmallEtale.topology B S hS Y'.1)
        (smallEtaleDirectImage B S hS f') r).symm ≪≫
    (Functor.associator M P T).symm ≪≫
    Functor.isoWhiskerRight
      (restrictionModuleIso (SmallEtale.topology B S hS X'.1)
        (SmallEtale.topology B S hS X.1) (smallEtalePostcomp B S hS i hi)
        (structureRingSheaf B S hS X)).symm T ≪≫
    pullbackModuleCompIso (SmallEtale.topology B S hS Y'.1)
      (SmallEtale.topology B S hS X'.1) (smallEtaleDirectImage B S hS f')
      (smallEtaleSetRestriction B S hS i hi) (structureRingSheaf B S hS X)

/-- The restriction of modules to `X'` followed by the direct image of `f'` is
`baseChangeLeftTransport` with restricted scalars. -/
noncomputable def modulePushforwardEtaleBaseChangeLeftIso (hi : IsEtale B S hS i.hom) :
    etaleModulePullback B S hS i hi ⋙ modulePushforward B S hS f' ≅
      baseChangeLeftTransport B S hS i f' hi ⋙
        SheafOfModules.restrictScalars (baseChangeStructureSharp B S hS i f' hi) :=
  let b := etaleBaseChangeRingComparison B S hS i f' hi
  let b' := etaleBaseChangeRingCompIso B S hS i f' hi
  let c : structureRingSheaf B S hS Y' ⟶ baseChangeIteratedRingSheaf B S hS i f' hi :=
    structureSharp B S hS f' ≫ b.inv
  let M : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS X'.1 X'.2 :=
    restrictionModules (SmallEtale.topology B S hS X'.1) (SmallEtale.topology B S hS X.1)
      (smallEtalePostcomp B S hS i hi) (structureRingSheaf B S hS X)
  let T := pullbackModuleFunctor.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y'.1)
    (smallEtaleDirectImage B S hS f') (structureRingSheaf B S hS X')
  let P := baseChangeLeftTransport B S hS i f' hi
  let Rb := SheafOfModules.restrictScalars.{u} b.hom
  let Rb' := SheafOfModules.restrictScalars.{u} b'.hom
  let Rc := SheafOfModules.restrictScalars.{u} c
  let hc : c ≫ b.hom = structureSharp B S hS f' :=
    (Category.assoc _ _ _).trans ((congrArg (fun φ ↦ structureSharp B S hS f' ≫ φ)
      b.inv_hom_id).trans (Category.comp_id _))
  eqToIso (congrArg (fun F ↦ M ⋙ T ⋙ F)
      ((congrArg SheafOfModules.restrictScalars.{u} hc).symm.trans
        (SheafOfModules.restrictScalars_comp c b.hom).symm)) ≪≫
    Functor.isoWhiskerLeft M (Functor.associator T Rb Rc).symm ≪≫
    (Functor.associator M (T ⋙ Rb) Rc).symm ≪≫
    Functor.isoWhiskerRight (restrictionModulesDirectImageIso B S hS i f' hi) Rc ≪≫
    Functor.associator P Rb' Rc ≪≫
    eqToIso (congrArg (fun F ↦ P ⋙ F) (SheafOfModules.restrictScalars_comp c b'.hom))

/-! ### Étale base change for the direct image of modules -/

/-- The restriction of modules along an étale morphism is additive. -/
theorem etaleModulePullback_additive {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    (etaleModulePullback.{u, m} B S hS h hh).Additive where
  map_add := rfl

/-- Étale base change for the direct image of modules, if the homomorphisms of structure sheaves are
compatible with base change. -/
noncomputable def modulePushforwardEtaleBaseChangeIsoOfStructureSharp
    (sq : IsPullback i f' f g) (hg : IsEtale B S hS g.hom)
    (hsharp : baseChangeStructureSharp B S hS i f'
            (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ≫
          baseChangeRingMap B S hS i f' f g sq hg =
        (smallEtaleRingRestriction B S hS g hg).map (structureSharp B S hS f)) :
    etaleModulePullback B S hS i (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
        modulePushforward B S hS f' ≅
      modulePushforward B S hS f ⋙ etaleModulePullback B S hS g hg :=
  let hi : IsEtale B S hS i.hom := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  let a := baseChangeStructureSharp B S hS i f' hi
  let b := baseChangeRingMap B S hS i f' f g sq hg
  let P := baseChangeRightTransport B S hS f g hg
  let e : baseChangeLeftTransport B S hS i f' hi ≅ P ⋙ SheafOfModules.restrictScalars b :=
    pullbackModuleFunctorIsoOfNatIso (SmallEtale.topology B S hS Y'.1)
      (structureRingSheaf B S hS X)
      (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg) b
      (ringSheafMap_pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y'.1)
        (structureRingSheaf B S hS X)
        (smallEtaleSetPushforwardBaseChangeIso B S hS i f' f g sq hg).hom)
  modulePushforwardEtaleBaseChangeLeftIso B S hS i f' hi ≪≫
    Functor.isoWhiskerRight e (SheafOfModules.restrictScalars a) ≪≫
    Functor.associator P (SheafOfModules.restrictScalars b) (SheafOfModules.restrictScalars a) ≪≫
    eqToIso (congrArg (fun F ↦ P ⋙ F)
      ((SheafOfModules.restrictScalars_comp a b).trans
        (congrArg SheafOfModules.restrictScalars.{u} hsharp))) ≪≫
    eqToIso (modulePushforward_comp_etaleModulePullback_eq B S hS f g hg).symm

/-- The restriction of modules along an étale morphism preserves finite limits. -/
theorem preservesFiniteLimits_etaleModulePullback {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    Limits.PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS h hh) :=
  show Limits.PreservesFiniteLimits
    (restrictionModules (SmallEtale.topology B S hS U.1) (SmallEtale.topology B S hS V.1)
      (smallEtalePostcomp B S hS h hh) (structureRingSheaf B S hS V)) from inferInstance

/-- The restriction of modules along an étale morphism preserves finite colimits. -/
theorem preservesFiniteColimits_etaleModulePullback {U V : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    Limits.PreservesFiniteColimits (etaleModulePullback.{u, u} B S hS h hh) :=
  have : Limits.PreservesColimitsOfSize.{u, u} (etaleModulePullback.{u, u} B S hS h hh) :=
    DCAG.SheafOfModules.pushforward_preservesColimits.{u + 1, u, u, u + 1, u, u}
      (J := SmallEtale.topology B S hS U.1) (K := SmallEtale.topology B S hS V.1)
      (R := structureRingSheaf B S hS V)
      (smallEtalePostcomp B S hS h hh) (𝟙 (structureRingSheaf B S hS U))
  Limits.PreservesColimitsOfSize.preservesFiniteColimits _

end AlgebraicGeometry.Space

end

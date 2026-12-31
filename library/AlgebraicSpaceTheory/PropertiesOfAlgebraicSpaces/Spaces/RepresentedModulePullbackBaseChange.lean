/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModulePullbackBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent

/-!
# The pullback of modules along a morphism of schemes

Let $g : T' → T$ be a morphism of schemes over $S$. The small étale site of $T$ as an algebraic
space is equivalent to the small étale site of the scheme $T$, and the structure sheaves agree.
Under these equivalences the pullback of modules along the morphism of algebraic spaces given by $g$
is the pullback of modules along the morphism of small étale ringed sites of $g$.

## Main definitions

* `AlgebraicGeometry.Space.representedModulePushforwardSquareIso`: the direct images of modules
  agree.
* `AlgebraicGeometry.Space.representedModulePullbackIso`: the pullbacks of modules agree.
* `AlgebraicGeometry.Space.representedAssociatedModulePullbackIso`: the pullback of the module of a
  Zariski sheaf $𝓕$ of modules is the module of $g^*𝓕$.

## Main results

* `AlgebraicGeometry.Space.representedStructureMapRing_square`: the maps of structure sheaves agree.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### The direct image along base change of charts -/

/-- For a representable morphism the direct image of modules along base change of étale charts has a
left adjoint. -/
instance isRightAdjoint_pushforward_smallBaseChangeSharp (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    (SheafOfModules.pushforward.{u} (smallBaseChangeSharp B S hS f hf)).IsRightAdjoint :=
  ((modulePullbackAdjunction B S hS f).ofNatIsoRight
    (modulePushforwardChartIso B S hS f hf)).isRightAdjoint

/-! ### The square of ringed sites -/

section Represented

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

/-- Base change along $g$ from the small étale site of the scheme $T$ to that of $T'$. -/
noncomputable abbrev representedSchemeBaseChange :
    _root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⥤
      _root_.AlgebraicGeometry.SmallEtale (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T') T'.left.property :=
  _root_.AlgebraicGeometry.smallEtaleBaseChange (associatedBigEtaleSite B) g.left

/-- Base change along $g$ of the small étale sites of schemes is continuous. -/
instance isContinuous_representedSchemeBaseChange :
    (representedSchemeBaseChange B S hS g).IsContinuous
      (representedSchemeSmallEtaleTopology B S hS T)
      (representedSchemeSmallEtaleTopology B S hS T') :=
  _root_.AlgebraicGeometry.smallEtaleBaseChange_isContinuous (associatedBigEtaleSite B) g.left

/-- Base change of étale charts along the morphism of algebraic spaces given by $g$ is continuous.
-/
instance isContinuous_representedSmallBaseChange :
    (smallBaseChange B S hS (representedSpaceMap B S hS g) hg).IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj T)) (SmallEtale.topology B S hS (yoneda.obj T')) :=
  isContinuous_smallBaseChange B S hS (representedSpaceMap B S hS g) hg

/-- The identity of the structure sheaf, as the structure map of the equivalence of the small étale
site of $h_U$ with that of the scheme $U$. -/
noncomputable def representedEquivSharp (U : BigFppfOver B S hS) :
    representedStructureRingSheaf B S hS U ⟶
      ((representedSmallEtaleEquivalence B S hS U).functor.sheafPushforwardContinuous
        RingCat.{u} (SmallEtale.topology B S hS (yoneda.obj U))
        (representedSchemeSmallEtaleTopology B S hS U)).obj
        (representedSchemeStructureSheaf B S hS U) :=
  𝟙 _

/-- The map of structure sheaves of the morphism of small étale ringed sites of $g$: over a scheme
$W$ étale over $T$, the pullback of functions along $T' ×_T W → W$. -/
noncomputable abbrev representedSchemeStructureMapRing :
    representedSchemeStructureSheaf B S hS T ⟶
      ((representedSchemeBaseChange B S hS g).sheafPushforwardContinuous RingCat.{u}
        (representedSchemeSmallEtaleTopology B S hS T)
        (representedSchemeSmallEtaleTopology B S hS T')).obj
        (representedSchemeStructureSheaf B S hS T') :=
  _root_.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing (associatedBigEtaleSite B) g.left

/-- The equivalence of the small étale site of $h_U$ with that of $U$, followed by base change of
étale charts, is continuous. -/
instance isContinuous_representedEquiv_comp_smallEtaleBaseChange :
    ((representedSmallEtaleEquivalence B S hS T).functor ⋙
        representedSchemeBaseChange B S hS g).IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj T))
      (representedSchemeSmallEtaleTopology B S hS T') :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ _ _
    (isContinuous_representedSmallEtaleEquivalence_functor B S hS T)
    (isContinuous_representedSchemeBaseChange B S hS g)

/-- Base change of étale charts along $g$, followed by the equivalence with the small étale site of
the scheme $T'$, is continuous. -/
instance isContinuous_smallBaseChange_comp_representedEquiv :
    (smallBaseChange B S hS (representedSpaceMap B S hS g) hg ⋙
        (representedSmallEtaleEquivalence B S hS T').functor).IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj T))
      (representedSchemeSmallEtaleTopology B S hS T') :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ _ _
    (isContinuous_representedSmallBaseChange B S hS g hg)
    (isContinuous_representedSmallEtaleEquivalence_functor B S hS T')

/-- The two composites in the square of small étale ringed sites of $g$ have the same map of
structure sheaves. -/
theorem representedStructureMapRing_square :
    SheafOfModules.comparisonComp (representedEquivSharp B S hS T)
          (representedSchemeStructureMapRing B S hS g) ≫
        (Functor.sheafPushforwardContinuousNatTrans
          (representedSmallEtaleBaseChangeIso B S hS g hg).hom RingCat.{u}
          (SmallEtale.topology B S hS (yoneda.obj T))
          (representedSchemeSmallEtaleTopology B S hS T')).app
          (representedSchemeStructureSheaf B S hS T') =
      SheafOfModules.comparisonComp
        (smallBaseChangeSharp B S hS (representedSpaceMap B S hS g) hg)
        (representedEquivSharp B S hS T') := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun V ↦ ?_)
  have key : (representedSmallEtaleBaseChangeComponent B S hS g hg V.unop).hom.hom.left ≫
      pullback.fst (yonedaEquiv V.unop.1.hom).left g.left = (hg.snd V.unop.1.hom).left := by
    rw [representedSmallEtaleBaseChangeComponent_hom]
    exact (isPullback_representedChart_schemes B S hS g hg V.unop).isoIsPullback_hom_fst _ _ _
  have hcomp : B.inclusion.map
          (representedSmallEtaleBaseChangeComponent B S hS g hg V.unop).hom.hom.left ≫
        B.inclusion.map (pullback.fst (yonedaEquiv V.unop.1.hom).left g.left) =
      (BigFppfOver.toScheme B S hS).map (hg.snd V.unop.1.hom) :=
    (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map key)
  have hΓ : Scheme.Γ.map
          (B.inclusion.map (pullback.fst (yonedaEquiv V.unop.1.hom).left g.left)).op ≫
        Scheme.Γ.map (B.inclusion.map
          (representedSmallEtaleBaseChangeComponent B S hS g hg V.unop).hom.hom.left).op =
      Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hg.snd V.unop.1.hom)).op :=
    (Scheme.Γ.map_comp _ _).symm.trans
      (congrArg Scheme.Γ.map (op_comp.symm.trans (congrArg Quiver.Hom.op hcomp)))
  exact (((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).symm.trans
    (congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map hΓ))

/-! ### The pullback of modules -/

/-- The direct image of modules along the morphism of small étale ringed sites of $g$ has a left
adjoint. -/
instance isRightAdjoint_pushforward_representedSchemeStructureMapRing :
    (SheafOfModules.pushforward.{u} (representedSchemeStructureMapRing B S hS g)).IsRightAdjoint :=
  _root_.AlgebraicGeometry.SmallEtale.pushforward_smallEtaleStructureMapRing_isRightAdjoint
    (associatedBigEtaleSite B) g.left

/-- The direct image of modules along $g$ is the same for the small étale sites of schemes and for
those of algebraic spaces. -/
noncomputable def representedModulePushforwardSquareIso :
    SheafOfModules.pushforward.{u} (representedSchemeStructureMapRing B S hS g) ⋙
        (representedSmallEtaleModuleEquivalence B S hS T).functor ≅
      (representedSmallEtaleModuleEquivalence B S hS T').functor ⋙
        modulePushforward B S hS (representedSpaceMap B S hS g) :=
  SheafOfModules.pushforwardComp.{u} (representedEquivSharp B S hS T)
      (representedSchemeStructureMapRing B S hS g) ≪≫
    SheafOfModules.pushforwardCongr₂.{u} _ (representedSmallEtaleBaseChangeIso B S hS g hg)
      (representedStructureMapRing_square B S hS g hg) ≪≫
    (SheafOfModules.pushforwardComp.{u}
      (smallBaseChangeSharp B S hS (representedSpaceMap B S hS g) hg)
      (representedEquivSharp B S hS T')).symm ≪≫
    Functor.isoWhiskerLeft ((representedSmallEtaleModuleEquivalence B S hS T').functor)
      (modulePushforwardChartIso B S hS (representedSpaceMap B S hS g) hg).symm

/-- The pullback along the morphism of algebraic spaces given by $g$, followed by the equivalence
with modules on the small étale site of the scheme $T'$, has as right adjoint the direct image. -/
noncomputable def representedSpaceRouteAdjunction :
    modulePullback B S hS (representedSpaceMap B S hS g) ⋙
        (representedSmallEtaleModuleEquivalence B S hS T').inverse ⊣
      (representedSmallEtaleModuleEquivalence B S hS T').functor ⋙
        modulePushforward B S hS (representedSpaceMap B S hS g) :=
  (modulePullbackAdjunction B S hS (representedSpaceMap B S hS g)).comp
    (representedSmallEtaleModuleEquivalence B S hS T').symm.toAdjunction

/-- The equivalence with modules on the small étale site of the scheme $T$, followed by the pullback
along $g$, has the same right adjoint. -/
noncomputable def representedSchemeRouteAdjunction :
    (representedSmallEtaleModuleEquivalence B S hS T).inverse ⋙
        SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g) ⊣
      (representedSmallEtaleModuleEquivalence B S hS T').functor ⋙
        modulePushforward B S hS (representedSpaceMap B S hS g) :=
  ((representedSmallEtaleModuleEquivalence B S hS T).symm.toAdjunction.comp
    (SheafOfModules.pullbackPushforwardAdjunction.{u}
      (representedSchemeStructureMapRing B S hS g))).ofNatIsoRight
    (representedModulePushforwardSquareIso B S hS g hg)

/-- The pullback of modules along the morphism of algebraic spaces given by $g$ is the pullback
along the morphism of small étale ringed sites of the schemes. -/
noncomputable def representedModulePullbackIso :
    modulePullback B S hS (representedSpaceMap B S hS g) ⋙
        (representedSmallEtaleModuleEquivalence B S hS T').inverse ≅
      (representedSmallEtaleModuleEquivalence B S hS T).inverse ⋙
        SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g) :=
  Adjunction.leftAdjointUniq (representedSpaceRouteAdjunction B S hS g)
    (representedSchemeRouteAdjunction B S hS g hg)

/-- For a module $M$ on the small étale site of the scheme $T$, the pullback of $M$ as a module on
the algebraic space is the pullback of $M$ on the small étale sites of schemes. -/
noncomputable def representedModuleObjPullbackIso
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS T)) :
    (modulePullback B S hS (representedSpaceMap B S hS g)).obj
        ((representedSmallEtaleModuleEquivalence B S hS T).functor.obj M) ≅
      (representedSmallEtaleModuleEquivalence B S hS T').functor.obj
        ((SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g)).obj M) :=
  ((representedSmallEtaleModuleEquivalence B S hS T').counitIso.app
      ((modulePullback B S hS (representedSpaceMap B S hS g)).obj
        ((representedSmallEtaleModuleEquivalence B S hS T).functor.obj M))).symm ≪≫
    (representedSmallEtaleModuleEquivalence B S hS T').functor.mapIso
      ((representedModulePullbackIso B S hS g hg).app
          ((representedSmallEtaleModuleEquivalence B S hS T).functor.obj M) ≪≫
        (SheafOfModules.pullback.{u} (representedSchemeStructureMapRing B S hS g)).mapIso
          ((representedSmallEtaleModuleEquivalence B S hS T).unitIso.app M).symm)

/-- For a Zariski sheaf $𝓕$ of modules on $T$, the pullback along $g$ of the module of $𝓕$ on the
small étale site is the module of $g^*𝓕$. -/
noncomputable def representedAssociatedModulePullbackIso
    (𝓕 : ((BigFppfOver.toScheme B S hS).obj T).Modules) :
    (modulePullback B S hS (representedSpaceMap B S hS g)).obj
        ((representedSmallEtaleModuleEquivalence B S hS T).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T) T.left.property).obj 𝓕)) ≅
      (representedSmallEtaleModuleEquivalence B S hS T').functor.obj
        ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T') T'.left.property).obj
          ((Scheme.Modules.pullback (B.inclusion.map g.left)).obj 𝓕)) :=
  representedModuleObjPullbackIso B S hS g hg
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property).obj 𝓕) ≪≫
    (representedSmallEtaleModuleEquivalence B S hS T').functor.mapIso
      (_root_.AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso
        (associatedBigEtaleSite B) g.left 𝓕).symm

end Represented

end AlgebraicGeometry.Space

end

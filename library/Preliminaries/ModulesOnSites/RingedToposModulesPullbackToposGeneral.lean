/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/RingedToposModulesPullbackToposGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.IsLocallyRingedCriterion
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackTopos
public import Preliminaries.ModulesOnSites.RingedToposPullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSiteGeneral
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The two constructions of pushforward and pullback along a morphism of ringed sites

A morphism of ringed sites defines a morphism of ringed topoi in two ways: by an adjoint pair of
functors between the categories of sheaves of sets, and by a continuous functor of sites. The
resulting pushforward and pullback functors on sheaves of modules are isomorphic.

## Main definitions

* `AlgebraicGeometry.RingedSite.HomGeneral.pushforwardModulesToposIsoGeneral`: the isomorphism of
  the pushforwards.
* `AlgebraicGeometry.RingedSite.HomGeneral.pullbackModulesToposIsoGeneral`: the isomorphism of the
  pullbacks.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
  DCAG.Sheaves.ToposPushforward

universe uX vX uY vY w

namespace AlgebraicGeometry.RingedSite

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (f : HomGeneral X Y)

/-- The sections over `Z` of the direct image of a sheaf of sets are its sections over `u(Z)`. -/
public def HomGeneral.sectionsComparisonGeneral (Z : Y.Cᵒᵖ) :
    (f.toposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J Z) ⟶
      Sheaf.sectionsFunctor X.J (f.u.op.obj Z) where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The two pushforwards of a sheaf of modules are isomorphic. -/
public def HomGeneral.pushforwardToposObjIsoGeneral
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf (toRingedTopos X).O)) :
    f.toRingedToposHom.pushforwardModules.obj F ≅
      f.toRingedToposSiteHom.pushforwardTopos.obj F where
  hom := ofSheafHom (𝟙 _)
    (fun Z x y => Sheaf.app_moduleAddObj _ F (f.sectionsComparisonGeneral Z) x y)
    (fun Z _ x => Sheaf.app_moduleSMulObj _ F (f.sectionsComparisonGeneral Z) _ x)
  inv := ofSheafHom (𝟙 _)
    (fun Z x y => (Sheaf.app_moduleAddObj _ F (f.sectionsComparisonGeneral Z) x y).symm)
    (fun Z _ x => (Sheaf.app_moduleSMulObj _ F (f.sectionsComparisonGeneral Z) _ x).symm)
  hom_inv_id := hom_ext_moduleSheafFunctor rfl
  inv_hom_id := hom_ext_moduleSheafFunctor rfl

/-- The two pushforward functors of sheaves of modules are isomorphic. -/
public def HomGeneral.pushforwardToposIsoGeneral :
    f.toRingedToposHom.pushforwardModules ≅ f.toRingedToposSiteHom.pushforwardTopos :=
  NatIso.ofComponents (fun F => f.pushforwardToposObjIsoGeneral F)
    fun _ => hom_ext_moduleSheafFunctor rfl

/-- The pushforward `pushforwardModules` along the morphism of ringed topoi is `pushforwardTopos`.
-/
public def HomGeneral.pushforwardModulesToposIsoGeneral :
    pushforwardModules f.toRingedToposHom.toRingedToposModulesHom ≅
      f.toRingedToposSiteHom.pushforwardTopos :=
  AlgebraicGeometry.RingedToposHom.pushforwardModulesIso f.toRingedToposHom ≪≫
    f.pushforwardToposIsoGeneral

variable [EssentiallySmall.{w} Y.C] [LocallySmall.{w} X.C]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The two pullback functors of sheaves of modules are isomorphic. -/
public def HomGeneral.pullbackModulesToposIsoGeneral :
    f.toRingedToposHom.toRingedToposModulesHom.pullbackModules ≅
      f.toRingedToposSiteHom.pullbackToposGeneral :=
  Adjunction.leftAdjointUniq
    ((pullbackAdjPushforwardModules
      f.toRingedToposHom.toRingedToposModulesHom).ofNatIsoRight
        f.pushforwardModulesToposIsoGeneral)
    f.toRingedToposSiteHom.pullbackPushforwardAdjunctionToposGeneral

end AlgebraicGeometry.RingedSite

end

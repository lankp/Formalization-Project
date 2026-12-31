/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SiteEquivalenceTensor.lean
StacksFrontier/AlgebraicGeometry/Topologies/SiteEquivalenceTensorAnyUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackToposGeneral
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SitesAndSheaves.MorphismOfSites.DenseSubsiteMorphism
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Tensor products of modules along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of sites and `𝒪` a sheaf of commutative rings on `C`.  The
functor of `DCAG.SheafOfModules.reindexEquivalence` from modules on `C` to modules on `C'` is the
pullback along the morphism of ringed topoi given by `e.inverse`, so it preserves tensor products.

## Main definitions

* `DCAG.SheafOfModules.reindexRingedSiteHom`: `e.inverse` as a morphism of ringed sites.
* `DCAG.SheafOfModules.pullbackModulesReindexIso`: the pullback of modules along it is the functor
  of `DCAG.SheafOfModules.reindexEquivalence`.
* `DCAG.SheafOfModules.reindexTensorIso`: this functor preserves tensor products.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 03CH](https://stacks.math.columbia.edu/tag/03CH)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace DCAG.SheafOfModules

/-- A site with a sheaf of commutative rings as a ringed site; reducible, so that instances on `C`
are found. -/
abbrev siteRingedSite {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : Sheaf J CommRingCat.{w}) : AlgebraicGeometry.RingedSite.{u, v, w} where
  C := C
  J := J
  O := O

section Site

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  (e : C' ≌ C) [e.functor.IsContinuous J' J] (O : Sheaf J CommRingCat.{w})

/-- The direct image of `𝒪` under `e.functor`; reducible, as `DCAG.SheafOfModules.reindexRing`. -/
abbrev reindexCommRing : Sheaf J' CommRingCat.{w} :=
  (e.functor.sheafPushforwardContinuous CommRingCat.{w} J' J).obj O

/-- The site `C'` with the direct image of `𝒪`; reducible, so that instances on `C'` are found. -/
abbrev reindexRingedSite : AlgebraicGeometry.RingedSite.{u', v', w} where
  C := C'
  J := J'
  O := reindexCommRing J' e O

/-- The map from `𝒪` to the direct image of `reindexCommRing J' e O` under `e.inverse`, given by the
counit of `e`. -/
def reindexBackSharpComm [e.inverse.IsContinuous J J'] :
    O ⟶ (e.inverse.sheafPushforwardContinuous CommRingCat.{w} J J').obj (reindexCommRing J' e O) :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op e.counit) O.obj)

/-- The functor `e.inverse` as a morphism of ringed sites. -/
@[simps u fsharp]
def reindexRingedSiteHom [hmos : _root_.IsMorphismOfSites.{w} e.inverse J J'] :
    AlgebraicGeometry.RingedSite.HomGeneral (reindexRingedSite J' e O) (siteRingedSite J O) where
  u := e.inverse
  isMorphismOfSites := hmos
  fsharp := reindexBackSharpComm J' e O

end Site

section Pullback

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (e : C' ≌ C) [e.functor.IsContinuous J' J]
  (O : Sheaf J CommRingCat.{w}) [_root_.IsMorphismOfSites.{w} e.inverse J J']
 [J.HasSheafCompose (forget RingCat.{w})] [J'.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [J'.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} C] [LocallySmall.{w} C']

/-- The morphism of ringed topoi of `reindexRingedSiteHom`; reducible, so that instances on its
source and target are found. -/
abbrev reindexRingedToposModulesHom :
    DCAG.Sheaves.RingedToposModules.RingedToposHom
      (reindexRingedSite J' e O).toRingedTopos (siteRingedSite J O).toRingedTopos :=
  (reindexRingedSiteHom J' e O).toRingedToposHom.toRingedToposModulesHom

/-- The pullback of modules along `reindexRingedSiteHom` is the functor of `reindexEquivalence`:
both are left adjoint to the direct image along `e.inverse`. -/
def pullbackModulesReindexIso :
    (reindexRingedToposModulesHom J' e O).pullbackModules ≅
      (reindexEquivalence.{w, w, u, v, u, v} e
        (DCAG.SheafOfModules.Tensor.ringSheaf O)).functor :=
  (reindexRingedSiteHom J' e O).pullbackModulesToposIsoGeneral ≪≫
    Adjunction.leftAdjointUniq
      (reindexRingedSiteHom J' e O).toRingedToposSiteHom.pullbackPushforwardAdjunctionToposGeneral
      (reindexEquivalence.{w, w, u, v, u, v} e
        (DCAG.SheafOfModules.Tensor.ringSheaf O)).toAdjunction

/-- The functor of `reindexEquivalence` preserves tensor products of modules. -/
def reindexTensorIso (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (reindexEquivalence.{w, w, u, v, u, v} e (DCAG.SheafOfModules.Tensor.ringSheaf O)).functor.obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj M).obj N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (reindexCommRing J' e O)).obj
        ((reindexEquivalence.{w, w, u, v, u, v} e
        (DCAG.SheafOfModules.Tensor.ringSheaf O)).functor.obj M)).obj
        ((reindexEquivalence.{w, w, u, v, u, v} e
        (DCAG.SheafOfModules.Tensor.ringSheaf O)).functor.obj N) :=
  (pullbackModulesReindexIso J' e O).symm.app _ ≪≫
    (DCAG.SheafOfModules.pullbackTensorIso
      (reindexRingedToposModulesHom J' e O)).app (M, N) ≪≫
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} (reindexCommRing J' e O)).mapIso
      ((pullbackModulesReindexIso J' e O).app M)).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        (reindexCommRing J' e O)).obj _).mapIso
        ((pullbackModulesReindexIso J' e O).app N))

end Pullback

end DCAG.SheafOfModules

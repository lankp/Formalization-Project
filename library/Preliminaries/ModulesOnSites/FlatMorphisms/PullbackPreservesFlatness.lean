/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/PullbackPreservesFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements through the morphism
of ringed topoi; docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackOfComplexes
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatTransport
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.KFlat.FlatCycles
public import Preliminaries.CohomologyOnSites.KFlat.TwoOutOfThreeShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackFactorization
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackToposGeneral
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsExactness
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModulesOfIsoStructureMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackShortExactFlat
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# The pull-back along a morphism of ringed sites preserves flatness

Let `f : X ⟶ Y` be a morphism of ringed sites. The functor `f^*` on modules is the pull-back along
the associated morphism of ringed topoi. So it preserves flat modules, and it preserves short exact
sequences whose last term is flat.

## Main definitions

* `AlgebraicGeometry.RingedToposSiteHom.toRingedToposHom`: the morphism of ringed topoi.
* `AlgebraicGeometry.RingedToposSiteHom.pullbackModulesIso`: the two pull-backs agree.

## Main results

* `AlgebraicGeometry.RingedToposSiteHom.isFlat_pullbackTopos`
* `AlgebraicGeometry.RingedToposSiteHom.shortExact_map_pullbackTopos`

## References

* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [Stacks Project, Tag 0G6R](https://stacks.math.columbia.edu/tag/0G6R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedToposSiteHom

variable {X Y : RingedTopos.{u, u, u}} (f : RingedToposSiteHom X Y)
  (hf : f.u.IsMorphismOfSites Y.J X.J)

/-- The morphism of ringed topoi of a morphism of ringed sites. -/
noncomputable def toRingedToposHom : RingedToposHom X Y :=
  RingedSite.HomGeneral.toRingedToposHom (X := ⟨X.C, X.J, X.O⟩) (Y := ⟨Y.C, Y.J, Y.O⟩)
    { u := f.u, isMorphismOfSites := hf.toIsMorphismOfSites, fsharp := f.fSharp }

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The pull-back of modules along a morphism of ringed sites is the pull-back along the associated
morphism of ringed topoi. -/
noncomputable def pullbackModulesIso :
    (f.toRingedToposHom hf).toRingedToposModulesHom.pullbackModules ≅ f.pullbackTopos :=
  Adjunction.leftAdjointUniq
    ((pullbackAdjPushforwardModules (f.toRingedToposHom hf).toRingedToposModulesHom).ofNatIsoRight
      (RingedSite.HomGeneral.pushforwardModulesToposIsoGeneral
        (X := ⟨X.C, X.J, X.O⟩) (Y := ⟨Y.C, Y.J, Y.O⟩)
        { u := f.u, isMorphismOfSites := hf.toIsMorphismOfSites, fsharp := f.fSharp }))
    f.pullbackPushforwardAdjunctionTopos

variable [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

include hf in
/-- **Tag 05VD.** The pull-back of a flat module is flat. -/
@[sga "4 V 1.7.1" "special case", sga "4 VI 8.6.4" "special case"]
theorem isFlat_pullbackTopos (M : SheafOfModules.{u} (ringSheaf Y.O))
    (hM : SheafOfModules.IsFlat.{u, u, u, u} (O := Y.O) M) :
    SheafOfModules.IsFlat.{u, u, u, u} (O := X.O) (f.pullbackTopos.obj M) :=
  DCAG.SheafOfModules.FlatRetract.isFlat_of_iso X.O ((f.pullbackModulesIso hf).app M)
    (isFlat_pullbackModules (f.toRingedToposHom hf).toRingedToposModulesHom M hM)

include hf in
/-- **Tag 0G6R.** The pull-back of a short exact sequence whose last term is flat is exact. -/
theorem shortExact_map_pullbackTopos (S : ShortComplex (SheafOfModules.{u} (ringSheaf Y.O)))
    (hS : S.ShortExact) (hflat : SheafOfModules.IsFlat.{u, u, u, u} (O := Y.O) S.X₃) :
    (S.map f.pullbackTopos).ShortExact :=
  ShortComplex.shortExact_of_iso (S.mapNatIso (f.pullbackModulesIso hf))
    (shortExact_map_pullbackModules (f.toRingedToposHom hf).toRingedToposModulesHom S hS hflat)

end AlgebraicGeometry.RingedToposSiteHom

end

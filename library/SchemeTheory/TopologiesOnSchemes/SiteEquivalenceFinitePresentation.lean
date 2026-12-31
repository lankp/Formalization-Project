/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SiteEquivalenceFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.TopologiesOnSchemes.SiteEquivalenceTensor

/-!
# Finite presentation along an equivalence of sites with sheaves of commutative rings

Let `e : C' ≌ C` be an equivalence of sites and `𝒪` a sheaf of commutative rings on `C`.  The
functor of `DCAG.SheafOfModules.reindexEquivalence` is the pullback along a morphism of ringed
topoi, so it preserves finite presentation.  `DCAG.SheafOfModules.isFinitePresentation_reindex_iff`
is the statement for sheaves of rings on dense subsites.

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (e : C' ≌ C) [e.functor.IsContinuous J' J]
  (O : Sheaf J CommRingCat.{w}) [IsMorphismOfSites.{w} e.inverse J J']
  [J.HasSheafCompose (forget RingCat.{w})] [J'.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [J'.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} C] [LocallySmall.{w} C']
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C', HasWeakSheafify (J'.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C', (J'.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Reindexing along an equivalence of ringed sites preserves finite presentation. -/
theorem isFinitePresentation_reindexEquivalence_functor_obj
    (M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (hM : M.IsFinitePresentation) :
    ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e
      (DCAG.SheafOfModules.Tensor.ringSheaf O)).functor.obj M).IsFinitePresentation :=
  have := hM
  DCAG.SheafOfModules.Intrinsic.isFinitePresentation_of_iso
    ((pullbackModulesReindexIso J' e O).app M)
    (DCAG.Sheaves.FinitePresentation.isFinitePresentation_pullbackModules
      (reindexRingedToposModulesHom J' e O) M)

end DCAG.SheafOfModules

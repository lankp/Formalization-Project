/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.SmallEtaleQuasicoherentClosure
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetTransport
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleQuasicoherentTransfer
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedComparison
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteGrothendieck
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteInternalHom
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationFromCoherence
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite presentation is carried along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of sites and `R` a sheaf of rings on `C`.  A sheaf of `R`-modules
on `C` is of finite presentation if and only if the corresponding module on `C'` is.

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_reindex_iff`

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w m

namespace DCAG.SheafOfModules

section CoveringPresentation

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  (e : C' ≌ C) [e.functor.IsContinuous J' J]
  (R : Sheaf J RingCat.{w})
  [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C', HasSheafify (J'.over U) AddCommGrpCat.{w}]
  [∀ U : C', (J'.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [e.inverse.IsDenseSubsite J J'] [e.functor.IsDenseSubsite J' J]

attribute [local instance] SliceFinite.hasSheafify_iteratedSlice
  SliceFinite.wEqualsLocallyBijective_iteratedSlice

/-- `SliceFinite.isFinitePresentation_of_presentation` with an explicit argument. -/
private theorem isFinitePresentation_of_finitePresentation {D : Type*} [Category D]
    {K : GrothendieckTopology D} {Rd : Sheaf K RingCat.{w}}
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (N : _root_.SheafOfModules.{w} Rd) (P : N.Presentation) (hP : P.IsFinite) :
    N.IsFinitePresentation :=
  have := hP
  SliceFinite.isFinitePresentation_of_presentation P

omit [e.functor.IsDenseSubsite J' J] in
/-- Reindexing along an equivalence of sites preserves finite presentation. -/
theorem isFinitePresentation_reindex (M : _root_.SheafOfModules.{w} R)
    (h : M.IsFinitePresentation) :
    ((_root_.SheafOfModules.pushforward.{w}
      (𝟙 (reindexRing J' e R))).obj M).IsFinitePresentation := by
  have := h
  obtain ⟨q, hq⟩ := _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  refine (isFinitePresentation_iff_exists_cover_isFinitePresentation
    ((_root_.SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M)).2
    ⟨q.I, fun i ↦ e.inverse.obj (q.X i),
      GrothendieckTopology.coversTop_inverse_obj e q.coversTop, fun i ↦ ?_⟩
  have := hq.isFinite_presentation i
  rw [over_reindex_eq]
  let c : e.functor.obj (e.inverse.obj (q.X i)) ⟶ q.X i := e.counitIso.hom.app (q.X i)
  obtain ⟨P, hP⟩ := LocalCokernel.exists_finitePresentation_overMap M c (q.presentation i)
  have := hP
  let F := _root_.SheafOfModules.pushforward.{w}
    (𝟙 (reindexRing (J'.over (e.inverse.obj (q.X i)))
      (overSiteEquivalence e (e.inverse.obj (q.X i)))
      (R.over (e.functor.obj (e.inverse.obj (q.X i))))))
  exact isFinitePresentation_of_finitePresentation _
    (LocalCokernel.mapFinitePresentation P F (Iso.refl _))
    (LocalCokernel.mapFinitePresentation_isFinite P F (Iso.refl _))

/-- Reindexing along an equivalence of sites reflects finite presentation. -/
theorem isFinitePresentation_of_reindex (M : _root_.SheafOfModules.{w} R)
    (h : ((_root_.SheafOfModules.pushforward.{w}
      (𝟙 (reindexRing J' e R))).obj M).IsFinitePresentation) :
    M.IsFinitePresentation := by
  have := h
  let : e.symm.inverse.IsDenseSubsite J' J :=
    inferInstanceAs (e.functor.IsDenseSubsite J' J)
  obtain ⟨q, hq⟩ := _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData
    ((_root_.SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M)
  refine (isFinitePresentation_iff_exists_cover_isFinitePresentation M).2
    ⟨q.I, fun i ↦ e.functor.obj (q.X i),
      GrothendieckTopology.coversTop_inverse_obj e.symm q.coversTop, fun i ↦ ?_⟩
  have := hq.isFinite_presentation i
  let eq := reindexEquivalence (J' := J'.over (q.X i)) (overSiteEquivalence e (q.X i))
    (R.over (e.functor.obj (q.X i)))
  let P : ((eq.functor.obj (M.over (e.functor.obj (q.X i)))).Presentation) :=
    q.presentation i
  have : P.IsFinite := hq.isFinite_presentation i
  have hu : IsIso (eq.unitIso.inv.app (M.over (e.functor.obj (q.X i)))) :=
    ⟨eq.unitIso.hom.app _, eq.unitIso.inv_hom_id_app _, eq.unitIso.hom_inv_id_app _⟩
  have := LocalCokernel.mapFinitePresentation_isFinite P eq.inverse
    (eq.unitIso.app (_root_.SheafOfModules.unit _))
  exact SliceFinite.isFinitePresentation_of_presentation
    ((LocalCokernel.mapFinitePresentation P eq.inverse
        (eq.unitIso.app (_root_.SheafOfModules.unit _))).ofIsIso
      (eq.unitIso.inv.app (M.over (e.functor.obj (q.X i)))))

/-- Finite presentation is invariant under reindexing along an equivalence of sites. -/
theorem isFinitePresentation_reindex_iff (M : _root_.SheafOfModules.{w} R) :
    M.IsFinitePresentation ↔
      ((_root_.SheafOfModules.pushforward.{w}
        (𝟙 (reindexRing J' e R))).obj M).IsFinitePresentation :=
  ⟨isFinitePresentation_reindex e R M, isFinitePresentation_of_reindex e R M⟩

end CoveringPresentation

end DCAG.SheafOfModules

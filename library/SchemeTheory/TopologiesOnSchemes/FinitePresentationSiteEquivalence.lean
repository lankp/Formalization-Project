/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedComparison
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleQuasicoherentTransfer
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteGrothendieck
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteInternalHom
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationFromCoherence
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSiteUniverses
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetTransport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite presentation is carried along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of sites and `R` a sheaf of rings on `C`. This file proves that
finite presentation of a sheaf of modules, Stacks 03DL (7), is invariant under reindexing along
`e` (`DCAG.SheafOfModules.reindexEquivalence`), over the transported structure sheaf: Stacks 03DM
for clause (7) of Stacks 03DL, for an equivalence of ringed topoi presented by an equivalence of
the underlying ringed sites. It is proved for two predicates:
`SheafOfModules.IsFinitePresentationOnSite`, which asks for a finite global presentation of the
restriction to every object of the site, and `SheafOfModules.IsFinitePresentation`, which asks
for one over a covering family of the final object. A finite global presentation, Stacks 03DE (7),
is carried along the same reindexing at a module universe independent of the universe of the
sections of the structure sheaf, with the same numbers of generators and relations.

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_reindex`: reindexing preserves finite presentation.
* `DCAG.SheafOfModules.isFinitePresentation_of_reindex`: reindexing reflects it.
* `DCAG.SheafOfModules.isFinitePresentation_reindex_iff`: finite presentation is invariant
  under reindexing along an equivalence of sites.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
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

/-- A sheaf of modules with a finite presentation `P` is of finite presentation, with the
finiteness of `P` as an explicit hypothesis. -/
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
/-- **Reindexing along an equivalence of sites preserves finite presentation.** -/
theorem isFinitePresentation_reindex (M : _root_.SheafOfModules.{w} R)
    (h : M.IsFinitePresentation) :
    ((_root_.SheafOfModules.pushforward.{w}
      (𝟙 (reindexRing J' e R))).obj M).IsFinitePresentation := by
  have := h
  let (U : C) (V : Over U) : HasSheafify ((J.over U).over V) AddCommGrpCat.{w} :=
    SliceFinite.hasSheafify_iteratedSlice J U V
  let (U : C) (V : Over U) :
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    SliceFinite.wEqualsLocallyBijective_iteratedSlice J U V
  let (U : C') (V : Over U) : HasSheafify ((J'.over U).over V) AddCommGrpCat.{w} :=
    SliceFinite.hasSheafify_iteratedSlice J' U V
  let (U : C') (V : Over U) :
      ((J'.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    SliceFinite.wEqualsLocallyBijective_iteratedSlice J' U V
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
  let T := _root_.SheafOfModules.pushforward.{w}
    (𝟙 (reindexRing (J'.over (e.inverse.obj (q.X i)))
      (overSiteEquivalence e (e.inverse.obj (q.X i)))
      (R.over (e.functor.obj (e.inverse.obj (q.X i))))))
  exact isFinitePresentation_of_finitePresentation _
    (LocalCokernel.mapFinitePresentation P T (Iso.refl _))
    (LocalCokernel.mapFinitePresentation_isFinite P T (Iso.refl _))

/-- **Reindexing along an equivalence of sites reflects finite presentation.** -/
theorem isFinitePresentation_of_reindex (M : _root_.SheafOfModules.{w} R)
    (h : ((_root_.SheafOfModules.pushforward.{w}
      (𝟙 (reindexRing J' e R))).obj M).IsFinitePresentation) :
    M.IsFinitePresentation := by
  have := h
  let (U : C) (V : Over U) : HasSheafify ((J.over U).over V) AddCommGrpCat.{w} :=
    SliceFinite.hasSheafify_iteratedSlice J U V
  let (U : C) (V : Over U) :
      ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    SliceFinite.wEqualsLocallyBijective_iteratedSlice J U V
  let (U : C') (V : Over U) : HasSheafify ((J'.over U).over V) AddCommGrpCat.{w} :=
    SliceFinite.hasSheafify_iteratedSlice J' U V
  let (U : C') (V : Over U) :
      ((J'.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    SliceFinite.wEqualsLocallyBijective_iteratedSlice J' U V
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
  let hPi : ((eq.functor.obj (M.over (e.functor.obj (q.X i)))).Presentation) :=
    q.presentation i
  have : hPi.IsFinite := hq.isFinite_presentation i
  have hu : IsIso (eq.unitIso.inv.app (M.over (e.functor.obj (q.X i)))) :=
    ⟨eq.unitIso.hom.app _, eq.unitIso.inv_hom_id_app _, eq.unitIso.hom_inv_id_app _⟩
  let : (LocalCokernel.mapFinitePresentation hPi eq.inverse
      (eq.unitIso.app (_root_.SheafOfModules.unit _))).IsFinite :=
    LocalCokernel.mapFinitePresentation_isFinite hPi eq.inverse
      (eq.unitIso.app (_root_.SheafOfModules.unit _))
  exact isFinitePresentation_of_finitePresentation _
    ((LocalCokernel.mapFinitePresentation hPi eq.inverse
        (eq.unitIso.app (_root_.SheafOfModules.unit _))).ofIsIso
      (eq.unitIso.inv.app (M.over (e.functor.obj (q.X i))))) inferInstance

/-- **Finite presentation is invariant under reindexing along an equivalence of sites.**  This
is the finite-presentation clause 03DL (7) of Modules on Sites, Lemma 03DM. -/
theorem isFinitePresentation_reindex_iff (M : _root_.SheafOfModules.{w} R) :
    M.IsFinitePresentation ↔
      ((_root_.SheafOfModules.pushforward.{w}
        (𝟙 (reindexRing J' e R))).obj M).IsFinitePresentation :=
  ⟨isFinitePresentation_reindex e R M, isFinitePresentation_of_reindex e R M⟩

end CoveringPresentation

end DCAG.SheafOfModules

end

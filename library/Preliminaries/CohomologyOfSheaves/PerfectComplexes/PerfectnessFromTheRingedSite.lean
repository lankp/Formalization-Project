/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/PerfectnessFromTheRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Perfect complexes on the site of opens are perfect on the space

A ringed space has two notions of a perfect complex. On the space, strictly perfect models exist
over the opens of one covering, as open subspaces. On the ringed site of opens, they exist over a
covering of every open, as slices of the site. The second notion implies the first.

## Main results

* `DCAG.Cohomology.PerfectComplexes.isStrictlyPerfect_of_slice`: a strictly perfect complex on the
  slice over `V` is strictly perfect on the open subspace `V`.
* `DCAG.Cohomology.PerfectComplexes.isPerfectComplex_of_ringedSite`: a complex perfect on the ringed
  site is perfect on the space.
* `DCAG.Cohomology.PerfectComplexes.isPerfect_of_ringedSite`: the same for objects of the derived
  category.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace DCAG.Cohomology.PerfectComplexes

universe u d

variable (X : RingedSpace.{u, u})

/-- The derived category of modules on a ringed space as that of the ringed site of opens. The two
categories agree only by unfolding. -/
local instance hasDerivedCategoryRingedSiteModules [HasDerivedCategory.{d} (OXMod.{u, u} X)] :
    HasDerivedCategory.{d}
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (AlgebraicGeometry.RingedSpace.toRingedSite X).O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u, u} X))

/-- The equivalence between modules on the slice over `V` and on the open subspace `V` is
additive. -/
instance sheafOfModulesEquivRestrict_functor_additive (V : Opens X.carrier) :
    (RingedSpace.sheafOfModulesEquivRestrict X V).functor.Additive :=
  ⟨fun {_ _} _ _ ↦ rfl⟩

/-- The equivalence between modules on the slice over `V` and on the open subspace `V` preserves
homology. -/
instance sheafOfModulesEquivRestrict_functor_preservesHomology (V : Opens X.carrier) :
    (RingedSpace.sheafOfModulesEquivRestrict X V).functor.PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- The equivalence between modules on the slice over `V` and on the open subspace `V` sends
strictly perfect complexes to strictly perfect complexes. -/
theorem isStrictlyPerfect_of_slice (V : Opens X.carrier)
    (P : CochainComplex (SheafOfModules.{u} ((structureSheafOfRings X).over V)) ℤ)
    (hP : _root_.IsStrictlyPerfect ((structureSheafOfRings X).over V) P) :
    StrictlyPerfect.IsStrictlyPerfect
      ((Functor.mapHomologicalComplex
        (RingedSpace.sheafOfModulesEquivRestrict X V).functor
        (ComplexShape.up ℤ)).obj P) := by
  have h := SheafOfModules.isStrictlyPerfect_map
    (RingedSpace.sheafOfModulesEquivRestrict X V).functor
    (V.sheafOfModulesEquivOverUnit (structureSheafOfRings X)) hP
  refine ⟨h.bounded, fun i ↦ ?_⟩
  rw [StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract]
  obtain ⟨n, j, r, hjr⟩ :=
    (_root_.isDirectSummandOfFiniteFree_iff_free _ _).1 (h.termDirectSummand i)
  refine ⟨n, ⟨⟨j ≫ (StrictlyPerfect.finiteFreeIsoFree _ n).inv,
    (StrictlyPerfect.finiteFreeIsoFree _ n).hom ≫ r, ?_⟩⟩⟩
  rw [Category.assoc, ← Category.assoc (StrictlyPerfect.finiteFreeIsoFree _ n).inv,
    Iso.inv_hom_id, Category.id_comp, hjr]

/-- A strictly perfect model of the restriction of `E` to the slice over `V` gives one of its
restriction `R` to the open subspace `V`. -/
theorem exists_subspace_model (V : Opens X.carrier)
    (E : CochainComplex (OXMod.{u, u} X) ℤ)
    (R : CochainComplex (OXMod.{u, u} (X.restrict V.isOpenEmbedding)) ℤ)
    (hR : R = (Functor.mapHomologicalComplex
      (RingedSpace.sheafOfModulesEquivRestrict X V).functor
      (ComplexShape.up ℤ)).obj ((Functor.mapHomologicalComplex
        (SheafOfModules.overFunctor (structureSheafOfRings X) V) (ComplexShape.up ℤ)).obj E))
    (P : CochainComplex (SheafOfModules.{u} ((structureSheafOfRings X).over V)) ℤ)
    (hP : _root_.IsStrictlyPerfect ((structureSheafOfRings X).over V) P)
    (q : P ⟶ (Functor.mapHomologicalComplex
      (SheafOfModules.overFunctor (structureSheafOfRings X) V) (ComplexShape.up ℤ)).obj E)
    (hq : QuasiIso q) :
    ∃ Q : CochainComplex (OXMod.{u, u} (X.restrict V.isOpenEmbedding)) ℤ,
      StrictlyPerfect.IsStrictlyPerfect Q ∧ ∃ g : Q ⟶ R, QuasiIso g := by
  subst hR
  have := hq
  exact ⟨_, isStrictlyPerfect_of_slice X V P hP, _,
    HomologicalComplex.quasiIso_map_of_preservesHomology q _⟩

/-- A complex of `O_X`-modules that is perfect on the ringed site of opens of `X` is perfect on the
ringed space `X`. -/
theorem isPerfectComplex_of_ringedSite (E : CochainComplex (OXMod.{u, u} X) ℤ)
    (h : (AlgebraicGeometry.RingedSpace.toRingedSite X).IsPerfectComplex E) :
    IsPerfectComplex E := by
  classical
  obtain ⟨S, hS, hdata⟩ := h ⊤
  refine ⟨{V : Opens X.carrier // ∃ f : V ⟶ (⊤ : Opens X.carrier), S f}, Subtype.val, ?_, ?_⟩
  · refine le_antisymm le_top fun x _ ↦ ?_
    obtain ⟨V, f, hf, hxV⟩ := (Opens.mem_grothendieckTopology X.carrier).1 hS x trivial
    obtain ⟨Z, g, hmor, hSmor, -⟩ := hf
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨Z, ⟨hmor, hSmor⟩⟩, leOfHom g hxV⟩
  · rintro ⟨V, ⟨f, hf⟩⟩
    obtain ⟨P, hP, q, hq⟩ := hdata f hf
    exact exists_subspace_model X V E _ rfl P hP q hq

/-- An object of `D(O_X)` that is perfect on the ringed site of opens of `X` is perfect on the
ringed space `X`. -/
theorem isPerfect_of_ringedSite [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (K : DerivedCategory (OXMod.{u, u} X))
    (h : (AlgebraicGeometry.RingedSpace.toRingedSite X).IsPerfect K) :
    IsPerfect K := by
  obtain ⟨E, hE, hEK⟩ := h
  exact ⟨E, isPerfectComplex_of_ringedSite X E hE, hEK⟩

end DCAG.Cohomology.PerfectComplexes

end

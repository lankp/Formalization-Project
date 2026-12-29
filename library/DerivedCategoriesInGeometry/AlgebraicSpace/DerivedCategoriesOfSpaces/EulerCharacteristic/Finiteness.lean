/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseModuleTransport
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.CohomologyOverBaseUniverseLift
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentCohomologyUniformVanishing
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.Logic.Small.Set
import Preliminaries.CohomologyOnSites.Topologies.CoherentSectionUniverseLift
import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
import Preliminaries.ModulesOnSites.Sheaf.UliftForPresentationSmallSections
import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
import Preliminaries.Tags.StacksAttribute

/-!
# Finiteness of the cohomology of a proper algebraic space over a field

For a proper algebraic space `P` over a field `k` and a coherent `𝒪_P`-module `F`, the `k`-vector
spaces `H^q(P, F)` are finite dimensional and vanish for all but finitely many `q`.  Hence the sum
that defines the Euler characteristic is the sum over a finite range.

## Main results

* `DCAG.AlgebraicSpace.finite_fieldCohomology`: the cohomology is finite dimensional.
* `DCAG.AlgebraicSpace.exists_forall_isZero_fieldCohomology`: it vanishes in large degrees.
* `DCAG.AlgebraicSpace.exists_eulerChar_eq_sum`: the Euler characteristic is a finite
  alternating sum of dimensions.

## References

* [Lan26m] P. Lank, Definition 3.7.
* [Stacks] The Stacks Project, Tags 08AS, 072C.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {P : AlgebraicSpaces B S hS}
  {f : P ⟶ fieldSpace hS hk σ}

/-- An algebraic space over `S` with a proper morphism to `Spec k` is proper over `Spec k` when it
is regarded as an algebraic space over `Spec k` (Stacks, Tag 04SG). -/
private theorem isProper_spaceOverSmallerBase (hf : IsProperHom f) :
    IsProper B (Spec (.of k)) hk
      (toYonedaId B (Spec (.of k)) hk (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom).1) := by
  refine (isProper_relocalizeToYoneda_iff B _ S hk hS ⟨σ⟩ _
    (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom).2).1 ?_
  rw [← relocalizeSpaceOverSmallerBaseIso_hom_comp B _ S hk hS ⟨σ⟩ P f.hom]
  exact (isProper_isIso_comp_iff B S hS _ f.hom).2 hf

/-- A proper algebraic space with a morphism to `Spec k` is Noetherian when it is regarded as an
algebraic space over `Spec k`. -/
private theorem isNoetherianSpace_spaceOverSmallerBase (hf : IsProperHom f) :
    IsNoetherianSpace (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom) :=
  isNoetherianSpace_of_isProperHom_fieldSpace (hS := hk) (hk := hk) (σ := 𝟙 _)
    (f := ObjectProperty.homMk
      (toYonedaId B (Spec (.of k)) hk (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom).1))
    (isProper_spaceOverSmallerBase hf)

/-- The vector space `H^q(P, F)` is the cohomology over the base of `P` regarded as an algebraic
space over `Spec k`. -/
private theorem nonempty_fieldCohomology_iso (F : Space.Modules.{u, u} B S hS P.1 P.2) (q : ℕ) :
    Nonempty (fieldCohomology f F q ≅
      cohomologyOverBase.{u, u + 1} k B hk (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom).1
        (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom).2
        (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
          ((smallerBaseModulesEquivalence.{u, u} B _ S hk hS ⟨σ⟩ P f.hom).functor.obj F)) q) :=
  ⟨smallerBaseCohomologyIso.{u, u + 1} B S hS P k hk ⟨σ⟩ f.hom
    (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1} F) q⟩

/-- **Definition 3.7** (`def:euler-index`), the finiteness: for a proper algebraic space `P` over a
field `k` and a coherent `𝒪_P`-module `F`, the `k`-vector space `H^q(P, F)` is finite dimensional
(Stacks, Tag 08AS).

Source statement: "[...] the $\kappa$-vector spaces $H^q(P, \mathcal{F})$ are finite dimensional and
vanish for all but finitely many $q$." -/
@[paper Lan26m "def:euler-index" "(finite dimension)"]
theorem finite_fieldCohomology (hf : IsProperHom f)
    {F : Space.Modules.{u, u} B S hS P.1 P.2} (hF : IsCoherent B S hS P.1 P.2 F) (q : ℕ) :
    Module.Finite k (fieldCohomology f F q) := by
  have : Fact _ := ⟨(isNoetherianSpace_of_isProperHom_fieldSpace hf).2.2⟩
  have : Fact _ := ⟨(isNoetherianSpace_spaceOverSmallerBase hf).2.2⟩
  have := isCoherent_smallerBaseModules B _ S hk hS ⟨σ⟩ P f.hom F hF.toIsQuasicoherentOnSite
    ((isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS _ _ _).1 hF).2
  have := (moduleFinite_cohomologyOverBase_uliftForPresentation_iff_rightDerived.{u, u + 1}
    k B hk _ _ _ q).2 (moduleFinite_cohomology_of_isProper _ _ _
      (isProper_spaceOverSmallerBase hf)
      ((smallerBaseModulesEquivalence.{u, u} B _ S hk hS ⟨σ⟩ P f.hom).functor.obj F) (i := q))
  exact .equiv (nonempty_fieldCohomology_iso F q).some.toLinearEquiv.symm

/-- **Definition 3.7** (`def:euler-index`), the vanishing: for a proper algebraic space `P` over a
field `k` there is an `N` such that `H^q(P, F)` vanishes for all `q ≥ N` and all quasi-coherent, in
particular all coherent, `𝒪_P`-modules `F` (Stacks, Tag 072C).

Source statement: "[...] the $\kappa$-vector spaces $H^q(P, \mathcal{F})$ are finite dimensional and
vanish for all but finitely many $q$." -/
@[paper Lan26m "def:euler-index" "(vanishing)"]
theorem exists_forall_isZero_fieldCohomology (hf : IsProperHom f) :
    ∃ N : ℕ, ∀ F : Space.Modules.{u, u} B S hS P.1 P.2, F.IsQuasicoherentOnSite →
      ∀ q, N ≤ q → IsZero (fieldCohomology f F q) := by
  have hN := isNoetherianSpace_spaceOverSmallerBase hf
  obtain ⟨N, h⟩ := exists_forall_isZero_rightDerived_globalSections_of_qcqs k B hk
    B.contains_terminal _ (spaceOverSmallerBase B _ S hk hS ⟨σ⟩ P f.hom).2 hN.1 hN.2.1
  exact ⟨N, fun F hF q hq ↦ .of_iso
    ((isZero_cohomologyOverBase_uliftForPresentation_iff_rightDerived.{u, u + 1} k B hk _ _ _ q).2
      (h _ (isQuasicoherentOnSite_smallerBaseModules B _ S hk hS ⟨σ⟩ P f.hom F hF) q hq))
    (nonempty_fieldCohomology_iso F q).some⟩

/-- The Euler characteristic of a quasi-coherent module on a proper algebraic space over a field is
the alternating sum of the dimensions of the cohomology in a finite range of degrees, which does not
depend on the module. -/
theorem exists_eulerChar_eq_sum (hf : IsProperHom f) :
    ∃ N : ℕ, ∀ F : Space.Modules.{u, u} B S hS P.1 P.2, F.IsQuasicoherentOnSite →
      eulerChar f F =
        ∑ q ∈ Finset.range N, (-1 : ℤ) ^ q * (Module.finrank k (fieldCohomology f F q) : ℤ) := by
  obtain ⟨N, h⟩ := exists_forall_isZero_fieldCohomology hf
  refine ⟨N, fun F hF ↦ (eulerChar_eq_finsum f F).trans
    (finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_)⟩
  by_contra hqN
  have := ModuleCat.subsingleton_of_isZero (h F hF q (by simpa using hqN))
  exact hq (by simp [Module.finrank_zero_of_subsingleton])

end DCAG.AlgebraicSpace

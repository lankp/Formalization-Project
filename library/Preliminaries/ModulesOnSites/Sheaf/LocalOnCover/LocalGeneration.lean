/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocalOnCover/LocalGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import Preliminaries.Tags.StacksAttribute

/-!
# Local generation by sections is local on a covering family

Stacks 03DN asserts that each of the local conditions of Stacks 03DL may be tested on the
members of any family covering the final object.  This file proves the two clauses about
generation by global sections: local generation by sections, Stacks 03DL(3), and local
generation by a fixed number `r` of sections, Stacks 03DL(4).  For each, the condition on a
ringed site is shown equivalent to the condition on the localized ringed sites of a covering
family, and to the existence of the global generating families themselves on a covering family.

The two clauses have one proof.  Generating sections of `M.over U` restrict along any arrow
`f : V ⟶ U` to generating sections of `M.over V` with the *same index type*
(`generatingSectionsOverMap`), because restriction between slice sites preserves colimits and
matches up the two structure sheaves; that one construction gives both descent steps at once,
and keeping the index type is exactly what makes the clause about `r` sections follow from the
clause about sections.  In the other direction the generating sections handed to us live on
iterated slice sites, and are moved to the slice over the base object by the comparison
`sliceEquiv` of those two sites.

## Main results

* `DCAG.SheafOfModules.generatingSectionsOverMap`: restriction of a family of generating
  sections along an arrow of the site, with unchanged index type.
* `DCAG.SheafOfModules.isLocallyGeneratedBySectionsOnSite_of_coversTop` and
  `DCAG.SheafOfModules.isLocallyGeneratedByOnSite_of_coversTop`: global generation on the
  members of a family covering the final object gives the corresponding local condition
  everywhere.

## Implementation notes

The predicates are `SheafOfModules.IsLocallyGeneratedBySectionsOnSite` and
`SheafOfModules.IsLocallyGeneratedByOnSite`, which are Stacks 03DL(3) and 03DL(4), and the
localized ringed site is `AlgebraicGeometry.RingedSite.over`, which is Stacks 04IX; no notion is
introduced here.  Both predicates carry the sheafification hypotheses of Mathlib's
`SheafOfModules.GeneratingSections`, which the statements below therefore also carry; they are
hypotheses of that existing construction, not finiteness conditions.

Restriction of generating sections is Mathlib's `SheafOfModules.GeneratingSections.map`, whose
colimit-preservation hypothesis on restriction between slice sites is
`DCAG.SheafOfModules.overMap_preservesColimits`.  That hypothesis is the whole reason this
file is not formal: Mathlib knows `SheafOfModules.overMap` to be a left adjoint only when the
site has pullbacks.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u v w

section Restriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Generating global sections of the restriction of `M` to `U` restrict, along an arrow
`f : V ⟶ U`, to generating global sections of the restriction of `M` to `V`.  The index type is
unchanged. -/
noncomputable def generatingSectionsOverMap (M : SheafOfModules.{w} R) {V U : C} (f : V ⟶ U)
    (σ : (M.over U).GeneratingSections) : (M.over V).GeneratingSections := by
  have : HasSheafify (J.over V) AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : PreservesColimitsOfSize.{w, w} (SheafOfModules.overMap.{w} R f) :=
    overMap_preservesColimits R f
  exact SheafOfModules.GeneratingSections.equivOfIso
    ((SheafOfModules.overFunctorMap R f).app M)
    (σ.map (SheafOfModules.overMap R f) (SheafOfModules.overMapUnitIso f).symm)

@[simp]
theorem generatingSectionsOverMap_I (M : SheafOfModules.{w} R) {V U : C} (f : V ⟶ U)
    (σ : (M.over U).GeneratingSections) : (generatingSectionsOverMap M f σ).I = σ.I := rfl

/-- **Local generation by `r` sections descends from a covering family.** -/
theorem isLocallyGeneratedByOnSite_of_coversTop (M : SheafOfModules.{w} R) (r : ℕ)
    {I : Type*} (U : I → C) (hU : J.CoversTop U)
    (hM : ∀ i, ∃ σ : (M.over (U i)).GeneratingSections, Nonempty (σ.I ≃ Fin r)) :
    SheafOfModules.IsLocallyGeneratedByOnSite M r := by
  intro W
  refine ⟨⟨Sieve.ofObjects U W, hU W⟩, ?_⟩
  intro V f hf
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff U f).mp hf
  obtain ⟨σ, hr⟩ := hM i
  exact ⟨generatingSectionsOverMap M g σ, hr⟩

end Restriction

end DCAG.SheafOfModules

end

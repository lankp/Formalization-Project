/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/FinitePresentationOfSummands.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/FlatFinitelyPresentedSummands.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/FlatnessOfFiniteFreeSummands.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
FlatnessOfFiniteFreeSummandsGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/IteratedSliceFiniteFreeSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on flatness and
finite presentation of five files, in one generality; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Truncations
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FlatFiniteFreeSummand
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Direct summands of finite free modules are flat and of finite presentation

Let `(C, O)` be a ringed site. A direct summand of a finite free `O`-module is flat and of finite
presentation. Conversely, a flat module of finite presentation is locally a direct summand of a
finite free module (Tag 08FD). So the terms of a strictly perfect complex are flat, and a strictly
perfect complex is K-flat.

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_of_isDirectSummandOfFiniteFree`
* `DCAG.SheafOfModules.isFlat_of_isDirectSummandOfFiniteFree`,
  `DCAG.SheafOfModules.isFlat_X_of_isStrictlyPerfect`
* `DCAG.SheafOfModules.exists_coveringSieve_isDirectSummandOfFiniteFree`,
  `DCAG.SheafOfModules.exists_coveringSieve_isDirectSummandOfFiniteFree_overMap`: flat modules of
  finite presentation on `C` and on `C/U`.
* `DCAG.SheafOfModules.kFlat_over_of_isStrictlyPerfect`

## References

* [Stacks Project, Tag 08FD](https://stacks.math.columbia.edu/tag/08FD)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w

namespace DCAG.SheafOfModules

/-! ### Finite presentation -/

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A direct summand of a finite free module is of finite presentation. -/
theorem isFinitePresentation_of_isDirectSummandOfFiniteFree (R : Sheaf J RingCat.{w})
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ T : C, HasSheafify (J.over T) AddCommGrpCat.{w}]
    [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (F : _root_.SheafOfModules.{w} R) (hF : IsDirectSummandOfFiniteFree R F) :
    F.IsFinitePresentation := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free R F).1 hF
  obtain ⟨p, _⟩ := exists_isFinite_presentation_of_retract i r hir
  exact SliceFinite.isFinitePresentation_of_presentation p

/-- A flat module of finite presentation is locally a direct summand of a finite free module. -/
theorem exists_coveringSieve_isDirectSummandOfFiniteFree
    [J.HasSheafCompose (forget₂ CommRingCat.{max v w} RingCat.{max v w})]
    [HasWeakSheafify J AddCommGrpCat.{max v w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max v w}]
    [∀ T : C, HasSheafify (J.over T) AddCommGrpCat.{max v w}]
    [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{max v w}]
    (O : Sheaf J CommRingCat.{max v w})
    (F : _root_.SheafOfModules.{max v w} (commRingSheafToRingSheaf O))
    [F.IsFinitePresentation] (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ {V : C} (f : V ⟶ U), S f →
      IsDirectSummandOfFiniteFree ((commRingSheafToRingSheaf O).over V) (F.over V) := by
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_retract_free O F hF U
  refine ⟨S, hS, fun f hf ↦ ?_⟩
  obtain ⟨I, _, i, r, hir⟩ := h f hf
  exact .of_retract ⟨i, r, hir⟩ (.free I)

/-- Let `F` be a flat module of finite presentation on `C/U`. Every object of `C/U` has a covering
by objects `W ⟶ U` such that the restriction of `F` to `C/W` is a direct summand of a finite free
module. -/
theorem exists_coveringSieve_isDirectSummandOfFiniteFree_overMap
    [∀ T : C, HasSheafify (J.over T) AddCommGrpCat.{max u v}]
    [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [∀ T : C, (J.over T).HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
    (U : C) (O : Sheaf J CommRingCat.{max u v})
    (F : _root_.SheafOfModules.{max u v} (commRingSheafToRingSheaf (O.over U)))
    [F.IsFinitePresentation] (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) (W₀ : Over U) :
    ∃ S : Sieve W₀, S ∈ (J.over U) W₀ ∧ ∀ {W : Over U} (g : W ⟶ W₀), S g →
      IsDirectSummandOfFiniteFree ((commRingSheafToRingSheaf O).over W.left)
        ((SheafOfModules.overMap.{max u v} (commRingSheafToRingSheaf O) W.hom).obj F) := by
  have (T : Over U) : HasSheafify ((J.over U).over T) AddCommGrpCat.{max u v} :=
    iteratedSliceHasSheafify _ T
  have (T : Over U) : ((J.over U).over T).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    iteratedSliceWEqualsLocallyBijective _ T
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_isDirectSummandOfFiniteFree (O.over U) F hF W₀
  refine ⟨S, hS, fun {W} g hg ↦ ?_⟩
  let e := sliceEquiv (commRingSheafToRingSheaf O) U W
  refine .of_iso _ (e.unitIso.app _ ≪≫ e.inverse.mapIso
    ((sliceEquivOverMapFunctorIso (commRingSheafToRingSheaf O) U W).app F)) ?_
  exact SheafOfModules.isDirectSummandOfFiniteFree_map e.inverse
    (e.inverse.mapIso (sliceEquivUnitIso (commRingSheafToRingSheaf O) U W).symm ≪≫
      (e.unitIso.app _).symm) _ (h g hg)

end

/-! ### Flatness -/

section

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {Y : RingedSite.{u, v, w}} [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A direct summand of a finite free module is flat. -/
theorem isFlat_of_isDirectSummandOfFiniteFree (F : _root_.SheafOfModules.{w} (ringSheaf Y.O))
    (hF : IsDirectSummandOfFiniteFree (ringSheaf Y.O) F) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O) F := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free (ringSheaf Y.O) F).1 hF
  exact FlatRetract.isFlat_of_retract Y.O i r hir (FlatColimits.isFlat_coproduct_finite Y.O
    (fun _ ↦ _root_.SheafOfModules.unit (ringSheaf Y.O)) fun _ ↦ isFlat_unit Y.O)

/-- The terms of a strictly perfect complex are flat. -/
theorem isFlat_X_of_isStrictlyPerfect
    {P : CochainComplex (_root_.SheafOfModules.{w} (ringSheaf Y.O)) ℤ}
    (hP : IsStrictlyPerfect (ringSheaf Y.O) P) (i : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O) (P.X i) :=
  isFlat_of_isDirectSummandOfFiniteFree (P.X i) (hP.termDirectSummand i)

/-- A strictly perfect complex of modules on `C/V` is K-flat. -/
theorem kFlat_over_of_isStrictlyPerfect (X : RingedSite.{u, v, max u v})
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{max u v}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] (V : X.C)
    (P : CochainComplex (_root_.SheafOfModules.{max u v} ((ringSheaf X.O).over V)) ℤ)
    (hP : IsStrictlyPerfect ((ringSheaf X.O).over V) P) : IsKFlat (X.O.over V) P := by
  obtain ⟨_, r, hr⟩ := hP.exists_isZero_X
  exact kFlat_of_boundedAbove_of_flat (X.O.over V) P
    ⟨r, (CochainComplex.isStrictlyLE_iff P r).2 fun i hi ↦ hr i (Or.inr hi)⟩
    fun i ↦ isFlat_X_of_isStrictlyPerfect (Y := X.over V) hP i

end

end DCAG.SheafOfModules

end

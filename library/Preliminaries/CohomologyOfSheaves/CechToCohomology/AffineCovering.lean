/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/AffineCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Čech cohomology of a covering by affine opens

A covering of an open subset of a scheme whose finite intersections are all affine computes the
cohomology of a quasi-coherent module. This is the combination of the Čech-to-cohomology
comparison for an acyclic covering with Serre vanishing on an affine open, and it is the form in
which both are usable outside the Čech machinery.

The two inputs are stated in different categories, and reconciling them is the whole content of
this file. The comparison takes its acyclicity hypothesis as the vanishing of the higher right
derived functors of *module-valued* sections `SheafOfModules.evaluation`, whose values are
modules over the ring of sections of the structure sheaf; Serre vanishing is stated for the
abelian-group-valued cohomology `Hgroup`, the right derived functors of the composite of
`SheafOfModules.toSheaf` with sections. The two agree: the comparison
`DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso` of Stacks 01F1 identifies
the underlying abelian group of the first with the second, and forgetting the module structure is
a faithful functor, so it reflects vanishing.

## Main results

* `DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup` — the
  acyclicity hypothesis of Stacks 01ET is the vanishing of `Hgroup`.

## References

* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.Cohomology.CechAcyclic

/-! ### The acyclicity hypothesis from abelian-group cohomology -/

section Hgroup

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} O)]

/-- **The two spellings of the cohomology of a sheaf of modules over an open subset vanish
together.** They are the right derived functors of `SheafOfModules.evaluation`, with values in
modules over `O(V)`, and the right derived functors `Hgroup` of the underlying
abelian-group-valued sections. The comparison of Stacks 01F1 part (1) identifies the first, after
forgetting the module structure, with the second; the forgetful functor to abelian groups is
additive, so it preserves vanishing, and faithful, so it reflects it. -/
theorem isZero_rightDerived_evaluation_iff_isZero_Hgroup (V : Opens X) (n : ℕ)
    (F : SheafOfModules.{u} O) :
    IsZero (((SheafOfModules.evaluation.{u} O (op V)).rightDerived n).obj F) ↔
      IsZero (Hgroup O V n F) := by
  constructor
  · exact fun h => IsZero.of_iso
      (Functor.map_isZero (forget₂ (ModuleCat.{u} (O.obj.obj (op V))) AddCommGrpCat.{u}) h)
      ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso O V n).app F).symm
  · intro h
    have hforget : IsZero ((forget₂ (ModuleCat.{u} (O.obj.obj (op V))) AddCommGrpCat.{u}).obj
        (((SheafOfModules.evaluation.{u} O (op V)).rightDerived n).obj F)) :=
      h.of_iso ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso O V n).app F)
    exact (IsZero.iff_id_eq_zero _).2 (Functor.map_injective
      (forget₂ (ModuleCat.{u} (O.obj.obj (op V))) AddCommGrpCat.{u}) (hforget.eq_of_tgt _ _))

end Hgroup

end DCAG.Cohomology.CechAcyclic

end

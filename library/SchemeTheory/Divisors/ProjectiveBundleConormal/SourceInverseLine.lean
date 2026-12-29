/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/SourceInverseLine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonComp
public import Preliminaries.SheavesOfModules.ProjectiveBundleConormal.CanonicalMap
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChange
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import Preliminaries.SheavesOfModules.InvertibleQuotient.KernelBaseChange
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraiding
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerConstraints
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.GradedSections.Braided
public import Preliminaries.SheavesOfModules.Invertible
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.ProjectiveBundle.SectionsBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.TensorPowers.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import Preliminaries.Categories.Monoidal.Reseat
public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridgeSuccIso
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjTheta.PowerCompareAgreement

/-!
# The two conjugators of the re-seating, and the snake, for Tag 0B3V's inverse-line factor

The inverse-line factor `hinv` of the source coherence of Tag 0B3V's base-change square — the
hypothesis of `DCAG.ProjectiveBundleConormal.sourceCoherence` — is an equality of two
composites of comparisons of tensor inverses, and
`StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SourceCoherence` records that proving it
asks for each factor to be *pinned* against an evaluation pairing, in the left single-tensor form
of `StacksFrontier.AlgebraicGeometry.ProjBundleInverseBaseChange.InvIsoLeftPin`.

Three of those factors are `DCAG.TensorPowers.TensorInverse.invIso` at a transported inverse,
and their only pin, `DCAG.TensorPowers.TensorInverse.tensorHom_comp_mulIso_ofIso`, is stated
over `DCAG.SheafInternalHom.monoidalCategory`, while the rest of the assembly — the pin of
`DCAG.ProjectiveBundleConormal.schemePullbackCompIso`, that of
`inverseTwistBundleBaseChangeIso`, and every `⊗ₘ` of the conormal construction — is stated over
`SheafOfModules.monoidalCategorySheafTensor`. The two structures are one re-seating apart
(`SheafOfModules.monoidalCategorySheafTensor_eq_reseat`, by `rfl`), so the discrepancy is a
conjugation by the re-seating's two comparisons, and `tensorHom_comp_mulIso_ofIso` additionally
asks for the snake identity of its *source* inverse.

**This file supplies those inputs.** Each had been asserted in prose in a sibling docstring and
was not a declaration anywhere; two of them were recorded there as new monoidal algebra, and
neither is.

## Main results

* `CategoryTheory.MonoidalCategory.reseat_tensorHom`: the tensor product of two morphisms in a
  re-seated monoidal structure is the given one conjugated by `reseatIso`. One
  `CategoryTheory.MonoidalCategory.tensorHom_def` on top of `reseat_whiskerLeft` and
  `reseat_whiskerRight`.

## What is still owed

The three pins themselves, and the assembly. What the re-seating's own trivialisations have to be
recognised as is `DCAG.ProjectiveBundleConormal.invertibleEvaluation` on one side and the
pulled-back pairing of
`DCAG.ProjectiveBundleConormal.schemePullbackCompIso_tensorHom_comp_pullbackPairing` on the
other, and **that recognition cannot be taken by `rw` or `simp`.** A goal naming
both `AlgebraicGeometry.Scheme.Modules` and
`SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf _)` under a
`⊗` is not type-correct at `implicit` transparency, which is where `rw` and `simp` work; the
tactic reports the mismatch on `MonoidalCategoryStruct.tensorObj`. Each such recognition has
therefore to be taken either in term mode, by `congrArg` against the two conjugator equations
above, or as a hypothesis generated by unification from `reseat_pin` applied to the concrete
data — which is why `reseat_pin` takes the two re-seated pairings as implicit arguments and their
descriptions as hypotheses.

**The braiding relation for
`DCAG.ProjBundleInverseBaseChange.pullbackTensorInverse` — the second hypothesis of
`tensorHom_comp_mulIso_ofIso_braided` at the pulled-back inverse — is not owed, because the left
pin is not the one to take.** It would reduce to Tag 01CD's comparison commuting with the
braiding (`DCAG.PullbackTensorCoherence.pullbackTensorComparison_braiding`, stated over
`DCAG.SheafOfModules.Strict.braidedCategory`) across the conjugation by
`AlgebraicGeometry.SheafOfModules.tensorIso` that `pullbackTensorIso` carries, and that crossing
is unpaid. The right pin `DCAG.TensorPowers.TensorInverse.pin_invIso_ofIso` asks for the snake
of its *target* instead of its source, and the target of every one of Tag 0B3V's inverse-line
factors is a plain `DCAG.ProjBundleInverseBaseChange.negOneTensorInverse`, whose snake follows
from `negOneMulIso_eq_braiding` above. See
`StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.InverseLineFactor`, where that snake and
the pin built on it are proved, together with the term-mode route out of the recognition
obstacle recorded just above.

**No `@[stacks 0B3V]` attribute is attached**: nothing here states the
clause, and the objects of the clause appear only as the source of a conjugation.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : C ⥤ C ⥤ C} {U : C}

/-- **The tensor product of two morphisms in a re-seated monoidal structure**, conjugated back to
the given one by `CategoryTheory.MonoidalCategory.reseatIso`.

This is `reseat_whiskerRight` and `reseat_whiskerLeft` composed, the two conjugating factors
meeting in the middle, and one `CategoryTheory.MonoidalCategory.tensorHom_def` to read the
composite as a single tensor product. -/
theorem reseat_tensorHom (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) {A B D E : C}
    (f : A ⟶ B) (k : D ⟶ E) :
    @MonoidalCategoryStruct.tensorHom C _ (reseat e ε).toMonoidalCategoryStruct _ _ _ _ f k =
      (reseatIso e A D).inv ≫ (f ⊗ₘ k) ≫ (reseatIso e B E).hom := by
  change (T.map f).app D ≫ (T.obj B).map k = _
  rw [reseat_whiskerRight e f D, reseat_whiskerLeft e B k]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]

end CategoryTheory.MonoidalCategory

end

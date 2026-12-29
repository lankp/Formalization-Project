/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechSpectralSequence/SequenceAndSecondPage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf

/-!
# The Čech-to-cohomology spectral sequence of a covering: the sequence and its second page

Let `X` be a space, `O` a sheaf of rings on `X`, and `𝒰` an indexed open covering of an open
`U ⊆ X`.  [Stacks, Tag 01ES] asks for a first-quadrant `E₂` cohomological spectral sequence,
functorial in the sheaf `F` of `O`-modules, whose second page is `Ȟ^p(𝒰, R^q i(F))` and which
abuts to `H^{p+q}(U, F)`.  This file supplies the first two of those three items: the functor
and the identification of its second page.  **The abutment is not here**, and nothing in this
file carries the tag `01ES`.

The input the general machinery of
`StacksFrontier/Algebra/Homology/SpectralSequence/FirstQuadrantDoubleComplex.lean` is waiting for is
the Čech double complex of an injective resolution,
```
K^{i,j}(F) = Č^j(𝒰, I^i(F)),
```
with the **resolution degree outer and the Čech degree inner**.  That orientation is forced: the
second spectral sequence of a double complex has `''E_2^{p,q} = H^p_{II}(H^q_I(K^{•,•}))`, and
`H^q_I` is homology in the *first* (outer) index, so it is the resolution degree that has to be
differentiated first if `''E_2^{p,q}` is to come out as Čech cohomology of a derived functor.
Both indices are extended by zero from `ℕ` to `ℤ`, in the inner direction after the Čech complex
functor and in the outer direction after the resolution, which is what makes the first-quadrant
vanishing of `H^p_{II}(H^q_I(-))` immediate.

An injective resolution is functorial in the sheaf only up to homotopy, so `cechDouble` is not a
functor.  What it is is the object part of a functor up to filtered homotopy, which is exactly the
input of `HomologicalComplex₂.e₂FunctorOfHomotopyClasses`; the bridge from an honest homotopy in
the outer direction to the `FilteredHomotopy₂` that engine asks for is
`HomologicalComplex₂.filteredHomotopy₂_of_homotopy` below, and it is where the index orientation
pays off: a homotopy in the outer direction has components of degree `(-1, 0)`, which preserve the
filtration of the total complex by the *second* coordinate on the nose.

## Main results

* `DCAG.Cohomology.CechSpectral.cechDoubleXIso`: `K^{i,j}(F) = Č^j(𝒰, I^i(F))`, which records
  the index orientation.
* `DCAG.Cohomology.CechSpectral.isZero_homologyIIHomologyI_cechDouble`: the first-quadrant
  vanishing of `H^p_{II}(H^q_I(K^{•,•}(F)))`.

## Implementation notes

The existence of enough injectives, of sheafification for abelian presheaves and of the
description of the maps inverted by it are taken as hypotheses in the module universe
`max u r v w`, as in [Stacks, Tag 01ER]; `SheafOfModules.enoughInjectives`
`_opens` and its two companions in
`library/Preliminaries/ModulesOnSites/Sheaf/GrothendieckAbelian.lean` discharge all three, so
this is not a restriction, only a way of not fixing the proof of abelianness inside these
definitions.

`CategoryTheory.SpectralSequence.natRestrictE₂Comp` is what converts the index type from `ℤ × ℤ`
to `ℕ × ℕ`.  `DCAG.Cohomology.CechSpectral.totalE₂SpectralSequenceNat₂Functor` cannot be
used: its first-quadrant hypothesis is
quantified over *every* double complex over the ambient category, which
`HomologicalComplex₂.not_forall_isFirstQuadrant` shows is unsatisfiable.

## References

* [Stacks Project, Tag 0130](https://stacks.math.columbia.edu/tag/0130)
* [Stacks Project, Tag 01EJ](https://stacks.math.columbia.edu/tag/01EJ)
* [Stacks Project, Tag 01ER](https://stacks.math.columbia.edu/tag/01ER)
* [Stacks Project, Tag 01ES](https://stacks.math.columbia.edu/tag/01ES)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [Preadditive C] [HasZeroObject C]

/-- **Extension by zero preserves limits of any shape the target has.**  Limits of homological
complexes are computed degreewise, and in each degree the extension is either an evaluation or
zero. -/
instance extendFunctor_preservesLimitsOfShape
    (J : Type*) [Category* J] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ fun i' => by
    by_cases h : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := h
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
      rw [Functor.isZero_iff]
      exact fun K => K.isZero_extend_X e i' (by tauto)

/-- **Extension by zero preserves colimits of any shape the target has.** -/
instance extendFunctor_preservesColimitsOfShape
    (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i' => by
    by_cases h : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := h
      exact preservesColimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · refine Functor.preservesColimitsOfShape_of_isZero _ ?_ _
      rw [Functor.isZero_iff]
      exact fun K => K.isZero_extend_X e i' (by tauto)

/-- Extension by zero along a complex-shape embedding preserves finite limits. -/
instance extendFunctor_preservesFiniteLimits [HasFiniteLimits C] :
    PreservesFiniteLimits (e.extendFunctor C) :=
  ⟨by intros; infer_instance⟩

/-- Extension by zero along a complex-shape embedding preserves finite colimits. -/
instance extendFunctor_preservesFiniteColimits [HasFiniteColimits C] :
    PreservesFiniteColimits (e.extendFunctor C) :=
  ⟨by intros; infer_instance⟩

end ComplexShape.Embedding

end

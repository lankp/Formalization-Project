/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/ModuleRightDerivedLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleInverseLimitFunctor.MittagLefflerPrefix
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.Tactic
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.InverseLimit
public import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution

/-!
# The derived inverse limit of modules as a derived limit, and its Milnor sequence

An object of the derived category of compatible modules over an inverse system of rings
`A : ℕᵒᵖ ⥤ RingCat` determines an inverse system in the derived category of modules over `lim A`.
The right-derived inverse-limit functor of
`StacksFrontier.Homology.DerivedCategory.InverseSystem.ModuleInverseLimitFunctor` is a derived limit
of that system: its value sits in the canonical distinguished triangle whose other two vertices
are the product of the terms and whose middle morphism is `1 - shift`. Taking cohomology of that
triangle gives, in each degree, the Milnor short exact sequence
`0 ⟶ R¹ lim H^(p-1)(Kₙ) ⟶ H^p(R lim K) ⟶ lim H^p(Kₙ) ⟶ 0`.

## Implementation notes

The derived module diagram is obtained by applying the limit-ring module-diagram functor to a
chosen representative complex and then evaluating at each index. The predicate
`CategoryTheory.Pretriangulated.IsDerivedLimit` records the whole distinguished triangle,
including the prescribed difference map on the product. Existence of the right-derived functor is
supplied by Tag 091D, whose acyclic replacements also give the degreewise short exact sequences
that model the triangle at complex level; exactness of countable products in `ModuleCat` and the
compatibility of `Q` with those products (Tag 07KC) transport the model into `D(lim A)`.

Homology in the category of compatible module systems is compared naturally with termwise
homology after restriction to the inverse-limit ring. These comparisons identify the difference
maps on the relevant products, after which the two maps of the short exact sequence are the
cokernel descent of the connecting morphism and the kernel lift of the next map in the long
exact cohomology sequence. The general form of the Milnor sequence for an abstract derived limit
is `DerivedCategory.isDerivedLimit_homology_shortExact`.

## References

* [Stacks Project, Tag 0CQD](https://stacks.math.columbia.edu/tag/0CQD)
* [Stacks Project, Tag 0CQE](https://stacks.math.columbia.edu/tag/0CQE)
* [Stacks Project, Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
-/
section

@[expose] public noncomputable section

end

end

section

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated

namespace ModuleRightDerivedLimit

attribute [local instance] HasDerivedCategory.standard

universe u v

/-- Restriction of scalars along a ring homomorphism preserves homology. -/
public lemma restrictScalars_preservesHomology {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) : (ModuleCat.restrictScalars.{v} f).PreservesHomology := by
  apply ((Functor.exact_tfae (ModuleCat.restrictScalars.{v} f)).out 2 3).mp
  intro T hT
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  assumption

end ModuleRightDerivedLimit

end

end
section

@[expose] public noncomputable section

end

end

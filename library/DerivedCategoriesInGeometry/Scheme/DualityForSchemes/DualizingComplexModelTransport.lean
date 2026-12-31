/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingComplexModelTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic

/-!
# Dualizing complexes at the two models of the derived category

A complex of `𝒪_X`-modules is a dualizing complex at the standard model of the derived category if
and only if it is one at the locally small model.

## Main results

* `DCAG.Duality.isDualizingComplex_standard_iff_locallySmall`: the equivalence.
* `DCAG.Duality.IsDualizingComplex.standard_of_locallySmall`,
  `DCAG.Duality.IsDualizingComplex.locallySmall_of_standard`: the two implications.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u w z

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- An object of the standard derived category is a dualizing complex if and only if its image in
the locally small one is. -/
theorem isDualizingComplex_standard_iff_locallySmall
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    @IsDualizingComplex X _ (HasDerivedCategory.standard _) K ↔
      IsDualizingComplex ((Scheme.Modules.derivedModelEquiv X).functor.obj K) :=
  (isDualizingComplex_modelEquiv_iff _ _ K).symm

/-- An object of the standard derived category is a dualizing complex if its image in the locally
small one is. -/
theorem IsDualizingComplex.standard_of_locallySmall
    {K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)}
    (h : IsDualizingComplex ((Scheme.Modules.derivedModelEquiv X).functor.obj K)) :
    @IsDualizingComplex X _ (HasDerivedCategory.standard _) K :=
  (isDualizingComplex_standard_iff_locallySmall K).2 h

/-- The image of a dualizing complex in the locally small derived category is a dualizing complex.
-/
theorem IsDualizingComplex.locallySmall_of_standard
    {K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)}
    (h : @IsDualizingComplex X _ (HasDerivedCategory.standard _) K) :
    IsDualizingComplex ((Scheme.Modules.derivedModelEquiv X).functor.obj K) :=
  (isDualizingComplex_standard_iff_locallySmall K).1 h

end DCAG.Duality

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/ModuleKFlatComparison/TensorModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Monoidal.LargeUniverse
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse

/-!
# Derived tensor products of inverse systems of modules

For an inverse system of commutative rings, the derived category of compatible module systems
has a canonical derived tensor product. A componentwise K-flat representative computes it
as the entire pointwise total-tensor system, including the induced transition maps.

## Main results

* `ModuleSystemKFlatComparison.derivedTensorProduct`: existence of the canonical derived tensor
  product of inverse systems of modules.

## Implementation notes

An inverse system of commutative rings is represented by a functor from `ℕᵒᵖ`. Compatibility with
the functor to the derived category at an index is recorded by an isomorphism after choosing a
representative whose component there is K-flat. When every component is K-flat, these are the
evaluations of one natural comparison in the derived category of systems. Its model is the
total complex of `systemTensor`, whose transition maps tensor the two semilinear transition
maps. The total-complex evaluation comparison is fixed on every homogeneous summand.
The ring and module universes are independent; modules use `max u v`, as for K-flatness.
Source index `n + 1` is represented by Lean index `n`.

## References

* [Stacks Project, Tag 091H](https://stacks.math.columbia.edu/tag/091H)
-/

/-! ### The concrete pointwise tensor model and the derived tensor datum -/

open DCAG.HomologyColimit

section Definitions

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite

universe u v w

open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

attribute [local instance] HasDerivedCategory.standard

namespace ModuleSystemKFlatComparison

section TensorModel

variable (A : ℕᵒᵖ ⥤ CommRingCat.{u})

/-- The ring of sections of `A ⋙ forget₂ CommRingCat RingCat` at `n` is commutative. -/
noncomputable instance commRingObjForget₂ (n : ℕᵒᵖ) :
    CommRing ((A ⋙ forget₂ CommRingCat RingCat).obj n) :=
  inferInstanceAs (CommRing (A.obj n))

end TensorModel

end ModuleSystemKFlatComparison
end

end Definitions

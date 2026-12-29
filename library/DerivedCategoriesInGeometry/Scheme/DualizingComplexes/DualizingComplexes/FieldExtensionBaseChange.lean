/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/FieldExtensionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.FieldExtensionBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.ProjectiveComparison
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.RepresentativeDiagonal
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedTheta
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedBelowCase
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.PerfectAndCurrying
public import Preliminaries.MoreOnAlgebra.Perfect.SystemDuality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.Homothety
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.EndomorphismUnit
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange

/-!
# Base change of a dualizing complex along an extension of fields

Let `k ⊆ K` be an extension of fields and let `A` be a `k`-algebra of finite type.  For every
dualizing complex `ω` for `A` the derived base change `ω ⊗_A^L A_K` is a dualizing complex for
`A_K = K ⊗_k A`.

## Main results

* `Dualizing.isDualizingComplex_single_self_field` — a field in degree zero is a dualizing
  complex for itself.

## Implementation notes

The three defining conditions of `Dualizing.IsDualizingComplex` are checked one at a time for the
base change along `A → A_K`, a flat map because `K` is flat over `k`.

Finiteness of the cohomology modules is `Dualizing.finiteCohomology_extendScalars` and the
homothety condition is `Dualizing.homothetyQuasiIso_extendScalars_of_flat`; both hold for an
arbitrary flat extension of scalars of Noetherian rings and so need nothing of the present
situation beyond flatness.

Finite injective dimension is `Dualizing.finiteInjectiveDimension_mapDerivedCategory`, whose
hypothesis is that extension of scalars carries an injective `A`-module to an `A_K`-module of
finite injective dimension.  That is
`Module.exists_hasInjectiveDimensionLE_tensorProduct_fieldExtension`, and it is the only place
where the field hypothesis on `k` and `K` and the finite type hypothesis on `A` are used: writing
`A` as a quotient of a polynomial algebra `P = k[x_1, …, x_n]`, an injective `A`-module is a
retract of `Hom_P(A, E)` for a suitable injective `P`-module `E`, flat base change identifies
`A_K ⊗_A Hom_P(A, E)` with `Hom_{P_K}(A_K, P_K ⊗_P E)`, and `P_K = K[x_1, …, x_n]` is regular of
global dimension `n`, which bounds the injective dimension by `n`.

Derived base change is read at
`CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars`; for a flat map it agrees
with the derived functor of termwise extension of scalars by
`Dualizing.flatDerivedExtensionTotalIso`, both being left derived functors of termwise extension
of scalars.

The base change is written `K ⊗_k A` with structure map `Algebra.TensorProduct.includeRight`, the
orientation in which this library states flat base change; the source writes `A ⊗_k K`.

### No projection-formula hypothesis is carried

An earlier form of this result went through the flat-base-change map for `φ^!` of [stacks 0BZN]
and therefore carried the projection-formula compatibility `Dualizing.KFlatAlgebraActionEq` of
[stacks 0E2A].  Checking the three conditions directly avoids `φ^!` altogether, so no such
hypothesis appears.

## References

* [Stacks Project, Tag 0E0P](https://stacks.math.columbia.edu/tag/0E0P)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local implicit_reducible]
  extensionOfScalarsComplexGeneral extensionOfScalarsComplex

universe u

namespace Dualizing

/-- A field placed in degree zero is a dualizing complex for itself: every module over a field is
injective, so the field has injective dimension zero over itself. -/
theorem isDualizingComplex_single_self_field (k : Type u) [Field k] :
    IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) := by
  rw [isDualizingComplex_single_self_iff]
  refine ⟨0, ?_⟩
  rw [← CategoryTheory.injective_iff_hasInjectiveDimensionLE_zero]
  let : Module.Injective k k := Module.injective_of_isSemisimpleRing k _
  exact Module.injective_object_of_injective_module k k

end Dualizing

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/CechFormula/Flatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.CommutativeAlgebra.Cech.Substrate

/-!
# Flat modules and the derived tensor product of a localization

For a flat `A`-module `M` and an object `X` of `D(A)` the cohomology of `M[0] ⊗^L_A X` in degree `i`
is `M ⊗_A H^i(X)`. For a localization `M = A_g` this says that `A_g ⊗^L_A X` vanishes exactly if
every class in the cohomology of `X` is killed by a power of `g`. The Čech formula for local
cohomology uses this ([Stacks, Tag 0A6R]).

The lemmas are stated for an arbitrary `CochainComplex.DerivedTensor.DerivedTensorProductGeneral`
and an independent universe of modules.

## Main results

* `DCAG.LocalCohomology.CechFormula.flatTensorHomologyIso` — a flat module tensors cohomology
  degreewise.

## References

* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.LocalCohomology.CechFormula

open CochainComplex.DerivedTensor
open Dualizing.Coreflection (isZero_iff_homology)

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

/-- A complex concentrated in one degree on a flat module is K-flat. -/
theorem single_isKFlat {A : Type u} [CommRing A]
    (M : ModuleCat.{max u v} A) [Module.Flat A M] (n : ℤ) :
    ((CochainComplex.singleFunctor (ModuleCat.{max u v} A) n).obj M).KFlat := by
  let K := (CochainComplex.singleFunctor (ModuleCat.{max u v} A) n).obj M
  have (i : ℤ) : Module.Flat A (K.X i) := by
    by_cases hi : i = n
    · exact Module.Flat.of_linearEquiv
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) n M i hi).toLinearEquiv
    · exact Module.Flat.of_linearEquiv
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hi).isoZero.toLinearEquiv
  exact CochainComplex.KFlat.kFlat_of_flat K n

/-- Tensoring with a flat module preserves finite limits and finite colimits. -/
theorem flat_tensor_preservesFinite {A : Type u} [CommRing A]
    (M : ModuleCat.{max u v} A) [Module.Flat A M] :
    PreservesFiniteLimits (tensorLeft M) ∧ PreservesFiniteColimits (tensorLeft M) := by
  refine ((Functor.exact_tfae (tensorLeft M)).out 2 4).mp fun S hS => ?_
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.lTensor_exact M hS

/-- Every object of the derived category is represented by a K-flat complex. -/
theorem exists_kFlat_representative {A : Type u} [CommRing A]
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    ∃ K : CochainComplex (ModuleCat.{max u v} A) ℤ,
      K.KFlat ∧ Nonempty (DerivedCategory.Q.obj K ≅ X) := by
  let M := DerivedCategory.Q.objPreimage X
  obtain ⟨K, p, hK, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution M
  exact ⟨K, hK,
    ⟨asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩

/-- **A flat module tensors cohomology degreewise.** For `M` a flat `A`-module, the `i`-th
cohomology of `M[0] ⊗^L_A X` is `M ⊗_A H^i(X)`. Flatness is what makes the derived tensor
product computable term by term: a K-flat representative of `X` may be tensored with `M`
directly, and tensoring with a flat module commutes with taking homology. -/
def flatTensorHomologyIso {A : Type u} [CommRing A]
    (T : DerivedTensorProductGeneral.{u, v} A)
    (M : ModuleCat.{max u v} A) [Module.Flat A M]
    (X : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj
        ((T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj M)).obj X) ≅
      (tensorLeft M).obj ((DerivedCategory.homologyFunctor _ i).obj X) := by
  classical
  refine Classical.choice ?_
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_kFlat_representative X
  refine ⟨?_⟩
  let S := (CochainComplex.singleFunctor (ModuleCat.{max u v} A) 0).obj M
  let F := tensorLeft M
  have := (flat_tensor_preservesFinite M).1
  have := (flat_tensor_preservesFinite M).2
  let c : (T.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj M)).obj X ≅
      DerivedCategory.Q.obj (F.mapHomologicalComplex (.up ℤ) |>.obj K) :=
    ((T.tensor.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)).app X) ≪≫
      (T.tensor.obj (DerivedCategory.Q.obj S)).mapIso e.symm ≪≫
      T.comparison S K (single_isKFlat M 0) hK ≪≫
      DerivedCategory.Q.mapIso (TotalTensorComplex.SingleTensor.singleTensorIso M K)
  exact (DerivedCategory.homologyFunctor _ i).mapIso c ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫ (K.sc i).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors _ i).app K).symm ≪≫
    F.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e)

end DCAG.LocalCohomology.CechFormula

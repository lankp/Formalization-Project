/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorLeftPropertyP.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.BimoduleToTensor
public import Preliminaries.DifferentialGradedAlgebra.LeftModule
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyP
public import Preliminaries.Tags.StacksAttribute

/-!
# Bimodules whose tensor product preserves quasi-isomorphisms

Let `N` be a differential graded `(A, B)`-bimodule such that `- ⊗_A N` preserves quasi-isomorphisms,
for example one with property (P) as a left `A`-module. Then `M ⊗_A^𝐋 N → M ⊗_A N` is an isomorphism
for all `M`.

## Main definitions

* `DifferentialGraded.Bimodule.TensorPreservesQuasiIso`: the functor `- ⊗_A N` preserves
  quasi-isomorphisms
* `DifferentialGraded.Bimodule.derivedTensorIsoOfPreservesQuasiIso`: the isomorphism
  `- ⊗_A^𝐋 N ≅ - ⊗_A N`

## Main results

* `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_of_preservesQuasiIso`: the natural
  map is an isomorphism

## References

* [Stacks Project, Tag 0GZ2](https://stacks.math.columbia.edu/tag/0GZ2)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The functor `- ⊗_A N` sends quasi-isomorphisms of differential graded `A`-modules to
quasi-isomorphisms. -/
def TensorPreservesQuasiIso (N : Bimodule A B) : Prop :=
  ∀ {M M' : DifferentialGradedModule A} (f : M ⟶ M'),
    QuasiIso ((forgetToCochainComplex A).map f) →
      QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map f))

/-- If ordinary tensoring with `N` carries a homomorphism `g` of differential graded modules to a
quasi-isomorphism, then the localization of `K(B, d)` inverts the image of the homotopy class of
`g` under tensoring with `N`. -/
theorem isIso_q_map_tensorHomotopyFunctor_map (N : Bimodule A B)
    {M M' : DifferentialGradedModule A} (g : M ⟶ M')
    (hg : QuasiIso ((forgetToCochainComplex B).map ((tensorCompFunctor N).map g))) :
    IsIso ((quasiIsomorphisms B).Q.map
      ((tensorHomotopyFunctor N).map ((toHomotopyCategory A).map g))) := by
  set Q := (quasiIsomorphisms B).Q with hQ
  have h1 : quasiIsomorphisms B ((toHomotopyCategory B).map ((tensorCompFunctor N).map g)) :=
    (quasiIsomorphisms_map_iff B _).2 hg
  have h2 : IsIso (Q.map ((tensorCompFunctor N ⋙ toHomotopyCategory B).map g)) :=
    Localization.inverts Q (quasiIsomorphisms B) _ h1
  have hq : ∀ X, IsIso (Q.map ((tensorCompFunctorQuotientIso N).hom.app X)) := fun X ↦ by
    have : IsIso ((tensorCompFunctorQuotientIso N).hom.app X) := inferInstance
    infer_instance
  have := hq M
  have := hq M'
  have key : IsIso (Q.map ((tensorCompFunctor N ⋙ toHomotopyCategory B).map g ≫
      (tensorCompFunctorQuotientIso N).hom.app M')) := by
    rw [Functor.map_comp]
    infer_instance
  rw [(tensorCompFunctorQuotientIso N).hom.naturality g, Functor.map_comp] at key
  have hfinal : IsIso (Q.map ((toHomotopyCategory A ⋙ tensorHomotopyFunctor N).map g)) :=
    IsIso.of_isIso_comp_left (Q.map ((tensorCompFunctorQuotientIso N).hom.app M)) _
  exact hfinal

/-- If tensoring with `N` preserves quasi-isomorphisms, then tensoring with `N` followed by
localization inverts the quasi-isomorphisms of `K(A, d)`. -/
theorem tensorFunctorToDerivedCategory_isInvertedBy_of_preservesQuasiIso (N : Bimodule A B)
    (h : TensorPreservesQuasiIso N) :
    (quasiIsomorphisms A).IsInvertedBy (tensorFunctorToDerivedCategory N) := by
  intro X Y f hf
  induction f using Quot.inductionOn with
  | _ g => exact isIso_q_map_tensorHomotopyFunctor_map N g (h g (hf g rfl))

/-- If the functor `K(A, d) ⥤ D(B, d)` given by `- ⊗_A N` inverts quasi-isomorphisms, then
`- ⊗_A^𝐋 N → - ⊗_A N` is an isomorphism. -/
theorem isIso_derivedTensorFunctorCounit_of_inverts (N : Bimodule A B)
    (h : (quasiIsomorphisms A).IsInvertedBy (tensorFunctorToDerivedCategory N)) :
    IsIso (derivedTensorFunctorCounit N) :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts (derivedTensorFunctor N)
    (derivedTensorFunctorCounit N) h

/-- If tensoring with `N` carries quasi-isomorphisms of differential graded `A`-modules to
quasi-isomorphisms, then `M ⊗_A^𝐋 N` is computed by `M ⊗_A N`: the comparison
`derivedTensorFunctorCounit N` is an isomorphism of functors. -/
theorem isIso_derivedTensorFunctorCounit_of_preservesQuasiIso (N : Bimodule A B)
    (h : TensorPreservesQuasiIso N) :
    IsIso (derivedTensorFunctorCounit N) :=
  isIso_derivedTensorFunctorCounit_of_inverts N
    (tensorFunctorToDerivedCategory_isInvertedBy_of_preservesQuasiIso N h)

/-- The isomorphism `- ⊗_A^𝐋 N ≅ - ⊗_A N` of functors on `K(A, d)` with values in `D(B, d)` given by
`derivedTensorFunctorCounit N`, when tensoring with `N` preserves quasi-isomorphisms. -/
def derivedTensorIsoOfPreservesQuasiIso (N : Bimodule A B) (h : TensorPreservesQuasiIso N) :
    (quasiIsomorphisms A).Q ⋙ derivedTensorFunctor N ≅ tensorFunctorToDerivedCategory N :=
  haveI := isIso_derivedTensorFunctorCounit_of_preservesQuasiIso N h
  asIso (derivedTensorFunctorCounit N)

end DifferentialGraded.Bimodule

end

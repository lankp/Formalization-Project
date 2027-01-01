/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/RelativelyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs

/-!
# Objects perfect relative to a base ring

Let `R → A` be a flat ring map of finite presentation. An object of `D(A)` is *perfect relative
to `R`* when it is pseudo-coherent over `A` and its restriction of scalars to `R` has finite Tor
dimension.

## Main definitions

* `PseudoCoherence.IsRelativelyPerfect`: objects that are pseudo-coherent over `A` and of finite Tor
  dimension over `R`, for `R → A` flat of finite presentation ([Stacks, Tag 0DHS]).

## References

* [The Stacks Project, Definition 15.85.1 (0DHS)](https://stacks.math.columbia.edu/tag/0DHS)
-/

@[expose] public section

open CategoryTheory

namespace PseudoCoherence

universe u v w

attribute [local instance] HasDerivedCategory.standard

/-- Stacks 0DHS. For a flat, finitely presented ring map `R → A`, an object `K` of `D(A)` is
perfect relative to `R` if it is pseudo-coherent over `A` and its restriction of scalars has
finite Tor dimension over `R`. See also [SGA, 6 III 4.1]. -/
@[stacks 0DHS]
def IsRelativelyPerfect
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    (derivedTensor :
      DerivedCategory (ModuleCat.{max u v w} R) ⥤
        DerivedCategory (ModuleCat.{max u v w} R) ⥤ DerivedCategory (ModuleCat.{max u v w} R))
    (comparison : ∀ M : ModuleCat.{max u v w} R,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj M) ⟶
        (DCAG.TorAmplitude.tensorModuleRight M).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ M : ModuleCat.{max u v w} R,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor
            (ModuleCat.{max u v w} R) 0).obj M)).IsLeftDerivedFunctor
        (comparison M)
        (HomologicalComplex.quasiIso (ModuleCat.{max u v w} R) (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{max u v w} A)) : Prop :=
  DCAG.PseudoCoherence.IsPseudoCoherent K ∧
    DCAG.TorAmplitude.HasFiniteTorDimension derivedTensor comparison isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj K)

end PseudoCoherence

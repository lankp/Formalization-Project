/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/SystemDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.DerivedDual
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.Biduality
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.LeftDual
public import Preliminaries.MoreOnAlgebra.Perfect.Basic

/-!
# Duality for systems of perfect complexes

Let `A` be a ring and let `(Kₙ)` be a system of perfect objects of `D(A)` indexed by `ℕ`, with
derived colimit `K = hocolim Kₙ`. For every object `E` of `D(A)`, derived Hom out of `K` is a
derived inverse limit of the system `E ⊗_A^L Kₙᵛ` of derived tensor products with the duals of the
terms: `RHom_A(K, E) = R lim (E ⊗_A^L Kₙᵛ)`.

## Main definitions

* `DCAG.Perfect.homFunctorOverRing`: derived Hom over `A` into a fixed object, as a
  contravariant functor of the first argument.

## Main results

* `DCAG.Perfect.exists_distinguished_derivedHom_overRing`: derived Hom over `A` carries a
  distinguished triangle in the first variable to the start of a distinguished triangle.

## Implementation notes

Equality with `R lim` is expressed invariantly through
`CategoryTheory.Pretriangulated.IsDerivedLimit`, since a derived limit is determined only up to
non-unique isomorphism. Derived tensor product and derived Hom are the fixed canonical adjunction
of [stacks 0A63], read over the ring itself through `derivedHomAdjunctionOverRing`; the tensor
unit is the ring in degree zero. The identification of `E ⊗ᴸ Kₙᵛ` with `RHom(Kₙ, E)` is the
tensor--Hom comparison of [stacks 07VI], which holds because each `Kₙ` is perfect.

## References

* [Stacks Project, Tag 0BKB](https://stacks.math.columbia.edu/tag/0BKB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.DerivedHom.Model (homComplexFunctorFlip)

universe u v w

namespace DCAG.Perfect

open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]
  [HasDerivedCategory.{w} (ModuleCat.{max u v} A)]

section Proof

set_option backward.isDefEq.respectTransparency false
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

open CochainComplex HomComplex

variable (A : Type u) [CommRing A]
  [HasDerivedCategory.{w} (ModuleCat.{max u v} A)]

/-- Derived Hom over a ring in an independently chosen module universe, into a fixed second
argument, as a contravariant functor of the first. -/
public abbrev homFunctorOverRing
    (E : DerivedCategory (ModuleCat.{max u v} A)) :=
  (CategoryTheory.Functor.curry.obj (derivedHomAdjunctionOverRing A).hom).flip.obj E

/-- Derived Hom over a ring in an independently chosen module universe carries a distinguished
triangle in the first variable to the start of a distinguished triangle. -/
public lemma exists_distinguished_derivedHom_overRing
    (E : DerivedCategory (ModuleCat.{max u v} A))
    (T : Triangle (DerivedCategory (ModuleCat.{max u v} A))) (hT : T ∈ distTriang _) :
    ∃ δ, Triangle.mk ((homFunctorOverRing A E).map T.mor₂.op)
      ((homFunctorOverRing A E).map T.mor₁.op) δ ∈ distTriang _ := by
  let e := derivedScalarEquivalence.{u,v,w} A
  let : e.inverse.CommShift ℤ := by
    dsimp [e, derivedScalarEquivalence, uliftDerivedEquivalence,
      Localization.equivalence, CategoryTheory.Equivalence.mk]
    infer_instance
  let : e.inverse.IsTriangulated := by
    dsimp [e, derivedScalarEquivalence, uliftDerivedEquivalence,
      Localization.equivalence, CategoryTheory.Equivalence.mk]
    infer_instance
  let : e.functor.CommShift ℤ := by
    dsimp [e, derivedScalarEquivalence, uliftDerivedEquivalence,
      Localization.equivalence, CategoryTheory.Equivalence.mk]
    infer_instance
  let : e.functor.IsTriangulated := by
    dsimp [e, derivedScalarEquivalence, uliftDerivedEquivalence,
      Localization.equivalence, CategoryTheory.Equivalence.mk]
    infer_instance
  obtain ⟨δ, hδ⟩ := exists_distinguished_derivedHom
    (derivedHomAdjunctionULift (R := A)) (e.inverse.obj E)
    (e.inverse.mapTriangle.obj T) (e.inverse.map_distinguished T hT)
  refine ⟨e.functor.map δ ≫ (e.functor.commShiftIso (1 : ℤ)).hom.app _, ?_⟩
  convert e.functor.map_distinguished _ hδ using 1
  dsimp [homFunctorOverRing, derivedHomAdjunctionOverRing,
    DerivedHomAdjunction.transport, DerivedHomAdjunction.transportHom,
    derivedHomFunctor]
  simp only [CategoryTheory.Functor.map_id]
  rfl

end Proof

end DCAG.Perfect

end

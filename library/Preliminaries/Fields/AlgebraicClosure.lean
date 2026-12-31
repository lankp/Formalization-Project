/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/FieldTheory/AlgebraicClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the docstrings;
the proofs.
-/
module

public import Preliminaries.Fields.MvRatFunc.Algebra
import Preliminaries.CommutativeAlgebra.Finiteness.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The algebraic closure of a field in an extension

## Main definitions

* `IsAlgClosedIn`: the field `F` is algebraically closed in `E`.

## Main results

* `finiteDimensional_algebraicClosure_of_essFiniteType`: in a finitely generated extension the
  algebraic closure is finite.

## References

* [Stacks Project, Tag 037I](https://stacks.math.columbia.edu/tag/037I)
* [Stacks Project, Tag 037J](https://stacks.math.columbia.edu/tag/037J)
-/

@[expose] public section

add_to_stacks 037I "(1)" algebraicClosure
add_to_stacks 037I "(1), correctness" mem_algebraicClosure_iff

instance (F E : Type*) [Field F] [Field E] [Algebra F E] [IsAlgClosed E] :
    IsAlgClosed (algebraicClosure F E) :=
  (algebraicClosure.isAlgClosure F E).isAlgClosed

/-- The field `F` is algebraically closed in its extension `E` if every element of `E` that is
algebraic over `F` lies in `F`. -/
@[stacks 037I "2"]
def IsAlgClosedIn (F E : Type*) [Field F] [Field E] [Algebra F E] : Prop := algebraicClosure F E = ⊥

attribute [local instance] MvRatFunc.algebra
open IntermediateField

/-- Let `s` be a subset of `K` that is algebraically independent over the algebraic closure `k'` of
`k` in `K`. Then `k'(s)` is finite over `k(s)` if and only if `k'` is finite over `k`. -/
private theorem finite_adjoin_iff {k K : Type*} [Field k] [Field K] [Algebra k K] {s : Set K}
    (hs : AlgebraicIndependent (algebraicClosure k K) ((↑) : s → K))
    [Algebra (adjoin k s) (adjoin (algebraicClosure k K) s)]
    [IsScalarTower k (adjoin k s) (adjoin (algebraicClosure k K) s)]
    [IsScalarTower (adjoin k s) (adjoin (algebraicClosure k K) s) K] :
    Module.Finite (adjoin k s) (adjoin (algebraicClosure k K) s) ↔
      Module.Finite k (algebraicClosure k K) := by
  let e₁ : MvRatFunc s k ≃ₐ[k] adjoin k s :=
    (hs.restrictScalars (R := k) (RingHom.injective _)).aevalEquivField.trans <|
      equivOfEq (by simp)
  let e₂ : MvRatFunc s (algebraicClosure k K) ≃ₐ[k] adjoin (algebraicClosure k K) s :=
    (hs.aevalEquivField.trans <| equivOfEq (by simp)).restrictScalars k
  have h : (Algebra.algHom k (adjoin k s) (adjoin (algebraicClosure k K) s)).comp e₁ =
      e₂.toAlgHom.comp (Algebra.algHom k (MvRatFunc s k) (MvRatFunc s (algebraicClosure k K))) :=
    MvRatFunc.ext_algHom fun i ↦ Subtype.ext <|
      (IsScalarTower.algebraMap_apply (adjoin k s) (adjoin (algebraicClosure k K) s) K _).symm.trans
        (by simp [e₁, e₂, Algebra.algHom,
          MvRatFunc.algebraMap_algebraMap_X k (algebraicClosure k K) i,
          -MvRatFunc.algebraMap_algebraMap_mvPolynomial])
  exact (Module.finite_iff_of_equiv_equiv e₁.toRingEquiv e₂.toRingEquiv
    (congrArg AlgHom.toRingHom h)).symm.trans (MvRatFunc.finite_iff _ _ s)

/-- Let `K/k` be a finitely generated field extension. Then the algebraic closure of `k` in `K` is
finite over `k`. -/
@[stacks 037J]
instance finiteDimensional_algebraicClosure_of_essFiniteType
    (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    FiniteDimensional k (algebraicClosure k K) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (algebraicClosure k K) K
  have hks := (Algebra.IsAlgebraic.isTranscendenceBasis_iff k _).mpr hs
  let : Algebra (adjoin k s) (adjoin (algebraicClosure k K) s) :=
    (inclusion (E := adjoin k s) (F := (adjoin (algebraicClosure k K) s).restrictScalars k)
    (by simp)).toAlgebra
  have : IsScalarTower k (adjoin k s) (adjoin (algebraicClosure k K) s) :=
    .of_algebraMap_eq fun x ↦ rfl
  have : IsScalarTower (adjoin k s) (adjoin (algebraicClosure k K) s) K :=
    .of_algebraMap_eq fun x ↦ rfl
  refine (finite_adjoin_iff hs.1).mp ?_
  have : Algebra.EssFiniteType (adjoin k s) K := .of_comp k _ K
  have : Algebra.IsAlgebraic (adjoin k s) K := by convert hks.isAlgebraic_field <;> simp
  have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := adjoin k s) (E := K)
  exact Module.Finite.left _ (adjoin (algebraicClosure k K) s) K

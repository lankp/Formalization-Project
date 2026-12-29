/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ShiftedSumIsProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts

/-!
# A sum of objects concentrated in strictly decreasing degrees is their product

Let `A` be an abelian category and let `family : ℕ → D(A)` be a family of objects of its
unbounded derived category with `family n` concentrated in degree `-n`, that is
`(family n).IsGE (-n)` and `(family n).IsLE (-n)`.  The archetype is `family n = ℱ_n[n]` for a
family of objects `ℱ_n` of `A`.

This file proves that the canonical map

`∐ family ⟶ ∏ family`

— `Pi.lift (Sigma.π family)`, the map whose component from the `m`-th summand to the `n`-th
factor is `1` for `m = n` and `0` otherwise — is an isomorphism, *given* that `∐ family` is the
derived limit of the tower of its canonical truncations in the strong sense that the Milnor
triangle based at `∐ family` itself is distinguished.  That input is the content of
**Stacks 08IY** and is not proved here: on the big fppf site of an algebraic stack it is
`AlgebraicGeometry.Stack.isIso_to_isDerivedLimit_truncGETower_of_lqcFbc` composed with
`DCAG.InverseSystem.exists_distTriang_milnor_of_isIso`.  Everything else is unconditional.

## Implementation notes

The family is indexed by `ℕ`, with `family n` in degree `-n`, because that is what keeps the
finite sums finite.  For a family indexed by `ℤ` the same statement holds, but those sums
are infinite and the identification of `∐_{n ≤ N}` with `∏_{n ≤ N}` has to be made on
K-injective resolutions, where it holds because such a family of resolutions has, in each
cohomological degree, only finitely many nonzero terms.  That generalization is not carried out
here.

The (co)products used are taken as instance arguments rather than derived from
`DCAG.Injectives.hasCoproducts_derivedCategory` and
`DCAG.Injectives.hasProducts_derivedCategory`, because those produce `HasCoproducts.{w}` for
the universe `w` of `IsGrothendieckAbelian.{w} A`, whereas the index types here live in `Type 0`;
`CategoryTheory.Limits.hasCoproducts_shrink` bridges that at the point of use.

This applies to an abstract abelian `A`, as here.  Over `SheafOfModules` on a site the
universes collapse and the two instances above apply directly, since
`DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck` provides `IsGrothendieckAbelian`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.ShiftedSum

universe w v u

/-! ### The truncations of a sum of objects in strictly decreasing degrees -/

section Truncation

universe m

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The index type of a partial sum is finite. -/
instance finite_le_nat (N : ℕ) : Finite {n : ℕ // n ≤ N} :=
  Finite.of_injective (fun i : {n : ℕ // n ≤ N} => (⟨i.1, Nat.lt_succ_of_le i.2⟩ : Fin (N + 1)))
    fun _ _ hab => Subtype.ext (by simpa using hab)

end Truncation

/-! ### The cohomology of a sum of objects in strictly decreasing degrees -/

section Homology

universe m

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{m} A]

/-- **Cohomology of the unbounded derived category commutes with countable direct sums.** The
localization functor preserves direct sums (**Stacks 07D9**) and so does cohomology of complexes
in a Grothendieck abelian category, where countable direct sums are exact. -/
theorem derivedHomology_preservesCoproducts (index : Type) [Countable index] (degree : ℤ) :
    PreservesColimitsOfShape (Discrete index) (DerivedCategory.homologyFunctor A degree) := by
  let exactSums : HasExactCountableDirectSums A :=
    { hasCoproducts := inferInstance
      exact_colim := fun index _ => by
        let : HasExactColimitsOfShape (Discrete (ULift.{m} index)) A := inferInstance
        let : HasExactColimitsOfShape (Discrete index) A :=
          HasExactColimitsOfShape.of_domain_equivalence A
            (Discrete.equivalence Equiv.ulift)
        exact ⟨inferInstance, inferInstance⟩ }
  let : PreservesColimitsOfShape (Discrete (ULift.{m} index)) (DerivedCategory.Q (C := A)) :=
    DCAG.Injectives.derivedCategoryQ_preservesCoproducts A _
  let : PreservesColimitsOfShape (Discrete index) (DerivedCategory.Q (C := A)) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _
  have := homologicalComplex_homologyFunctor_preservesCoproducts A exactSums index degree
  have : PreservesColimitsOfShape (Discrete index)
      (DerivedCategory.Q (C := A) ⋙ DerivedCategory.homologyFunctor A degree) :=
    preservesColimitsOfShape_of_natIso (DerivedCategory.homologyFunctorFactors A degree).symm
  exact preservesColimitsOfShape_discrete_of_essSurj_comp
    (DerivedCategory.Q (C := A)) (DerivedCategory.homologyFunctor A degree) index

/-- A coproduct of zero objects is zero. -/
theorem isZero_coproduct {I : Type*} {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    (L : I → C) [HasCoproduct L] (hL : ∀ i, IsZero (L i)) : IsZero (∐ L) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun i => (hL i).eq_of_src _ _

end Homology

end DCAG.ShiftedSum

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/FieldExtensionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.RegularRing

/-!
# Injective dimension of a flat base change of an injective module

Let `k ⊆ K` be an extension of fields and let `A` be a `k`-algebra of finite type.  For every
injective `A`-module `I` the base change `A_K ⊗_A I`, where `A_K = K ⊗_k A`, has finite injective
dimension over `A_K`.

## Implementation notes

The proof is in three steps.  First, `I` is a retract of the coextension `Hom_R(A, E)` of an
injective `R`-module `E`: embed `I`, viewed as an `R`-module, into an injective `R`-module, and
split the resulting `A`-linear monomorphism `I → Hom_R(A, E)` using injectivity of `I` over `A`.
Second, flat base change identifies `(S ⊗_R A) ⊗_A Hom_R(A, E)` with
`Hom_S(S ⊗_R A, S ⊗_R E)`, which is `ModuleCat.extendCoextendBaseChangeIso`.  Third, the Rees
change-of-rings bound `ModuleCat.hasInjectiveDimensionLE_coextendScalars` applies to
`Hom_S(S ⊗_R A, S ⊗_R E)`: its two hypotheses are that `S ⊗_R E` has injective dimension at most
`d` over `S`, which is the assumption on `S`, and that all higher
`Ext^{q+1}_S(S ⊗_R A, S ⊗_R E)` vanish, which is
`Module.subsingleton_ext_baseChange_of_injective`.  Injective dimension passes to retracts, so the
bound descends to `(S ⊗_R A) ⊗_A I`.

The polynomial input is Stacks 00OQ: a polynomial algebra in `n` variables over a field is regular
of global dimension `n`, so every module over it has projective dimension at most `n`, hence — by
the `Ext`-form of Baer's criterion — injective dimension at most `n`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

/-- Vanishing of an `Ext`-group transports along an isomorphism of the target. -/
public lemma subsingleton_ext_of_iso_right {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y Y' : C} (j : Y ≅ Y') (n : ℕ) (h : Subsingleton (Abelian.Ext X Y' n)) :
    Subsingleton (Abelian.Ext X Y n) := by
  refine Function.Surjective.subsingleton
    (f := fun y : Abelian.Ext X Y' n => y.comp (Abelian.Ext.mk₀ j.inv) (add_zero n))
    fun x => ⟨x.comp (Abelian.Ext.mk₀ j.hom) (add_zero n), ?_⟩
  dsimp only
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, j.hom_inv_id,
    Abelian.Ext.comp_mk₀_id]

end

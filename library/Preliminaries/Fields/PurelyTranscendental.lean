/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/FieldTheory/PurelyTranscendental.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Preliminaries.CommutativeAlgebra.AlgebraicIndependent.Basic
import Preliminaries.Fields.IntermediateField.Adjoin.Defs
public import Preliminaries.Fields.MvRatFunc.Basic
import Preliminaries.Tags.StacksAttribute

/-! # Purely transcendental extensions -/

@[expose] public section

open IntermediateField

/-- **Stacks 030E** (part 3).
A field extension `K/k` is *purely transcendental* if there exists a set `s ⊆ K`
that is algebraically independent over `k` and generates `K` as a field over `k`.
Equivalently, `K` is isomorphic to the field of fractions of a polynomial ring
over `k` on the variables indexed by `s`. -/
@[stacks_fixed 030E "3", mk_iff,
  sga "3 XIV 2.17",
  sga "3 XIV 6.1"]
class PurelyTranscendental (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop where
  exists_basis (k K) : ∃ s : Set K, AlgebraicIndepOn k id s ∧ adjoin k s = ⊤

namespace PurelyTranscendental

/-- If a family `x : ι → K` is algebraically independent over `k` and its range generates
`K` as a field over `k`, then `K/k` is purely transcendental. -/
theorem of_algebraicIndependent {k K ι : Type*} [Field k] [Field K] [Algebra k K] {x : ι → K}
    (hx : AlgebraicIndependent k x) (hkx : adjoin k (Set.range x) = ⊤) :
    PurelyTranscendental k K :=
  ⟨Set.range x, .coe_range hx, hkx⟩

/-- **Stacks 030E** (part 3, a part of the correctness).
Any purely transcendental extension `K/k` is `k`-isomorphic to a multivariate
field of rational functions `MvRatFunc s k` for some indexing set `s ⊆ K`. -/
@[stacks 030E "3, a part of the correctness"]
theorem exists_algEquiv_mvRatFunc (k K : Type*) [Field k] [Field K] [Algebra k K]
    [PurelyTranscendental k K] : ∃ s : Set K, Nonempty (MvRatFunc s k ≃ₐ[k] K) := by
  obtain ⟨s, hsi, hsa⟩ := PurelyTranscendental.exists_basis k K
  refine ⟨s, ⟨hsi.aevalEquivField.trans ?_⟩⟩
  rw [show Set.range _ = s by simp, hsa]
  exact Subalgebra.topEquiv

/-- **Stacks 030E** (part 3, a part of the correctness).
The multivariate field of rational functions `MvRatFunc σ k` is purely transcendental
over `k`, with the variables `X i` (`i : σ`) forming a transcendence basis. -/
@[stacks 030E "3, a part of the correctness"]
instance mvRatFunc (k σ : Type*) [Field k] : PurelyTranscendental k (MvRatFunc σ k) := by
  refine of_algebraicIndependent
    (x := fun i ↦ Algebra.algHom k (MvPolynomial σ k) _ (.X i))
    ((MvPolynomial.algebraicIndependent_X σ k).map' <| IsFractionRing.injective _ _) ?_
  refine eq_top_iff.mpr fun x _ ↦ x.induction_on fun ⟨x, y⟩ ↦ ?_
  rw [FractionRing.mk_eq_div, mem_adjoin_iff_div]
  simp_rw [show (Algebra.algHom k (MvPolynomial σ k) (MvRatFunc σ k)) =
      IsScalarTower.toAlgHom k _ _ from rfl,
    IsScalarTower.toAlgHom_apply, Set.range_comp', Algebra.adjoin_algebraMap,
    MvPolynomial.adjoin_range_X]
  refine ⟨_, ?_, _, ?_, rfl⟩ <;> exact Subalgebra.mem_map.mpr ⟨_, trivial, rfl⟩

end PurelyTranscendental

/-- **Stacks 030E** (part 3, a part of the correctness).
Pure transcendence transports across `k`-algebra isomorphisms: if `F ≃ₐ[k] E` and
`F/k` is purely transcendental, then so is `E/k`. -/
@[stacks 030E "3, a part of the correctness"]
theorem AlgEquiv.purelyTranscendental {k F E : Type*}
    [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (e : F ≃ₐ[k] E) [PurelyTranscendental k F] : PurelyTranscendental k E := by
  obtain ⟨s, hsi, hsa⟩ := PurelyTranscendental.exists_basis k F
  refine ⟨e '' s, .image hsi (f := e.toAlgHom) e.injective, ?_⟩
  rw [← AlgHom.coe_ofClass, ← adjoin_map, hsa, map_top_of_surjective e.surjective]

/-- **Stacks 030E** (part 3, a part of the correctness).
The reverse-direction transport: if `F ≃ₐ[k] E` and `E/k` is purely transcendental,
then so is `F/k`. -/
@[stacks 030E "3, a part of the correctness"]
theorem AlgEquiv.purelyTranscendental' {k F E : Type*}
    [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (e : F ≃ₐ[k] E) [PurelyTranscendental k E] : PurelyTranscendental k F :=
  e.symm.purelyTranscendental

/-- The single-variable field of rational functions `RatFunc k` is purely transcendental
over `k`. -/
instance PurelyTranscendental.ratFunc (k : Type*) [Field k] : PurelyTranscendental k (RatFunc k) :=
  MvRatFunc.ofRatFunc k |>.purelyTranscendental'

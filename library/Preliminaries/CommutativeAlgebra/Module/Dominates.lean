/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Dominates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Domination of maps of modules

## Main definitions

* `LinearMap.Dominates`: `g : M → M'` dominates `f : M → N` if `ker(f ⊗ Q) ⊆ ker(g ⊗ Q)` for all
  modules `Q`.

## Main results

* `LinearMap.Dominates.ker_rTensor_le`: the inclusion holds for modules `Q` in any universe.
* `LinearMap.dominates_iff_forall_finitePresentation`: finitely presented modules `Q` suffice.

## References

* [Stacks Project, Tag 059B](https://stacks.math.columbia.edu/tag/059B)
* [Stacks Project, Tag 059C](https://stacks.math.columbia.edu/tag/059C)
-/

@[expose] public section

@[expose] public section

universe u v w w' t

namespace LinearMap

/-- **Stacks 059B.** Let `f : M → N` and `g : M → M'` be maps of `R`-modules with common source.
We say `g` *dominates* `f` if for every `R`-module `Q` we have
`Ker(f ⊗_R id_Q) ⊆ Ker(g ⊗_R id_Q)` as submodules of `M ⊗_R Q`. -/
@[stacks 059B "Domination is spelled out as containment of the kernels of the two maps
  tensored with the identity of the test module."]
public def Dominates {R : Type u} [CommSemiring R] {M : Type v} {N : Type w} {M' : Type w'}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid M']
    [Module R M'] (g : M →ₗ[R] M') (f : M →ₗ[R] N) : Prop :=
  ∀ (Q : Type u) [AddCommMonoid Q] [Module R Q],
    LinearMap.ker (f.rTensor Q) ≤ LinearMap.ker (g.rTensor Q)

end LinearMap

namespace DCAG.Modules.Domination

open TensorProduct LinearMap

section Helpers

variable {R : Type u} [CommRing R]

/-- Tensoring with a map on the left and tensoring with a map on the right commute. -/
private lemma rTensor_lTensor_apply {M M' N N' : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N']
    [Module R N'] (f : M →ₗ[R] M') (u : N →ₗ[R] N') (x : M ⊗[R] N) :
    f.rTensor N' (u.lTensor M x) = u.lTensor M' (f.rTensor N x) := by
  rw [← comp_apply, rTensor_comp_lTensor, ← comp_apply, lTensor_comp_rTensor]

/-- The containment `Ker(f ⊗ id) ⊆ Ker(g ⊗ id)` does not distinguish isomorphic test modules. -/
private lemma ker_rTensor_le_of_linearEquiv {M N M' Q Q' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup Q] [Module R Q]
    [AddCommGroup Q'] [Module R Q'] (g : M →ₗ[R] M') (f : M →ₗ[R] N) (φ : Q ≃ₗ[R] Q')
    (h : ker (f.rTensor Q') ≤ ker (g.rTensor Q')) :
    ker (f.rTensor Q) ≤ ker (g.rTensor Q) := by
  intro x hx
  have hfx : f.rTensor Q' ((φ : Q →ₗ[R] Q').lTensor M x) = 0 := by
    rw [rTensor_lTensor_apply, mem_ker.mp hx, map_zero]
  have hgx := mem_ker.mp (h (mem_ker.mpr hfx))
  rw [rTensor_lTensor_apply] at hgx
  exact (map_eq_zero_iff _ (LinearEquiv.lTensor M' φ).injective).mp hgx

/-- **The colimit step.** An element of `M ⊗ Q` killed by `f ⊗ id_Q` comes from an element of
`M ⊗ Q₁`, for a finitely generated submodule `Q₁ ≤ Q`, which is already killed by `f ⊗ id_{Q₁}`:
`M ⊗ Q` is the direct limit of the `M ⊗ Q'` over the finitely generated submodules `Q'` of `Q`, so
both the element and the vanishing of its image are witnessed at a finite stage. -/
private lemma exists_fg_lTensor_subtype_eq_of_rTensor_eq_zero {M N Q : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] (f : M →ₗ[R] N)
    {x : M ⊗[R] Q} (hx : f.rTensor Q x = 0) :
    ∃ (Q₁ : Submodule R Q) (_ : Module.Finite R Q₁) (x₁ : M ⊗[R] Q₁),
      Q₁.subtype.lTensor M x₁ = x ∧ f.rTensor Q₁ x₁ = 0 := by
  obtain ⟨Q₀, hQ₀, hmem⟩ :=
    TensorProduct.exists_finite_submodule_right_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨x₀, hx₀⟩ := hmem rfl
  -- the obstruction `(f ⊗ id)(x₀)` dies in `N ⊗ Q`, hence in `N ⊗ Q₁` for a larger `Q₁`
  obtain ⟨Q₁, hQ₁, hle, heq⟩ := (Module.Finite.iff_fg.mp hQ₀).exists_rTensor_fg_inclusion_eq
    (M := N) (x := TensorProduct.comm R N Q₀ (f.rTensor Q₀ x₀)) (y := 0)
    (by rw [rTensor_comm, ← rTensor_lTensor_apply, hx₀, hx, map_zero, map_zero])
  rw [map_zero, rTensor_comm] at heq
  refine ⟨Q₁, Module.Finite.iff_fg.mpr hQ₁, (Q₀.inclusion hle).lTensor M x₀, ?_, ?_⟩
  · rw [← lTensor_comp_apply, Submodule.subtype_comp_inclusion, hx₀]
  · rw [rTensor_lTensor_apply, (map_eq_zero_iff _ (TensorProduct.comm R N Q₁).injective).mp heq]

/-- **Finitely many relations suffice.** An element of `N ⊗ P` coming from `N ⊗ L`, for a submodule
`L ≤ P`, already dies in `N ⊗ P/K` for a *finitely generated* `K ≤ L`: only the finitely many
elements of `L` occurring in a representation of the element as a sum of tensors are needed. -/
private lemma exists_fg_le_lTensor_mkQ_eq_zero {N P : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {L : Submodule R P} (z : N ⊗[R] L) :
    ∃ K ≤ L, K.FG ∧ K.mkQ.lTensor N (L.subtype.lTensor N z) = 0 := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset z
  set K := Submodule.span R ((fun p : N × L ↦ (p.2 : P)) '' S) with hK
  have hmem : ∀ p ∈ S, ((p : N × L).2 : P) ∈ K := fun p hp ↦ by
    rw [hK]; exact Submodule.subset_span ⟨p, hp, rfl⟩
  refine ⟨K, ?_, Submodule.fg_span (S.finite_toSet.image _), ?_⟩
  · rw [hK, Submodule.span_le]
    rintro _ ⟨p, -, rfl⟩
    exact p.2.2
  · rw [← lTensor_comp_apply, hS, map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ by
      simp [(Submodule.Quotient.mk_eq_zero _).mpr (hmem p hp)]

/-- **The presentation step.** An element of `M ⊗ A` killed by `f ⊗ id_A`, for a finitely generated
test module `A`, is the image of an element of `M ⊗ A'` killed by `f ⊗ id_{A'}`, for some finitely
presented `A'` mapping to `A`: a presentation `Rⁿ ↠ A` lifts the element to `M ⊗ Rⁿ`, where right
exactness of the tensor product writes its obstruction as coming from `N ⊗ Ker(Rⁿ → A)`, and
dividing `Rⁿ` by the finitely many relations that obstruction needs leaves a finitely presented
`A'` in which it has died. -/
private lemma exists_finitePresentation_lTensor_eq_of_rTensor_eq_zero {M N A : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup A] [Module R A]
    [Module.Finite R A] (f : M →ₗ[R] N) {x : M ⊗[R] A} (hx : f.rTensor A x = 0) :
    ∃ (A' : Type u) (_ : AddCommGroup A') (_ : Module R A')
      (_ : Module.FinitePresentation R A') (u : A' →ₗ[R] A) (y : M ⊗[R] A'),
      u.lTensor M y = x ∧ f.rTensor A' y = 0 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R A
  obtain ⟨y, hy⟩ := lTensor_surjective M hπ x
  obtain ⟨z, hz⟩ := (lTensor_exact N (exact_subtype_ker_map π) hπ _).mp
    (show π.lTensor N (f.rTensor (Fin n → R) y) = 0 by rw [← rTensor_lTensor_apply, hy, hx])
  obtain ⟨K, hKle, hKfg, hKzero⟩ := exists_fg_le_lTensor_mkQ_eq_zero (L := ker π) z
  rw [hz] at hKzero
  refine ⟨(Fin n → R) ⧸ K, inferInstance, inferInstance,
    Module.finitePresentation_of_free_of_surjective K.mkQ K.mkQ_surjective
      (by rw [K.ker_mkQ]; exact hKfg),
    K.liftQ π hKle, K.mkQ.lTensor M y, ?_, ?_⟩
  · rw [← lTensor_comp_apply, K.liftQ_mkQ π hKle, hy]
  · rw [rTensor_lTensor_apply, hKzero]

/-- **The descent step.** The containment of kernels holds at every test module, in any universe,
as soon as it holds at every finitely presented test module in the universe of `R`. -/
private lemma ker_rTensor_le_of_forall_finitePresentation_type {M : Type v} {N : Type w}
    {M' : Type w'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M']
    [Module R M'] (g : M →ₗ[R] M') (f : M →ₗ[R] N)
    (h : ∀ (A : Type u) [AddCommGroup A] [Module R A] [Module.FinitePresentation R A],
      ker (f.rTensor A) ≤ ker (g.rTensor A))
    (Q : Type t) [AddCommGroup Q] [Module R Q] :
    ker (f.rTensor Q) ≤ ker (g.rTensor Q) := by
  intro x hx
  obtain ⟨Q₁, _, x₁, rfl, hx₁⟩ :=
    exists_fg_lTensor_subtype_eq_of_rTensor_eq_zero f (mem_ker.mp hx)
  obtain ⟨A, _, _, _, u, y, rfl, hy⟩ :=
    exists_finitePresentation_lTensor_eq_of_rTensor_eq_zero f hx₁
  rw [mem_ker, rTensor_lTensor_apply, rTensor_lTensor_apply, mem_ker.mp (h A hy), map_zero,
    map_zero]

/-- **The content of 059C.** If the containment of kernels holds for every finitely presented test
module, it holds for every test module: an element of `Ker(f ⊗ id_Q)` comes from an element of
`Ker(f ⊗ id_{A})` for a finitely presented `A` mapping to `Q`, which the hypothesis places in
`Ker(g ⊗ id_{A})`, and the element is the image of that one. -/
private lemma ker_rTensor_le_of_forall_finitePresentation [Small.{v} R] {M : Type v} {N : Type w}
    {M' : Type w'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M']
    [Module R M'] (g : M →ₗ[R] M') (f : M →ₗ[R] N)
    (h : ∀ (Q : Type v) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
      ker (f.rTensor Q) ≤ ker (g.rTensor Q))
    (Q : Type t) [AddCommGroup Q] [Module R Q] :
    ker (f.rTensor Q) ≤ ker (g.rTensor Q) := by
  refine ker_rTensor_le_of_forall_finitePresentation_type g f (fun A _ _ _ ↦ ?_) Q
  have : Small.{v} A := Module.Finite.small R A
  have : Module.FinitePresentation R (Shrink.{v} A) :=
    Module.FinitePresentation.of_equiv (Shrink.linearEquiv R A).symm
  exact ker_rTensor_le_of_linearEquiv g f (Shrink.linearEquiv R A).symm (h (Shrink.{v} A))

/-- **Domination is not a condition on one universe of test modules.** `LinearMap.Dominates`
confines its test modules to `Type u`, that of the ring, a `Prop` being unable to quantify over
all universes at once; the containment of kernels it asserts there holds at a test module in an
arbitrary universe. The same descent as above: an element of `Ker(f ⊗ id_Q)` comes from an element
of `Ker(f ⊗ id_A)` for a finitely presented `A` mapping to `Q`, and that `A` is produced in the
universe of `R`, so domination applies to it with no smallness hypothesis and no `Shrink` step. -/
public theorem _root_.LinearMap.Dominates.ker_rTensor_le {M : Type v} {N : Type w} {M' : Type w'}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
    {g : M →ₗ[R] M'} {f : M →ₗ[R] N} (hdom : g.Dominates f) (Q : Type t) [AddCommGroup Q]
    [Module R Q] :
    ker (f.rTensor Q) ≤ ker (g.rTensor Q) :=
  ker_rTensor_le_of_forall_finitePresentation_type g f (fun A _ _ _ ↦ hdom A) Q

end Helpers

/-- **Stacks 059C.** Let `f : M → N` and `g : M → M'` be maps of `R`-modules. Then `g` dominates
`f`, that is `Ker(f ⊗_R id_Q) ⊆ Ker(g ⊗_R id_Q)` for every `R`-module `Q`, if and only if
`Ker(f ⊗_R id_Q) ⊆ Ker(g ⊗_R id_Q)` for every finitely presented `R`-module `Q`. -/
@[stacks 059C "Domination is the project's `LinearMap.Dominates`; the containment of kernels is
  the containment of the kernels of the maps tensored with the identity of the test module."]
public theorem _root_.LinearMap.dominates_iff_forall_finitePresentation {R : Type u} [CommRing R]
    [Small.{v} R] {M : Type v} {N : Type w} {M' : Type w'} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] (g : M →ₗ[R] M')
    (f : M →ₗ[R] N) :
    g.Dominates f ↔
      ∀ (Q : Type v) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
        LinearMap.ker (f.rTensor Q) ≤ LinearMap.ker (g.rTensor Q) := by
  refine ⟨fun hdom Q _ _ _ ↦ ?_, fun h Q _ _ ↦ ?_⟩
  · -- A finitely presented test module `Q : Type v` is `u`-small, so `Shrink.{u} Q` is a test
    -- module in the universe `LinearMap.Dominates` quantifies over.
    have : Small.{u} Q := Module.Finite.small.{u} R Q
    exact ker_rTensor_le_of_linearEquiv g f (Shrink.linearEquiv R Q).symm (hdom (Shrink.{u} Q))
  · let _ : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
    exact ker_rTensor_le_of_forall_finitePresentation g f h Q

end DCAG.Modules.Domination

@[expose] public section

end

end
end

@[expose] public section

universe u

variable {R : Type u} [CommRing R]

end

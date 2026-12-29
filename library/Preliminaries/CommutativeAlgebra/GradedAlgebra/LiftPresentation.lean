/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/LiftPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.Order.AddTorsor
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lifting a weighted graded presentation along a square-zero reduction

Let `k` be a commutative ring, `P` a graded `k`-algebra with a weighted graded presentation
`k[X_1, …, X_n] → P`, `X_i ↦ x i` with `x i` homogeneous of degree `d i`, and let `A` be a
commutative `k`-algebra with an augmentation `ε : A →ₐ[k] k`. Let `Q` be a graded `A`-algebra
together with a degree-preserving reduction `π : Q → P` which is semilinear along `ε` and
exhibits `P` as `Q/IQ` for an ideal `I ⊆ ker ε`. This file carries the presentation of `P`
upwards to `Q`:

* the chosen generators `x i` lift to *homogeneous* elements `q i ∈ Q_{d i}` of the same degree;
* for `I` nilpotent the resulting evaluation `A[X_1, …, X_n] → Q`, `X_i ↦ q i`, is surjective;
* for `I` square zero every relation `F` of the presentation of `P` lifts to a weighted
  homogeneous polynomial over `A` of the same weighted degree which is killed by that
  evaluation;
* for `I` square zero and `Q` flat over `A`, those lifted relations generate the whole
  kernel — in the module-theoretic form that a surjection onto a flat module whose kernel lies
  in `I • ⊤` is injective, and in the concrete form that the evaluation kills exactly the ideal
  they generate;
* and, when moreover `ker ε ⊆ I`, the degree-`e` part `I • Q_e` of `I • Q` is identified with
  `I ⊗[k] P_e`, which is what lets the correction term of a lifted relation be recorded by a
  vector over `P`.

These are the first, second, fourth and (the content of the) fifth steps of the Stacks proof of
the tangent-space half of
Tag 0DVZ (`examples-defos.tex:683`), where `A` is `k[ε]` and `I = (ε)`: *"Choose a homogeneous
element `q_i ∈ Q` of degree `d_i` mapping to the image of `X_i` in `P`. Then we obtain
`k[ε][X_1, …, X_n] → Q`, `X_i ↦ q_i`, and since `P = Q/εQ` this map is surjective by Nakayama's
lemma. A small diagram chase shows we can choose homogeneous elements
`F_{ε, j} ∈ k[ε][X_1, …, X_n]` of degree `e_j` mapping to zero in `Q` and mapping to `F_j` in
`k[X_1, …, X_n]`. Then `k[ε][X_1, …, X_n]/(F_{ε, 1}, …, F_{ε, m}) → Q` is a presentation of `Q`
by flatness of `Q` over `k[ε]`."* Nothing deformation-theoretic appears here; the statements are
about graded algebras and modules.

## Main results

* `DirectSum.coe_decompose_map`: a degree-preserving additive map commutes with the graded
  decomposition.

## Implementation notes

Surjectivity of the lifted evaluation uses **no grading at all**: the image of `A[X]` is an
`A`-submodule `S` of `Q` with `Q = S + IQ`, and for nilpotent `I` this forces `S = Q` by
iterating `IQ = I(S + IQ) ⊆ S + I²Q`. In particular it is *not* an instance of the graded
Nakayama lemma `Submodule.IsHomogeneous.le_of_le_smul_of_le_irrelevant`
(`StacksFrontier/RingTheory/GradedAlgebra/Nakayama.lean`, Stacks 0EKB): that lemma requires the
ideal to lie inside the irrelevant ideal of the grading, whereas `I` here lies in degree zero.
Homogeneity of the lifted generators is needed only for the relations.

The nilpotence hypothesis is stated as `IsNilpotent I` for surjectivity and as `I * I = ⊥` for
the lift of relations, which is what the square-zero extension `k[V]` of the application
supplies and what the correction term of the diagram chase needs: the error made by an
arbitrary coefficientwise lift of a relation lies in `I • Q_{e}`, and subtracting a polynomial
with coefficients in `I` moves it into `I • (I • ⊤) = ⊥`.

The comparison `I ⊗[k] M → N` is built from two `TensorProduct.liftAddHom` maps between
`I ⊗[k] M` and `I ⊗[A] N` rather than from a chain of base-change equivalences. The reason is
that `M` carries no `A`-module structure here — in the application it is a graded piece of the
`k`-algebra `P`, on which `A` acts only through `ε` — so neither
`TensorProduct.AlgebraTensorModule.cancelBaseChange` nor any `I ⊗[A] M` is available; and
`I ⊗[A] N`, being only an `A`-module, is not a `k`-module either, so the two maps cannot be
linear. Additive maps are enough, because the statement asserted about them is injectivity.

`DirectSum.coe_decompose_map` is a strict generalisation — the source and target gradings may be
over *different* base rings, which is exactly the case `Q` over `A` and `P` over `k` — of the
`private` theorem `comp_of_graded` of `StacksFrontier/Algebra/DGA/Abelian/KernelCokernel.lean`
and of
`StacksFrontier/RingTheory/DividedPowers/TateResolution/Homology.lean`, which state it for an
`R`-linear map over a common `R`; `exists_mem_map_eq_of_surjective` likewise generalises the
`private exists_homogeneous_lift` of the latter file. Those files are not edited here.
-/

@[expose] public section

open DirectSum MvPolynomial TensorProduct

namespace DirectSum

section Decompose

variable {ι : Type*} [DecidableEq ι] {M N σM σN : Type*}
  [AddCommMonoid M] [AddCommMonoid N] [SetLike σM M] [AddSubmonoidClass σM M]
  [SetLike σN N] [AddSubmonoidClass σN N] {ℳ : ι → σM} {𝒩 : ι → σN}
  [Decomposition ℳ] [Decomposition 𝒩]

/-- An additive map between graded additive monoids which preserves degrees commutes with the
graded decomposition: the degree-`i` component of `f z` is the image of the degree-`i`
component of `z`. The two gradings may be indexed by submodules over different base rings. -/
theorem coe_decompose_map (f : M →+ N) (hmem : ∀ (i : ι) (x : M), x ∈ ℳ i → f x ∈ 𝒩 i)
    (i : ι) (z : M) :
    ((decompose 𝒩 (f z)) i : N) = f ((decompose ℳ z) i : M) := by
  refine Decomposition.inductionOn ℳ (by simp) (fun {j} m => ?_) (fun m m' ih ih' => ?_) z
  · rcases eq_or_ne j i with rfl | h
    · rw [decompose_of_mem_same ℳ m.2, decompose_of_mem_same 𝒩 (hmem j m m.2)]
    · rw [decompose_of_mem_ne ℳ m.2 h, decompose_of_mem_ne 𝒩 (hmem j m m.2) h, map_zero]
  · simp [ih, ih']

end Decompose

end DirectSum

end

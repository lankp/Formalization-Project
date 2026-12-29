/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import SchemeTheory.CohomologyOfSchemes.TopCech

/-!
# The residue pairing and the dual description of the top cohomology of a twist

Let `R` be a commutative ring and `n : ℕ`. The free `R`-modules
$$ R[T_0, \ldots, T_n] \quad\text{and}\quad
   \tfrac{1}{T_0 \cdots T_n} R[\tfrac{1}{T_0}, \ldots, \tfrac{1}{T_n}] $$
are paired by sending `(f, g)` to the coefficient of `1/(T₀ ⋯ Tₙ)` in `f * g`: the polynomial
monomial `T^m` pairs with the negative Laurent monomial `T^e` to `1` exactly when
`mᵢ + eᵢ = -1` for every `i`, and to `0` in all other cases. Since the degree-`m` monomials of
`R[T₀, …, Tₙ]` are finite in number, that pairing identifies

$$ \left(\tfrac{1}{T_0 \cdots T_n} R[\tfrac{1}{T_0}, \ldots, \tfrac{1}{T_n}]\right)_d
   = \operatorname{Hom}_R\bigl((R[T_0, \ldots, T_n])_{-n-1-d},\ R\bigr) $$

as `R`-modules, for every integer `d`. This is the identification with which
[Stacks, Tag 01XU] restates the cohomology of `𝒪(d)` on `ℙⁿ_R`: it turns the top-degree answer
of [Stacks, Tag 01XT] — the free module on the degree-`d` Laurent monomials with every exponent
negative — into the `R`-dual of a module of homogeneous polynomials, and it is what makes
`Hⁿ ≠ 0` exactly in the degrees `d ≤ -n - 1`.

Everything is in the monomial model of
`DCAG.ProjectiveSpace.Cohomology.twistChart`, where the left-hand side is
`DCAG.ProjectiveSpace.Cohomology.negativeTwistPart` and the degree-`m` part of
`R[T₀, …, Tₙ]` is the chart `DCAG.ProjectiveSpace.Cohomology.twistChart R n m ∅` with no
variable inverted — the module which
`DCAG.ProjectiveSpace.Cohomology.twistChartEmptyLinearEquiv` identifies with
`MvPolynomial.homogeneousSubmodule` in nonnegative degrees. Applied to the cokernel computed by
`DCAG.ProjectiveSpace.Cohomology.topCechCohomologyEquiv`, it puts the top Čech cohomology of
the standard cover in the dual form the source uses.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.twistChartBasis` and
  `DCAG.ProjectiveSpace.Cohomology.negativeTwistPartBasis`: the Laurent monomial bases of a
  chart and of the negative part.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.finite_laurentMonomials_empty`: a polynomial chart has
  finitely many monomials in each degree, which is what makes the dual free of the same rank.
* `DCAG.ProjectiveSpace.Cohomology.topDualEquiv` and
  `DCAG.ProjectiveSpace.Cohomology.topDualEquiv_apply`: **the duality** — the degree-`d`
  negative Laurent part is the `R`-dual of the degree-`(-n-1-d)` polynomial chart, and the
  identification is the residue pairing.
* `DCAG.ProjectiveSpace.Cohomology.topCechCohomologyDualEquiv` and
  `DCAG.ProjectiveSpace.Cohomology.topCechCohomologyPolynomialDualEquiv`: **the top-degree
  case of the displayed equation of [Stacks, Tag 01XU]**, at the Čech level: the cokernel of the
  top Čech differential of the standard cover of `ℙⁿ_R` for `𝒪(d)` is
  `Hom_R((R[T₀, …, Tₙ])_{-n-1-d}, R)`.

## Implementation notes

**No tag attribute is attached.** The displayed equation of [Stacks, Tag 01XU] has three
cases, `q = 0`, `q ≠ 0, n` and `q = n`, and all three are statements about the sheaf cohomology
`H^q(ℙⁿ_R, 𝒪(d))`. What this file supplies is the dual description of the module appearing in
the third case, and that description applied to the top Čech cohomology of the standard cover.
The passage from the Čech cohomology of the standard cover to sheaf cohomology is
[Stacks, Tag 01XD]; it is proved in general but is not applied to this complex, so no case of
the equation is a statement about `H^q(ℙⁿ_R, 𝒪(d))` yet.

**The complementary degree is spelled `-d - (n + 1)`.** That is the spelling of
`DCAG.ProjectiveSpace.Cohomology.negativeLaurentMonomialsEquiv`, which is reused rather than
reproved; it is the integer `-n - 1 - d` of the source.

**Why the map and the equivalence are built separately.** The equivalence is assembled from the
two monomial bases and the dual basis, which is where the finiteness of the index set is used;
the residue pairing is defined independently, by its formula. `topDualEquiv_toLinearMap`
identifies the two, and only has to be checked on a basis vector. Defining the equivalence by
the pairing instead would make the formula hold by definition but leave bijectivity to prove by
hand.

## References

* [Stacks Project, Tag 01XU](https://stacks.math.columbia.edu/tag/01XU)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public noncomputable section

open Finsupp

universe u

namespace DCAG.ProjectiveSpace.Cohomology

variable {R : Type u} [CommRing R] {n : ℕ} {d : ℤ}

/-! ### Finiteness of a polynomial chart -/

/-- The Laurent monomials of total degree `d` with every exponent nonnegative are finite in
number: every exponent lies between `0` and `d`. -/
theorem finite_nonnegLaurentMonomials (n : ℕ) (d : ℤ) :
    {e : Fin (n + 1) → ℤ | (∑ i, e i) = d ∧ ∀ i, 0 ≤ e i}.Finite := by
  refine Set.Finite.subset
    (Set.Finite.pi fun _ : Fin (n + 1) => Set.finite_Icc (0 : ℤ) (max d 0)) fun e he => ?_
  refine Set.mem_univ_pi.2 fun i => ⟨he.2 i, ?_⟩
  have h : e i ≤ ∑ j, e j :=
    Finset.single_le_sum (f := e) (fun j _ => he.2 j) (Finset.mem_univ i)
  rw [he.1] at h
  exact le_trans h (le_max_left _ _)

/-- **The degree-`d` part of `R[T₀, …, Tₙ]` is finitely generated**: the chart with no variable
inverted has finitely many monomials. -/
theorem finite_laurentMonomials_empty (n : ℕ) (d : ℤ) :
    (laurentMonomials n d (∅ : Set (Fin (n + 1)))).Finite :=
  (finite_nonnegLaurentMonomials n d).subset fun _ he => ⟨he.1, fun i => he.2 i (by simp)⟩

/-- The type of Laurent monomials of degree `d` in the chart with no variable inverted is
finite. -/
instance instFiniteLaurentMonomialsEmpty (n : ℕ) (d : ℤ) :
    Finite (laurentMonomials n d (∅ : Set (Fin (n + 1)))) :=
  (finite_laurentMonomials_empty n d).to_subtype

/-! ### The monomial bases -/

/-- The Laurent monomial basis of the degree-`d` part of `R[T₀, …, Tₙ, 1/∏_{i ∈ S} Tᵢ]`. -/
def twistChartBasis (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (S : Set (Fin (n + 1))) :
    Module.Basis (laurentMonomials n d S) R (twistChart R n d S) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp _).symm

/-- The Laurent monomial basis of the degree-`d` part of
`(1/(T₀ ⋯ Tₙ)) R[1/T₀, …, 1/Tₙ]`. -/
def negativeTwistPartBasis (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    Module.Basis (negativeLaurentMonomials n d) R (negativeTwistPart R n d) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp _).symm

/-! ### The duality -/

open Classical in
/-- **The dual description of the top cohomology of `𝒪(d)`.** For every integer `d` the
degree-`d` part of `(1/(T₀ ⋯ Tₙ)) R[1/T₀, …, 1/Tₙ]` is the `R`-dual of the degree-`(-n-1-d)`
part of `R[T₀, …, Tₙ]`, the identification being the residue pairing
(`topDualEquiv_apply`). Both sides vanish when `-n ≤ d`. -/
def topDualEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    negativeTwistPart R n d ≃ₗ[R]
      (twistChart R n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1))) →ₗ[R] R) :=
  (negativeTwistPartBasis R n d).repr.trans
    ((Finsupp.domLCongr (negativeLaurentMonomialsEquiv n d)).trans
      (twistChartBasis R n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1)))).dualBasis.repr.symm)

/-! ### The top Čech cohomology of the standard cover, in the dual form -/

/-- **The top-degree case of the displayed equation of [Stacks, Tag 01XU], at the Čech level.**
The cokernel of the top Čech differential of the standard cover of `ℙⁿ_R` for `𝒪(d)` — the
top-degree Čech cohomology, computed by
`DCAG.ProjectiveSpace.Cohomology.topCechCohomologyEquiv` — is the `R`-dual of the
degree-`(-n-1-d)` part of `R[T₀, …, Tₙ]`. -/
def topCechCohomologyDualEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    (↥(twistChart R n d (Set.univ : Set (Fin (n + 1)))) ⧸
        (LinearMap.range (topCechDiff R n d)).comap
          (twistChart R n d (Set.univ : Set (Fin (n + 1)))).subtype) ≃ₗ[R]
      (twistChart R n (-d - ((n : ℤ) + 1)) (∅ : Set (Fin (n + 1))) →ₗ[R] R) :=
  (topCechCohomologyEquiv R n d).trans (topDualEquiv R n d)

end DCAG.ProjectiveSpace.Cohomology

end

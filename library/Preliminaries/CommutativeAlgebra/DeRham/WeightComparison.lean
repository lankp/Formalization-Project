/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/WeightComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.Kaehler.Basic

/-!
# The three weight comparisons for the total space of a line bundle

Let `R` be a commutative ring and `A` an `R`-algebra.  Over a trivializing affine the total space
of a line bundle on `Spec A` is `Spec A[X]` and the complement of its zero section is
`Spec A[T;T⁻¹]`, both graded by the degree of the fibre coordinate.  This file proves the three
affine local statements behind Stacks 0FUH, each a comparison of weight components of de Rham
complexes:

1. multiplication by `Tⁿ` is an isomorphism from the weight-zero part of `Ω^p_{A[T;T⁻¹]/R}` onto
   its weight-`n` part, for every integer `n`;
2. the weight-zero part of the de Rham complex of `A[X]` over `R` is the de Rham complex of `A`
   over `R`;
3. for `n > 0` the restriction of forms along `A[X] → A[T;T⁻¹]` carries the weight-`n` part of
   `Ω^p_{A[X]/R}` isomorphically onto the weight-`n` part of `Ω^p_{A[T;T⁻¹]/R}`.

The first is immediate from the explicit description of the weight components of
`Ω^p_{A[T;T⁻¹]/R}`, which is available at every weight.  The other two need its polynomial
counterpart, which is proved here: a form of weight `n` on `A[X]` is `Xⁿ ω'` for `n = 0`, and
`Xⁿ ω' + X^{n-1} dX ∧ ω` for `n > 0`, with `ω'` and `ω` pulled back from `A`.  Clause (2) is the
case `n = 0`, where the `dX`-summand is absent because `dX` has weight one; clause (3) compares
the two descriptions, `X^{n-1} dX` and `Tⁿ dlog T` being the same form.

## Implementation notes

Both gradings are the one notion of weight of Stacks 0FU9,
`KaehlerDifferential.gradedDifferentialFormComponent`, taken for the grading of the algebra by
the degree of the fibre coordinate.  For `A[T;T⁻¹]` that grading is
`LaurentDeRham.weightGrading`, built from Mathlib's `AddMonoidAlgebra.grade`.  Mathlib has no
graded-algebra structure on `Polynomial`: the `AddMonoidAlgebra` one does not transport, since
`Polynomial` wraps `AddMonoidAlgebra` in a one-field structure and its submodules are therefore
submodules of a different type.  So `PolynomialDeRham.weightGrading` is defined directly as the
range of `Polynomial.monomial n`, which is the exact analogue of Mathlib's
`AddMonoidAlgebra.grade_eq_lsingle_range`, and the two graded components are then two instances
of one definition.

The explicit description of the polynomial weight components is proved in both directions by
reduction to the homogeneous generators `a₀ ⋅ da₁ ∧ ⋯ ∧ da_p`, exactly as for `A[T;T⁻¹]` in
`StacksFrontier.RingTheory.DeRham.LaurentResidue`.  The one asymmetry is that the free generator of
the complementary summand is `dX`, of weight one, rather than `dlog T`, of weight zero: the
weight-`n` forms are `Xⁿ ω' + X^{n-1} dX ∧ ω`, so the second summand is absent at `n = 0`, and
that is exactly what makes clauses (2) and (3) differ from clause (1).

Clause (3) needs `A[T;T⁻¹]` as an `A[X]`-algebra over `R`.  Mathlib has the algebra structure,
`LaurentPolynomial.algebraPolynomial`, but not the scalar tower over `R`, which is supplied here
as `PolynomialDeRham.isScalarTowerLaurent`.

The source statement of clause (2) is printed as `Ω^•_{X/S} = Ω^•_{L/X, 0}`, and that of clause
(3) as `Ω^p_{L/X, n} = Ω^p_{L^⋆/S, n}`; in both the subscript `L/X` is a typo for `L/S`.
Relative to `X` the module `Ω^1_{L/X}` is generated over `O_L` by `dT`, which has weight one, so
`Ω^1_{L/X, 0}` vanishes while `Ω^1_{X/S}` does not, and `Ω^p_{L/X, n}` is zero for `p ≥ 2` while
`Ω^p_{L^⋆/S, n}` is not.  What is formalized here is the intended relative-to-`S` statement,
which is also what the paragraph preceding the lemma in the source supports.

## References

* [Stacks Project, Tag 0FUH](https://stacks.math.columbia.edu/tag/0FUH), the three comparisons of
  weight components for the total space of a line bundle; what is proved here are its omitted
  local calculations
* [Stacks Project, Tag 0FU9](https://stacks.math.columbia.edu/tag/0FU9), the grading of the de
  Rham complex of a graded algebra
-/

open CategoryTheory Function KaehlerDifferential Polynomial

open scoped LaurentPolynomial TensorProduct

@[expose] public section

noncomputable section

universe u

namespace KaehlerDifferential

/-- The maps of relative forms compose along a tower `B → C → E` of `R`-algebras: the map
induced by `B → E` is the map induced by `B → C` followed by the map induced by `C → E`. -/
theorem mapExteriorPower_mapExteriorPower (R B C E : Type u) [CommRing R] [CommRing B]
    [CommRing C] [CommRing E] [Algebra R B] [Algebra R C] [Algebra R E] [Algebra B C]
    [Algebra B E] [Algebra C E] [IsScalarTower R B C] [IsScalarTower R B E]
    [IsScalarTower B C E] [IsScalarTower R C E] (p : ℕ) (ω : ↥(⋀[B]^p (Ω[B⁄R]))) :
    mapExteriorPower R C E p (mapExteriorPower R B C p ω) = mapExteriorPower R B E p ω := by
  refine LinearMap.congr_fun (LinearMap.ext_on
    (Crystalline.span_range_smul_ιMulti_eq_top (R := R) (D R B) (span_range_derivation R B) p)
    (f := (mapExteriorPower R C E p).restrictScalars R ∘ₗ
      (mapExteriorPower R B C p).restrictScalars R)
    (g := (mapExteriorPower R B E p).restrictScalars R) ?_) ω
  rintro _ ⟨b, rfl⟩
  have hmap (x : B) : map R R C E (map R R B C (D R B x)) = map R R B E (D R B x) :=
    LinearMap.congr_fun (map_comp_map R B C E) (D R B x)
  simp only [LinearMap.coe_comp, comp_apply, LinearMap.coe_restrictScalars, map_smul,
    LinearMap.map_smul_of_tower, mapExteriorPower_ιMulti, hmap]

end KaehlerDifferential

namespace PolynomialDeRham

section Laurent

open LaurentPolynomial

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-! ### Comparison with the Laurent polynomial algebra -/

/-- `A[T;T⁻¹]` is an `A[X]`-algebra over `R`: the inclusion `A[X] → A[T;T⁻¹]` of the total space
of a line bundle into the complement of its zero section is a map of `R`-algebras. -/
instance isScalarTowerLaurent : IsScalarTower R A[X] A[T;T⁻¹] :=
  .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A A[X], IsScalarTower.algebraMap_apply R A A[T;T⁻¹],
      algebraMap_eq_toLaurent, Polynomial.algebraMap_eq, Polynomial.toLaurent_C,
      LaurentPolynomial.C_eq_algebraMap]

end Laurent

end PolynomialDeRham

end

end

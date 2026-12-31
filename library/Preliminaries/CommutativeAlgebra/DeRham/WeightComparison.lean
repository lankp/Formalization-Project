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
# Relative forms along a tower of algebras

Let `B → C → E` be a tower of `R`-algebras. The maps `Ω^p_{B/R} → Ω^p_{C/R} → Ω^p_{E/R}` of relative
forms compose to the map of `B → E`. An example is `A → A[X] → A[T;T⁻¹]`, the inclusion of the total
space of a trivial line bundle and of the complement of its zero section, for which the scalar tower
over `R` is given here.

## Main results

* `KaehlerDifferential.mapExteriorPower_mapExteriorPower`: the maps of relative forms compose.
* `PolynomialDeRham.isScalarTowerLaurent`: `A[X] → A[T;T⁻¹]` is a map of `R`-algebras.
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

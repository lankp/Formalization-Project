/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/ResolutionPostnikov.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.TransformedComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxHomVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.FullyFaithfulNegativeExt
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Terms
public import Preliminaries.DerivedCategories.DerivedCategory.PostnikovHeartResolution

/-!
# The two Postnikov systems of [Stacks, Section 0G07]

Let `k` be a field, `X` a proper smooth `k`-scheme, `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear
exact fully faithful functor and `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0` a resolution of the diagonal.
This file builds the infinite Postnikov systems `M₀, M₁, …` of the complex (0G09)
`⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀` in `D(𝒪_{X ×_k X})` and `K₀, K₁, …` of the transformed complex (0G0A)
`⋯ → ℰ₁ ⊠ F(𝒢₁) → ℰ₀ ⊠ F(𝒢₀)` in `D(𝒪_{X ×_k Y})`. Both exist because their terms have no
negative `Ext` between each other (`AlgebraicGeometry.subsingleton_hom_shift_derivedBox`).

The complex (0G09) is read as the transformed complex at `F = 𝟭`, i.e. through derived external
products; its terms are the external tensor products placed in degree zero
(`AlgebraicGeometry.boxSingleHom`), compatibly with the differentials, so the complex of their
`H⁰` is the resolution of `𝒪_Δ`. Consequently `Mₙ⟦n⟧` is an extension of `𝒪_Δ[0]` by an object
concentrated in degree `-n`
(`CategoryTheory.Triangulated.SequentialPostnikovSystem.exists_distTriang_shift_obj`).

## Main definitions

* `AlgebraicGeometry.DiagonalResolution.origTerm`, `.origDiff`: the complex (0G09).

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

namespace DiagonalResolution

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} (R : DiagonalResolution A.hom)

/-- The identity functor of `D_perf(𝒪_X)` is `k`-linear. -/
theorem id_linear :
    letI := modulesLinear k A; letI := modulesLinear k A;
    (𝟭 (PerfectDerivedCategory A.left)).Linear k := by
  let := modulesLinear k A
  infer_instance

/-- A second factor of the resolution, placed in degree zero, is perfect. -/
theorem isPerfect_single_right (i : ℕ) :
    IsPerfect (X := A.left.toRingedSpace)
      ((DerivedCategory.singleFunctor A.left.Modules 0).obj (R.right i)) :=
  isPerfect_singleFunctor_of_isFiniteLocallyFree A.left (R.right i) (R.right_finiteLocallyFree i)

/-- **The complex (0G09)** `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀` of derived external products. -/
abbrev origTerm (i : ℕ) : DerivedCategory (pullback A.hom A.hom).Modules :=
  AlgebraicGeometry.transformedTerm A A R (𝟭 _) R.isPerfect_single_right i

variable [IsProper A.hom]

/-- The differentials of the complex (0G09). -/
abbrev origDiff (i : ℕ) : R.origTerm (i + 1) ⟶ R.origTerm i :=
  AlgebraicGeometry.transformedDifferential A A R (𝟭 _) R.isPerfect_single_right
    (id_linear (A := A)) i

/-! ### The terms are the external tensor products in degree zero -/

variable [Smooth A.hom]

omit [IsProper A.hom] [Smooth A.hom] in
/-- The complex of external tensor products is exact in positive degrees. -/
theorem exact_boxDifferential (n : ℕ) :
    (ShortComplex.mk (R.boxDifferential (n + 1)) (R.boxDifferential n)
      (R.boxDifferential_comp n)).Exact := by
  have h := (R.complex.exactAt_iff' (n + 3) (n + 2) (n + 1) (by simp) (by simp)).1
    (R.acyclic (n + 2))
  let φ : ShortComplex.mk (R.complex.d (n + 3) (n + 2)) (R.complex.d (n + 2) (n + 1))
      (R.complex.d_comp_d _ _ _) ⟶ ShortComplex.mk (R.boxDifferential (n + 1))
        (R.boxDifferential n) (R.boxDifferential_comp n) :=
    { τ₁ := (R.termIso (n + 2)).hom, τ₂ := (R.termIso (n + 1)).hom, τ₃ := (R.termIso n).hom
      comm₁₂ := by simp [boxDifferential]
      comm₂₃ := by simp [boxDifferential] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h

/-- `𝒪_Δ`, the structure sheaf of the diagonal. -/
abbrev diagonalModule : (pullback A.hom A.hom).Modules :=
  (Scheme.Modules.pushforward (pullback.diagonal A.hom)).obj (SheafOfModules.unit _)

/-! ### The Postnikov systems -/

omit [IsProper A.hom] [Smooth A.hom] in
/-- A positive shift of an object in degrees `≤ 0` has no morphism to an object in degrees
`≥ 0`. -/
theorem subsingleton_hom_shift_of_isLE_of_isGE {W : Scheme.{u}} {K L : DerivedCategory W.Modules}
    (hK : K.IsLE 0) (hL : L.IsGE 0) (s : ℤ) (hs : 0 < s) : Subsingleton (K⟦s⟧ ⟶ L) := by
  have h : (K⟦s⟧).IsLE (-s) := DerivedCategory.TStructure.t.isLE_shift K 0 s (-s) (by omega)
  exact ⟨fun a b =>
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE a (-s) 0 (by omega) h hL).trans
      (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE b (-s) 0 (by omega) h hL).symm⟩

end DiagonalResolution

end AlgebraicGeometry

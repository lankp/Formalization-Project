/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulTruncatedOrthogonality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulVanishing.OpenComplement
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
import all Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Duality.KoszulOrthogonality.Abstract

/-!
# Truncated orthogonality to an object killed by the left adjoint

Let `L ⊣ R` be an adjunction between the derived categories of two abelian categories, with `L`
triangulated, and let `K` be an object of the source killed by `L`. For an integer `a` and an
object `E` of the source consider the two conditions

1. the truncation `τ_{≤a}(E ⟶ R (L E))` of the unit is invertible, and
2. every morphism `K⟦-n⟧ ⟶ E` vanishes for every `n ≤ a`.

If `K` is concentrated in degrees `≤ 0`, then (1) at `a` implies (2) at `a`. If every object `M`
killed by `L` with no morphism from `K⟦-n⟧` for `n ≤ a` has vanishing homology in degrees `≤ a`,
then (2) at `a + 1` implies (1) at `a`.

For `j : U ⟶ X = Spec A` the inclusion of `U = ⋃ᵢ D(fᵢ)`, `L = j^*`, `R = Rj_*` and `K` the
sheafified Koszul complex of `f₁, …, f_r`, this gives [Stacks, Tag 0GEK] for `E ∈ D_QCoh(𝒪_X)`,
corrected per `errata.md`: (1) at `a` implies (2) at `a`, and (2) at `a + 1` implies (1) at `a`.
The published "(2) implies (1)" at the same index `a` is false
(`DCAG.Koszul.Errata.erratum_0GEK`); the published "(1) implies (2) with `a` replaced by
`a - 1`" follows from (1) at `a` implies (2) at `a`.

Both indices are sharp. Take `A = k[x]`, `f = (x)`, so that `U = D(x)` and `K = (A --x--> A)` is
concentrated in degrees `-1, 0`.

* For `E = 𝒪_X` the Hom-complex `Hom^•(K, A)` is `A --x--> A` in degrees `0, 1`, so its
  cohomology is `0` in degree `0` and `A/x` in degree `1`. Its terms are free, and `X` is affine,
  so these are the Hom-groups of `D(𝒪_X)`: every morphism `K⟦m⟧ ⟶ 𝒪_X` with `m ≥ 0` vanishes,
  and (2) holds at `a = 0`. But `Rj_*(𝒪_U) = A[1/x]` in degree `0` and
  `A ⟶ A[1/x]` is not invertible, so (1) fails at `a = 0`. Hence (2) at `a` does **not** imply
  (1) at `a`.
* For `E` the structure sheaf of the origin one has `E|_U = 0`, so (1) holds at `a = -1`; but
  `K ⟶ E` is the nonzero map onto `H^0(K) = A/x = E`, so (2) fails at `a = 0`. Hence (1) at `a`
  does **not** imply (2) at `a + 1`.

## Main results

* `DCAG.DerivedTruncation.subsingleton_hom_shift_one_of_subsingleton_hom`: shifting the target
  of a Hom-group by one is shifting its source by minus one.

## References

* [Stacks Project, Tag 0GEK](https://stacks.math.columbia.edu/tag/0GEK)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

namespace DCAG.DerivedTruncation

universe w₁ w₂ v₁ v₂ u₁ u₂

/-! ### Shifting a Hom-group -/

/-- If every morphism `K⟦m'⟧ ⟶ E` vanishes and `m' + 1 = m`, then every morphism
`K⟦m⟧ ⟶ E⟦1⟧` vanishes. -/
theorem subsingleton_hom_shift_one_of_subsingleton_hom {A : Type u₁} [Category.{v₁} A]
    [HasShift A ℤ] {K E : A} (m m' : ℤ) (hm : m' + 1 = m)
    (h : Subsingleton (K⟦m'⟧ ⟶ E)) : Subsingleton (K⟦m⟧ ⟶ E⟦(1 : ℤ)⟧) := by
  have hα := (shiftFunctorAdd' A m (-1) m' (by omega)).app K
  have hβ := (shiftFunctorCompIsoId A (1 : ℤ) (-1) (by omega)).app E
  exact ⟨fun u v ↦ (shiftFunctor A (-1 : ℤ)).map_injective <| (cancel_mono hβ.hom).mp
    ((cancel_epi hα.hom).mp (h.allEq (hα.hom ≫ (shiftFunctor A (-1 : ℤ)).map u ≫ hβ.hom)
      (hα.hom ≫ (shiftFunctor A (-1 : ℤ)).map v ≫ hβ.hom)))⟩

end DCAG.DerivedTruncation

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/KoszulResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Closed.Transport
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BigEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SheafCoproduct
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Koszul complex of a surjective étale cover resolves the constant sheaf

Let `X` be an algebraic space over a scheme `S` and let `U` be an algebraic space étale over
`X` whose structure morphism is surjective.  The augmentation `K^• ⟶ ℤ[0]` of the Koszul
complex of the trace `j_{U!} ℤ ⟶ ℤ` is then a quasi-isomorphism, so `K^•` is a resolution of
the constant sheaf of integers on the spaces-étale site of `X`.

## Main results

* `exteriorPower.contract_exact_of_apply_eq_one` and
  `exteriorPower.augmentation_exact_of_apply_eq_one`: a linear form taking the value `1` on
  some vector makes its augmented Koszul complex exact, the contracting homotopy of
  Stacks 0626 being left multiplication by that vector.

## Implementation notes

Exactness in positive degrees needs no surjectivity hypothesis, and is checked before
sheafification, objectwise on the spaces-étale site: over an object `V` admitting a morphism
to `U` the trace takes the value `1` on the generator of `j_{U!} ℤ` attached to that morphism,
so the Koszul complex of sections over `V` is contractible, while over an object admitting no
morphism to `U` the free abelian presheaf has no nonzero section and all the exterior powers
of positive degree vanish.  Sheafification is exact, so it carries these exact sequences of
presheaves to exact sequences of sheaves.

Surjectivity of `U ⟶ X` enters only through the augmentation in degree `0`: it makes the
single morphism from `U` to the final object of the spaces-étale site a covering, so every
object of the site is covered by objects admitting a morphism to `U`, over which the trace is
surjective.  Hence the augmentation is locally surjective, so an epimorphism after
sheafification.

## References

* [Stacks Project, Tag 0723](https://stacks.math.columbia.edu/tag/0723)
* [Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CliffordAlgebra ExteriorAlgebra Opposite

universe w v u

/-! ### The Koszul complex of a linear form of trace one is exact -/

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Contraction by `d` and left multiplication by `e` form a homotopy for multiplication by
the scalar `d e` on the exterior powers: `d e • x = d(e ∧ x) + e ∧ d(x)`. -/
@[ega "III 1.1.7" "partial"]
theorem contract_wedgeLeft_add_wedgeLeft_contract (d : Module.Dual R M) (e : M) (n : ℕ)
    (x : ⋀[R]^(n + 1) M) :
    contract d (n + 1) (wedgeLeft e (n + 1) x) + wedgeLeft e n (contract d n x) = d e • x := by
  refine Subtype.ext ?_
  push_cast [Submodule.coe_add, coe_contract, coe_wedgeLeft, SetLike.val_smul]
  rw [contractLeft_ι_mul]
  abel

/-- A linear form taking the value `1` on a vector `e` makes its Koszul complex exact: left
multiplication by `e` is a contracting homotopy, by the identity of Stacks 0626. -/
theorem contract_exact_of_apply_eq_one (d : Module.Dual R M) {e : M} (he : d e = 1) (n : ℕ) :
    Function.Exact (contract d (n + 1)) (contract d n) := by
  intro y
  refine ⟨fun hy => ⟨wedgeLeft e (n + 1) y, ?_⟩, ?_⟩
  · have h := contract_wedgeLeft_add_wedgeLeft_contract d e n y
    rwa [hy, map_zero, add_zero, he, one_smul] at h
  · rintro ⟨z, rfl⟩
    exact contract_contract d n z

end exteriorPower

end

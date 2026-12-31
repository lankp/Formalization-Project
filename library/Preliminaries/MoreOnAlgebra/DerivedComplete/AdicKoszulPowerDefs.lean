/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/AdicKoszulPowerDefs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.DerivedComplete.CompleteKoszulPowers
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs

/-!
# The inverse system of Koszul complexes on powers

Let `f` be a finite sequence in a commutative ring `A`. The Koszul complexes on the powers
`f₁ⁿ, …, f_rⁿ` form an inverse system, with compatible maps from `A` in degree zero.

## Main definitions

* `AdicKoszul.koszulPowerTransition`: the transition maps.
* `AdicKoszul.koszulPowerUnitChain`, `AdicKoszul.koszulPowerUnit`: the maps from `A`, for chain and
  for cochain complexes.

## Implementation notes

The index `n` stands for the power `n + 1`.

## References

* [Stacks Project, Tag 0BKC](https://stacks.math.columbia.edu/tag/0BKC)
* [Stacks Project, Tag 091Z](https://stacks.math.columbia.edu/tag/091Z)
* [Bhatt--Scholze, *Projectivity of the Witt vector affine Grassmannian*][BS]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

namespace AdicKoszul

variable {A : Type u} [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- The transition map from the Koszul complex on the powers `m + 1` to that on the powers `n + 1`,
for `n ≤ m`. -/
@[ega "III 1.1.6"]
def koszulPowerTransition {r : ℕ} (f : Fin r → A) :
    ∀ (m n : ℕ), n ≤ m →
      (Koszul.seqComplex (fun i ↦ f i ^ (m + 1)) ⟶
        Koszul.seqComplex (fun i ↦ f i ^ (n + 1))) :=
  Classical.choose (_root_.koszulPowerComplexes_form_inverseSystem f)

/-- The map from `A` in degree zero to the Koszul complex on the powers `n + 1`, compatible with the
transition maps. -/
def koszulPowerUnitChain {r : ℕ} (f : Fin r → A) : ∀ n : ℕ,
    (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A) ⟶
      Koszul.seqComplex (fun i ↦ f i ^ (n + 1)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (_root_.koszulPowerComplexes_form_inverseSystem f))))

/-- The map `koszulPowerUnitChain` for cochain complexes. -/
def koszulPowerUnit {r : ℕ} (f : Fin r → A) (n : ℕ) :
    ((CochainComplex.singleFunctors (ModuleCat.{u} A)).functor 0).obj (ModuleCat.of A A) ⟶
      (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
        (Koszul.seqComplex (fun i ↦ f i ^ (n + 1))) :=
  HomologicalComplex.mkHomFromSingle
    ((koszulPowerUnitChain f n).f 0 ≫
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat (i := 0) rfl).inv)
    (fun i hi ↦ by
      change 0 + 1 = i at hi
      simp only [zero_add] at hi
      subst i
      apply (HomologicalComplex.isZero_extend_X
        (Koszul.seqComplex (fun i ↦ f i ^ (n + 1)))
        ComplexShape.embeddingDownNat 1 ?_).eq_of_tgt
      intro j
      change -(j : ℤ) ≠ 1
      lia)

/-- The derived category of `R`-modules has countable products. -/
local instance derivedCountableProducts (R : Type u) [CommRing R] :
    HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{v} R)) :=
  DerivedCategory.hasProductsOfShape

end AdicKoszul

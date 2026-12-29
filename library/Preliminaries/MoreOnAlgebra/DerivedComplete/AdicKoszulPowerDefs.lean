/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/AdicKoszulPowerDefs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedComplete.CompleteKoszulPowers
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The canonical tensor--Koszul tower and Koszul derived completions

The canonical tensor--Koszul tower and its functorial derived-limit data are shared by the
characterisation of derived completeness through Koszul complexes (Stacks 091Z) and by the
auxiliary constructions used in its proof.

## Implementation notes

A functor, a natural unit, and natural projections are supplied together, for all complexes.
The projections exhibit the defining Milnor triangle. Ring and module universes are independent:
`ULift` is used only inside the tensor calculation, while the completion stays in the original
derived category. The ring-only Koszul system has the ring's universe; arbitrary coefficient
complexes enter through `AdicKoszul.tensorKoszulPowerSystem`. The chain-complex convention places
the Koszul complexes in nonnegative homological degrees; extending along `j ↦ -j` places them in
the source's nonpositive cohomological degrees.

## References

* [The Stacks Project, Tag 091Z](https://stacks.math.columbia.edu/tag/091Z)
* [Bhatt--Scholze, *Projectivity of the Witt vector affine Grassmannian*][BS]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

namespace AdicKoszul

variable {A : Type u} [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- The canonical transition map between Koszul complexes on two positive powers of a finite
sequence, selected from the inverse system of Stacks 0BKC. -/
@[ega "III 1.1.6"]
public noncomputable def koszulPowerTransition {r : ℕ} (f : Fin r → A) :
    ∀ (m n : ℕ), n ≤ m →
      (Koszul.seqComplex (fun i ↦ f i ^ (m + 1)) ⟶
        Koszul.seqComplex (fun i ↦ f i ^ (n + 1))) :=
  Classical.choose (_root_.koszulPowerComplexes_form_inverseSystem f)

/-- The canonical map from the ring in degree zero to a Koszul complex on a positive power of a
finite sequence, selected compatibly with `AdicKoszul.koszulPowerTransition` from Stacks 0BKC. -/
public noncomputable def koszulPowerUnitChain {r : ℕ} (f : Fin r → A) : ∀ n : ℕ,
    (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A) ⟶
      Koszul.seqComplex (fun i ↦ f i ^ (n + 1)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (_root_.koszulPowerComplexes_form_inverseSystem f))))

/-- The canonical map from `A[0]` to the cohomologically indexed Koszul complex on the
`(n + 1)`-st powers of `f`. -/
public noncomputable def koszulPowerUnit {r : ℕ} (f : Fin r → A) (n : ℕ) :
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
      omega)

/-- The derived category of `R`-modules has countable products, in every module universe. -/
local instance derivedCountableProducts (R : Type u) [CommRing R] :
    HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{v} R)) :=
  DCAG.DerivedProducts.hasProductsOfShape_derivedCategory

end AdicKoszul

end

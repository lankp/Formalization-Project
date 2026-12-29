/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/HigherVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.HomologicalAlgebra.AbutsToVanishing
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.DerivedCategories.HomBicomplexCohomology
public import Preliminaries.HomologicalAlgebra.AbutsToMap
public import Preliminaries.HomologicalAlgebra.AbutsToTransport
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.DerivedCategories.HomBicomplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Sites.Abelian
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
public import Preliminaries.CohomologyOnSites.Spaces.AlternatingCech.KoszulResolution
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementDistinct

/-!
# Higher vanishing for quasi-coherent sheaves on a quasi-compact separated algebraic space

Let `X` be a quasi-compact and separated algebraic space over a scheme `S`, let `f : U → X` be a
surjective, étale and separated morphism with `U` affine, and let `d` bound the degrees of the
fibres of `f`.  [Stacks, Tag 072B] asserts that `H^n(X, ℱ) = 0` for `n ≥ d` and every
quasi-coherent `𝒪_X`-module `ℱ`.  The alternating Čech spectral sequence of [Stacks, Tag 0728]
has first page `E₁^{p,q} = H^q(U_p, ℱ|_{U_p} ⊗_ℤ ℤ(χ_p))`, for `U_p = W_p/S_{p+1}` the quotient
of the complement `W_p` of the diagonals in the `(p+1)`-fold self-product of `U` over `X`, and
converges to `H^{p+q}(X, ℱ)`.

## Implementation notes

**The one input the library does not have.**  The first page of [Stacks, Tag 0728] is available
only in the row `q = 0`, as the group of `S_{p+1}`-anti-invariant sections of `ℱ` over `W_p`
(`AlgebraicGeometry.Space.SpacesEtale.exists_alternatingCechSignTwistedSpectralSequence`); the
higher rows are its `Ext` groups `Ext^q(K^p, ℱ)`, the identification with the cohomology of the
quotient `U_p` needing that quotient, which rests on [Stacks, Tag 071S] for a free action of a
finite group on an algebraic space.  Their vanishing for `q > 0` — the conjunction of the
affineness of `U_p`, of [Stacks, Tag 072A] and of [Stacks, Tag 01XB] — is the binder
`hUpVanishing`, in the `Ext` spelling the library's first page has.

**The form of the fibre bound.**  The source states the bound `d` as an upper bound for the size
of the fibres of `|U| → |X|`, but what its proof uses is the emptiness of `W_p` for `p ≥ d`, and
that follows from the *degree* bound of [Stacks, Tag 03JL] and not from a bound on the
cardinality of the topological fibres: over `X = Spec k` with `U = Spec k'` for a separable
quadratic extension `k'/k` the map `|U| → |X|` is a bijection while `W_1 = U ×_X U ∖ Δ` is
nonempty.  The fibre bound is therefore taken in the degree form, as
`AlgebraicGeometry.Space.HasUniversallyBoundedFibers` on an étale chart `c : W ⟶ X`, and the
emptiness of `W_p` above it is proved from that by
`AlgebraicGeometry.Space.SpacesEtale.exists_forall_isEmpty_points_diagonalComplement`; the
degree is existentially quantified because that predicate hides its own bound.

## References

* [Stacks Project, Tag 072B](https://stacks.math.columbia.edu/tag/072B)
* [Stacks Project, Tag 0728](https://stacks.math.columbia.edu/tag/0728)
* [Stacks Project, Tag 0727](https://stacks.math.columbia.edu/tag/0727)
* [Stacks Project, Tag 0726](https://stacks.math.columbia.edu/tag/0726)
* [Stacks Project, Tag 072A](https://stacks.math.columbia.edu/tag/072A)
* [Stacks Project, Tag 071S](https://stacks.math.columbia.edu/tag/071S)
* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.Sheaf

/-- **A sheaf has a zero group of sections over an object covered by the empty sieve.** -/
theorem isZero_obj_of_bot_mem {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Type*} [Category A] [Preadditive A] (F : Sheaf J A) {V : C}
    (hV : (⊥ : Sieve V) ∈ J V) : IsZero (F.obj.obj (op V)) := by
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨_, -, hu⟩ := F.property (F.obj.obj (op V)) (⊥ : Sieve V) hV
    (fun _ _ hf => hf.elim) (fun _ _ _ _ _ _ _ h₁ => h₁.elim)
  exact (hu _ fun _ _ hf => hf.elim).trans (hu _ fun _ _ hf => hf.elim).symm

end CategoryTheory.Sheaf

end

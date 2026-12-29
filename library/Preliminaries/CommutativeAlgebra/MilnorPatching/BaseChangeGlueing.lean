/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MilnorPatching/BaseChangeGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.Tor1Vanishing
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.NilpotentIdeal
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.LocalRing.Pullback
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.CategoricalPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.RingHom.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Gluing modules along a ring fibre square

For a ring map `φ : R →+* S`, a `φ`-semilinear map `f : M → N` exhibits `N` as the base change
of `M` along `φ` when the induced `S`-linear map `S ⊗_R M ⟶ N` is bijective. Let
`B' = B ×_A A'` be a ring fibre product with `A' ⟶ A` surjective, and let `M = N ×_K N'` be the
fibre product of a `B`-module `N` and an `A'`-module `N'` whose base changes to `A` are both `K`.
Then `N` and `N'` are the base changes of `M`, and `M` is flat over `B'` when `N` and `N'` are
flat. A flat `B'`-module embeds into its two base changes, and a `B'`-module whose base changes
generate `N` and `N'` maps onto `M`. The same statements hold for a relative Milnor square, the
base change of the fibre square along a ring map `B' ⟶ D'`.

## Main definitions

* `MilnorPatching.liftAlong`: the `S`-linear map `S ⊗_R M ⟶ N`, `s ⊗ m ↦ s • f m`, of a
  `φ`-semilinear map `f`.
* `MilnorPatching.IsBaseChangeAlong`: `f` exhibits `N` as the base change of `M` along `φ`.

## References

* [Stacks Project, Tag 07RU](https://stacks.math.columbia.edu/tag/07RU)
* [Stacks Project, Tag 0D2I](https://stacks.math.columbia.edu/tag/0D2I)
* [Stacks Project, Tag 08IG](https://stacks.math.columbia.edu/tag/08IG)
* [Stacks Project, Tag 08KJ](https://stacks.math.columbia.edu/tag/08KJ)
* [Stacks Project, Tag 08KK](https://stacks.math.columbia.edu/tag/08KK)
* [Stacks Project, Tag 08KM](https://stacks.math.columbia.edu/tag/08KM)
* [Stacks Project, Tag 07RW](https://stacks.math.columbia.edu/tag/07RW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

universe u

namespace MilnorPatching

section BaseChangeAlong

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- A `φ`-semilinear map read as an `R`-linear map, `N` carrying the `R`-module structure
obtained by restricting scalars along `φ`. -/
@[ega "II 1.7.2" "partial"]
def semilinearToLinear (f : M →ₛₗ[φ] N) :
    letI : Module R N := Module.compHom N φ
    M →ₗ[R] N :=
  letI : Module R N := Module.compHom N φ
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r m => f.map_smulₛₗ r m }

/-- The `S`-linear map `S ⊗_R M ⟶ N`, `s ⊗ m ↦ s • f m`, of a `φ`-semilinear map. -/
def liftAlong (f : M →ₛₗ[φ] N) :
    letI := φ.toAlgebra
    S ⊗[R] M →ₗ[S] N :=
  letI := φ.toAlgebra
  letI : Module R N := Module.compHom N φ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  (semilinearToLinear φ f).liftBaseChange S

/-- `liftAlong φ f` sends `s ⊗ m` to `s • f m`. -/
theorem liftAlong_tmul (f : M →ₛₗ[φ] N) (s : S) (m : M) :
    letI := φ.toAlgebra
    liftAlong φ f (s ⊗ₜ m) = s • f m := rfl

/-- `liftAlong φ f` sends `1 ⊗ m` to `f m`. -/
theorem liftAlong_one_tmul (f : M →ₛₗ[φ] N) (m : M) :
    letI := φ.toAlgebra
    liftAlong φ f (1 ⊗ₜ m) = f m := by
  let := φ.toAlgebra
  exact (liftAlong_tmul φ f 1 m).trans (one_smul S (f m))

/-- **`f` exhibits `N` as the base change of `M` along `φ`**: the `S`-linear map
`S ⊗_R M ⟶ N`, `s ⊗ m ↦ s • f m`, is bijective. -/
abbrev IsBaseChangeAlong (f : M →ₛₗ[φ] N) : Prop :=
  Function.Bijective (liftAlong φ f)

variable {φ}

/-- A base change along `φ` is Mathlib's `IsBaseChange` for the algebra structure of `φ`. -/
theorem isBaseChangeAlong_iff_isBaseChange (f : M →ₛₗ[φ] N) :
    IsBaseChangeAlong φ f ↔
      letI := φ.toAlgebra
      letI : Module R N := Module.compHom N φ
      haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      IsBaseChange S (semilinearToLinear φ f) := by
  let := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine ⟨fun h => IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h)
    fun m => liftAlong_one_tmul φ f m, fun h => ?_⟩
  have e : liftAlong φ f = h.equiv.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun s m => ?_
    rw [liftAlong_tmul, LinearEquiv.coe_coe, IsBaseChange.equiv_tmul]
    rfl
  change Function.Bijective (liftAlong φ f)
  rw [e]
  exact h.equiv.bijective

/-- Post-composing `liftAlong φ f` with an `S`-linear `g` gives `liftAlong φ f'` when
`g ∘ f = f'`. -/
private theorem comp_liftAlong_eq {f : M →ₛₗ[φ] N} {N' : Type u} [AddCommGroup N'] [Module S N']
    {f' : M →ₛₗ[φ] N'} (g : N →ₗ[S] N') (hg : ∀ m, g (f m) = f' m) :
    letI := φ.toAlgebra
    ⇑g ∘ liftAlong φ f = liftAlong φ f' := by
  let := φ.toAlgebra
  refine funext fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul s m =>
    change g (s • f m) = s • f' m
    rw [map_smul, hg]
  | add x y hx hy => simp only [Function.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- A linear map between two base changes of the same module, compatible with the two
structure maps, is bijective. -/
theorem IsBaseChangeAlong.bijective_of_comp {f : M →ₛₗ[φ] N} (hf : IsBaseChangeAlong φ f)
    {N' : Type u} [AddCommGroup N'] [Module S N'] {f' : M →ₛₗ[φ] N'}
    (hf' : IsBaseChangeAlong φ f') (g : N →ₗ[S] N') (hg : ∀ m, g (f m) = f' m) :
    Function.Bijective g :=
  (Function.Bijective.of_comp_iff (⇑g) hf).1 (comp_liftAlong_eq g hg ▸ hf')

end BaseChangeAlong

end MilnorPatching

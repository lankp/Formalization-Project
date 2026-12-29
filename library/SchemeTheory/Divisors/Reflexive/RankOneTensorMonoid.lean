/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneTensorMonoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Skeletal
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
import SchemeTheory.PropertiesOfSchemes.Dimension
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import Preliminaries.MoreOnAlgebra.LocalizedEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Preliminaries.CommutativeAlgebra.Depth.Nakayama
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.GroupTheory.GroupAction.Ring
import Preliminaries.MoreOnAlgebra.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Localization.Module
import Preliminaries.CommutativeAlgebra.Depth.Localization
import Preliminaries.CommutativeAlgebra.Depth.ShortExact
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
import Preliminaries.CommutativeAlgebra.Serre.Criterion
import Preliminaries.CommutativeAlgebra.Serre.Defs
import Preliminaries.Topology.Dimension.Krull
import Mathlib.Algebra.Module.LocalizedModule.AtPrime
import Mathlib.RingTheory.TensorProduct.Basic
import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Mathlib.RingTheory.KrullDimension.Module
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth
import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.ReesExchange
import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.LocalRingMap
import Preliminaries.CommutativeAlgebra.RegularLocalRing.MaximalCohenMacaulay
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
import Preliminaries.SheavesOfModules.StalkFreeBridge.Comparison
import SchemeTheory.Varieties.FiberRank.GenericPoint
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor monoid of rank one coherent reflexive modules

Let `X` be an integral locally Noetherian scheme and `𝒞` the category of coherent reflexive
`𝒪_X`-modules with its hull tensor product `ℱ ⊗_𝒞 𝒢 = (ℱ ⊗_{𝒪_X} 𝒢)^∨∨`.  A coherent module
has *rank one* when its fibre rank at the generic point is one.  The hull tensor product
preserves rank one, and on isomorphism classes of rank one coherent reflexive modules it is a
commutative monoid law with the structure sheaf as its unit.

## Main definitions

* `HasRankOne F`: the fibre rank of `ℱ` at the generic point is one.
* `RankOneReflexiveModules X`: the rank one coherent reflexive modules, a full subcategory.

## Implementation notes

**What of Tag 0EBL is here and what is not.**  The tag has two assertions: that
`(ℋom_{𝒪_X}(ℱ, 𝒪_X) ⊗_{𝒪_X} 𝒢)^∨∨ → ℋom_{𝒪_X}(ℱ, 𝒢)` is an isomorphism, and that the rule
`ℱ, 𝒢 ↦ (ℱ ⊗_{𝒪_X} 𝒢)^∨∨` is an abelian *group* law on isomorphism classes of rank one
coherent reflexive modules.  This file proves the monoid part of the second assertion — the
operation is well defined, associative, commutative and unital — and no declaration here claims
more.  The two remaining parts of the tag need normality, which this file does not assume, and
live elsewhere: the first assertion is
`AlgebraicGeometry.CoherentReflexive.isIso_dualTensorHullToSheafHom` of
`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/DualTensorInternalHom.lean`, and the inverses
are `AlgebraicGeometry.CoherentReflexive.rankOneSkeletonCommGroup` of
`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneWeilClassSurjective.lean`, whose
multiplication is the law defined here on the nose
(`rankOneSkeletonCommGroup_toCommMonoid`).

**Normality is not assumed.**  The tag states its hypotheses for a normal scheme, and
normality is genuinely needed for inverses: on the spectrum of the nonnormal domain
`k[y, x², xy, x³]` a rank one coherent reflexive module need not have a tensor inverse, which is
`AlgebraicGeometry.not_forall_fiberRank_one_tensorObj_dualObj_iso_unit` of
`StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/RankOneNotInvertible.lean`.  The monoid law
needs no such hypothesis, so it is stated without one.

**Rank one is measured at the generic point** by `AlgebraicGeometry.Scheme.Modules.fiberRank`,
the rank function of [Stacks, Tag 05P2], which is the spelling the counterexample just cited
uses.  On an integral scheme the local ring at the generic point is a field, so every stalk
there is free; that is what makes the fibre rank multiplicative under the tensor product
(`Module.finrank_tensorProduct`) and insensitive to taking the reflexive hull
(`AlgebraicGeometry.Scheme.Modules.fiberRank_reflexiveHull_eq_of_free_stalk`).

**Two module structures on a stalk.**  The isomorphism `(ℱ ⊗ 𝒢)_x ≅ ℱ_x ⊗ 𝒢_x` of
[Stacks, Tag 01CB] is linear for the scalar action built in that tag, which is equal to but not
syntactically Mathlib's.  `finrank_stalk_tensorSheaf` takes the three module structures as
parameters together with `DCAG.SheafOfModules.stalkModule_eq`, so that they can be
substituted; this is the device of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/TensorBifunctorStalk.lean`.

**The group of isomorphism classes** is the skeleton of the full subcategory, as for the Picard
group in `library/Preliminaries/SheavesOfModules/PicardGroup/Basic.lean`; the monoid axioms are the
isomorphisms `tensorObjAssoc`, `tensorObjComm`, `unitTensorObj` and `tensorObjUnit` read
through `CategoryTheory.toSkeleton_eq_toSkeleton_iff`.

## References

* [Stacks Project, Tag 0EBL](https://stacks.math.columbia.edu/tag/0EBL)
* [Stacks Project, Tag 0EBH](https://stacks.math.columbia.edu/tag/0EBH)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf toDoubleDual)

open DCAG.SheafOfModules.TensorStalkRingedSpace (tensorStalkIso)

universe u

namespace AlgebraicGeometry.CoherentReflexive

-- The stalk module of a tensor product is indexed by `DCAG.SheafOfModules.Tensor.ringSheaf`,
-- which agrees with `structureSheafRing` only after it unfolds; instance search works at
-- `instances` transparency, so without this the canonical `stalkModule` is not even a candidate.
attribute [local instance_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

/-! ### The fibre rank of a tensor product at the generic point -/

/-- The sheafified tensor product of two `𝒪_X`-modules on a scheme, read as an `𝒪_X`-module.
This is a transport of spelling: the two types are definitionally equal. -/
noncomputable abbrev tensorModules {X : Scheme.{u}} (F G : X.Modules) : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
    ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))

/-- The fibre rank of a tensor product is the product of the fibre ranks, at a point where both
stalks are free.  The three module structures on the stalks are parameters, so that the scalar
action of [Stacks, Tag 01CB] — for which the comparison `(ℱ ⊗ 𝒢)_x ≅ ℱ_x ⊗ 𝒢_x` is linear — can
be substituted for Mathlib's. -/
theorem finrank_stalk_tensorSheaf {X : Scheme.{u}} (F G : X.Modules) (x : X)
    (iF : Module (X.presheaf.stalk x) (F.presheaf.stalk x))
    (iG : Module (X.presheaf.stalk x) (G.presheaf.stalk x))
    (iT : Module (X.presheaf.stalk x)
      ((tensorModules F G).presheaf.stalk x))
    (hF : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x = iF)
    (hG : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace G.val x = iG)
    (hT : DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
        ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))).val x = iT)
    (fF : @Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) _ _ iF)
    (fG : @Module.Free (X.presheaf.stalk x) (G.presheaf.stalk x) _ _ iG) :
    @Module.finrank _ _ _ _ iT =
      @Module.finrank _ _ _ _ iF * @Module.finrank _ _ _ _ iG := by
  subst hF
  subst hG
  subst hT
  have fF' : @Module.Free
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace F.val x) _ _
      (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x) := fF
  have fG' : @Module.Free
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace G.val x) _ _
      (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace G.val x) := fG
  exact (tensorStalkIso X.toRingedSpace x F G).finrank_eq.trans Module.finrank_tensorProduct

end AlgebraicGeometry.CoherentReflexive

end

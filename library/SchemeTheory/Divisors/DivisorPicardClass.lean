/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/DivisorPicardClass.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.DivisorSum.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import Preliminaries.CohomologyOfSheaves.Torsors.TensorOfGeneratorTorsors
public import SchemeTheory.Divisors.NormalSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Set.Function
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The Picard class of an effective Cartier divisor

Let `X` be a scheme. An effective Cartier divisor `D` on `X` has an invertible sheaf
`𝒪_X(D) = SheafHom(ℐ_D, 𝒪_X)`, so it has a class in the Picard group `Pic(X)` of isomorphism
classes of invertible `𝒪_X`-modules under tensor product. This file shows that
`D ↦ [𝒪_X(D)]` is additive: the sum of two effective Cartier divisors — the *product* `D * D'`
of their ideal sheaves — goes to the sum of their classes, the empty divisor `⊤` goes to `0`,
and the `n`-fold sum `D ^ n` goes to `n • [𝒪_X(D)]`. Dually `[𝒪_X(-D)] = -[𝒪_X(D)]`, and the
conormal sheaf `𝒞_{D/X}` of `D` has, as an invertible module on the closed subscheme `D`, the
class obtained by pulling `[𝒪_X(-D)]` back along `D ⟶ X`.

**Beware the notation.** On `AlgebraicGeometry.Scheme.IdealSheafData` the sum of divisors is the
product `*` of ideal sheaves and the `n`-fold sum is the power `^`; Mathlib's `Add` on
`IdealSheafData` is `⊔`, which is scheme-theoretic intersection and is *not* divisor addition.
Every statement below is phrased in `*` and `^`, as in
`library/SchemeTheory/Divisors/DivisorSum/Basic.lean`.

## Main definitions

* `DCAG.Divisors.picardClass`: the class of `𝒪_X(D)` in `Pic(X)`.
* `DCAG.Divisors.negativeTwistPicardClass`: the class of `𝒪_X(-D) = ℐ_D` in `Pic(X)`.

## Main results

* `DCAG.Divisors.negativeTwistPicardClass_eq_neg`: `[𝒪_X(-D)] = -[𝒪_X(D)]`.

## Implementation notes

**Which Picard group.** `DCAG.SheafOfModules.PicardGroup`, through its scheme-level
abbreviation `DCAG.Picard.ofScheme`. Of the library's three Picard-group developments it is
the only one carrying both `DCAG.SheafOfModules.picardClass_tensorSheaf` (addition is tensor
product) and a pullback homomorphism (`DCAG.Picard.pullbackClass`), and both are needed here
— the first for every
statement, the second for the conormal sheaf.

**Reconciling the spellings.** Three families meet here and each writes the structure sheaf of
rings differently: the divisor sheaves `DCAG.Divisors.invertibleSheaf'` and
`DCAG.Divisors.negativeTwist'` are indexed by
`structureSheafRing X.toRingedSpace`, their
invertibility by its `.property`; `DCAG.Picard.ofScheme` is indexed by
`DCAG.RingedSpace.structureIsSheaf X.toRingedSpace`; and
`DCAG.Divisors.invertibleSheafSumIso` is stated with the tensor product
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf X.toRingedSpace` while
`DCAG.SheafOfModules.picardClass_tensorSheaf` wants
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf X.presheaf hO`. All of these are
definitionally equal and all of them elaborate against each other, but none of them is found by
`rw` or by `simp`, whose motives are checked syntactically. The whole file therefore uses the
one move documented at `library/SchemeTheory/Varieties/CurveDegreeTensor/Basic.lean` and
`library/Preliminaries/SheavesOfModules/PicardGroup/Scheme.lean`: **rebind with a declared type**.
Each
imported iso or invertibility fact is `have`-bound at the spelling the Picard-group API wants
(see `DCAG.Divisors.isInvertible_invertibleSheaf_picard` and the `have e : …` lines in the
proofs), after which the Picard lemmas apply with no rewriting at all. No transport lemma, no
`eqToIso` and no `conv` is needed, and in particular the two `tensorPower` constants never have
to be compared: the proof of `DCAG.Divisors.picardClass_pow` is an induction on `*` through
`DCAG.Divisors.picardClass_mul` rather than an appeal to
`DCAG.Picard.classOf_tensorPower`.

**Instances for the divisor operations.** `AlgebraicGeometry.isEffectiveCartierDivisor_mul`,
`DCAG.Divisors.isEffectiveCartierDivisor_pow` and
`DCAG.Divisors.isEffectiveCartierDivisor_top` are theorems taking their hypotheses
explicitly, but
`DCAG.Divisors.picardClass (D * D')` cannot even be *stated* without
`IsEffectiveCartierDivisor (D * D')` in scope. They are therefore re-registered here as
instances `DCAG.Divisors.IsEffectiveCartierDivisor.mul`, `.pow` and `.top`, which is what lets
every statement below be written as an equation between Picard classes of divisors rather than
as an equation with invertibility hypotheses attached.

**The empty divisor.** `DCAG.Divisors.picardClass_top` is proved from additivity alone:
`⊤ * ⊤ = ⊤`, so the class of `⊤` is its own double and hence `0`. The isomorphism
`𝒪_X(∅) ≅ 𝒪_X` is then recovered from `DCAG.SheafOfModules.picardClass_eq_iff`, under which
equality of Picard classes *is* isomorphism of invertible modules; the isomorphism so obtained
is a choice, since the Picard group remembers only the isomorphism class.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 02OP](https://stacks.math.columbia.edu/tag/02OP)
* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.RingedSpace (structureIsSheaf)
open DCAG.SheafOfModules (IsInvertible)

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D D' : X.IdealSheafData)

/-! ### The effective-Cartier property of the divisor operations, as instances -/

/-- The empty closed subscheme, the zero of the monoid of effective Cartier divisors, is an
effective Cartier divisor. -/
instance IsEffectiveCartierDivisor.top : IsEffectiveCartierDivisor (⊤ : X.IdealSheafData) :=
  isEffectiveCartierDivisor_top

/-- The sum `D + D'` of two effective Cartier divisors, the closed subscheme cut out by the
product `ℐ_D ℐ_{D'}` of their ideal sheaves, is an effective Cartier divisor. -/
instance IsEffectiveCartierDivisor.mul [h : IsEffectiveCartierDivisor D]
    [h' : IsEffectiveCartierDivisor D'] : IsEffectiveCartierDivisor (D * D') :=
  isEffectiveCartierDivisor_mul D D' h h'

/-- The `n`-fold sum `nD` of an effective Cartier divisor is an effective Cartier divisor. -/
instance IsEffectiveCartierDivisor.pow [h : IsEffectiveCartierDivisor D] (n : ℕ) :
    IsEffectiveCartierDivisor (D ^ n) :=
  isEffectiveCartierDivisor_pow h n

/-! ### The Picard class of a divisor -/

/-- The sheaf `𝒪_X(D)` of an effective Cartier divisor is invertible, at the index that the
Picard group of `DCAG.Picard.ofScheme` is written over. -/
theorem isInvertible_invertibleSheaf_picard [IsEffectiveCartierDivisor D] :
    IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) (invertibleSheaf' D) :=
  isTensorInvertible_invertibleSheaf D

/-- The ideal sheaf `𝒪_X(-D) = ℐ_D` of an effective Cartier divisor is invertible, at the index
that the Picard group of `DCAG.Picard.ofScheme` is written over. -/
theorem isInvertible_negativeTwist_picard [IsEffectiveCartierDivisor D] :
    IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) (negativeTwist' D) :=
  isTensorInvertible_negativeTwist D

/-- **The class of an effective Cartier divisor in the Picard group**: the class of its
invertible sheaf `𝒪_X(D)`. -/
abbrev picardClass [IsEffectiveCartierDivisor D] : DCAG.Picard.ofScheme X :=
  DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace)
    (invertibleSheaf' D) (isInvertible_invertibleSheaf_picard D)

/-- The class in the Picard group of the ideal sheaf `𝒪_X(-D) = ℐ_D` of an effective Cartier
divisor. -/
abbrev negativeTwistPicardClass [IsEffectiveCartierDivisor D] : DCAG.Picard.ofScheme X :=
  DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) (negativeTwist' D)
    (isInvertible_negativeTwist_picard D)

/-- Equal divisors have equal Picard classes. -/
theorem picardClass_congr {E E' : X.IdealSheafData} (h : E = E')
    [IsEffectiveCartierDivisor E] [IsEffectiveCartierDivisor E'] :
    picardClass E = picardClass E' := by
  subst h
  rfl

/-- A module isomorphic to the tensor product of two invertible modules has the sum of their
Picard classes. -/
private theorem picardClass_eq_add_of_iso
    (L N P : _root_.SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      X.presheaf (structureIsSheaf X.toRingedSpace)))
    (hL : IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) L)
    (hN : IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) N)
    (hP : IsInvertible X.presheaf (structureIsSheaf X.toRingedSpace) P)
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          (structureIsSheaf X.toRingedSpace)⟩).obj L).obj N ≅ P) :
    DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) P hP =
      DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) L hL +
      DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X.toRingedSpace) N hN :=
  (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e.symm⟩ |>.trans
    (DCAG.SheafOfModules.picardClass_tensorSheaf _ _ L N hL hN
      (DCAG.SheafOfModules.isInvertible_tensorSheaf _ _ _ _)).symm

/-- **The ideal sheaf of an effective Cartier divisor has the negative Picard class of its
invertible sheaf**, `[𝒪_X(-D)] = -[𝒪_X(D)]`: the evaluation pairing `𝒪_X(D) ⊗ ℐ_D ≅ 𝒪_X`
trivializes the tensor product, and addition of Picard classes is tensor product. -/
theorem negativeTwistPicardClass_eq_neg [IsEffectiveCartierDivisor D] :
    negativeTwistPicardClass D = -picardClass D := by
  refine eq_neg_of_add_eq_zero_right ?_
  have := isTensorInvertible_negativeTwist D
  exact (picardClass_eq_add_of_iso _ _ _ _ _ _
    (DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist' D))).symm.trans
    (DCAG.SheafOfModules.picardClass_zero X.presheaf (structureIsSheaf X.toRingedSpace))

end DCAG.Divisors

end

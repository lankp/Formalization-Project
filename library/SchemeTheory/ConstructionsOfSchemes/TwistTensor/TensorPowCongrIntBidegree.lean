/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/TensorPowCongrIntBidegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullbackMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCongr
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerMapMultiplication
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Length
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.CommutativeAlgebra.Polynomial.Numerical
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Pasting
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Transport of the integer tensor powers along an isomorphism is multiplicative

`DCAG.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X N N' e` carries the
integer tensor powers of an invertible `𝒪_X`-module `N` to those of an isomorphic `N'`, in every
integer degree.  **This file proves that the family is multiplicative in an arbitrary integer
bidegree**, which is what makes it an isomorphism of `ℤ`-graded `𝒪_X`-algebras
`⨁_{n ∈ ℤ} N^{⊗ n} ≅ ⨁_{n ∈ ℤ} N'^{⊗ n}` rather than a degreewise family of isomorphisms.

## Main results

* `DCAG.AlgebraicGeometry.TensorPowCongrInt.tensorPowModuleInvIsoRight`: the powers in the
  degrees `n` and `-n` are tensor inverses, for an arbitrary invertible module on an arbitrary
  scheme.

## The route

It is the chase of
`StacksFrontier/AlgebraicGeometry/TwistTensor/ThetaIntegerBidegree.lean`, which runs it for the
comparison of the tensor powers of `𝒪_{U_d}(d)` with the `d`-divisible twists.  Both families here
are tensor powers, so the two associativity constraints the chase needs are one lemma,
`DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleAddIso_assoc_int`, applied to `N` and to `N'`.

What is new is the square at a bidegree summing to zero, the one face no arrangement of
`DCAG.AlgebraicGeometry.ThetaMul.square_step` and `DCAG.Monoidal.square_step_left` reaches
from the nonnegative degrees.  In a negative degree the transport is *defined* as the comparison
of two tensor inverses, `DCAG.AlgebraicGeometry.ProjTwistTensorPow.isoOfTensorUnitIso`, and the
identity that characterises it is
`DCAG.AlgebraicGeometry.TensorUnitInvLaw.isoOfTensorUnitIso_whiskerRight`.  That identity *is*
the square at `(-(k+1), k+1)`, once the degree zero value of the family — the identification
`N^{⊗ 0} ≅ 𝒪_X ≅ N'^{⊗ 0}` — is read into it.

Note which object plays the common tensor inverse: in `tensorPowModuleIsoOfIsoNegSucc` it is
`N^{⊗ (k+1)}`, the power of the *source* module, and the inverse law of `N'^{⊗ -(k+1)}` against it
is the one that goes through the nonnegative-degree transport
`DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso`.  So the negative half of the square is tied to
the nonnegative half by construction, and that is why the chase closes.

## Implementation notes

**The degree one value is not definitional.** `tensorPowModuleIsoOfIso` is defined by a recursion
whose step splits `N^{⊗ (n+1)}` as `N^{⊗ n} ⊗ N^{⊗ 1}`, so in the degree one the recursion
produces `N^{⊗ 0} ⊗ N^{⊗ 1}` with the zeroth power still present; identifying the result with `e`
is the left unit law of the addition law.  The bidegree `(n, 1)` column at a natural number `n` is
therefore proved first with the recursion's own second factor
(`tensorPowModuleIsoOfIsoInt_mul_one_natCast_aux`), and the degree one value is read off its
instance at `n = 0`.

**The degrees are spelled in several ways.** `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` are equal and
not syntactically equal, and `Int.negSucc k` and `-((k + 1 : ℕ) : ℤ)` likewise; the recursions of
`tensorPowModuleIsoOfIsoInt` are stated at the first spelling of each pair and the chase runs at
the second.  `tensorPowModuleIsoOfIsoInt_congr` and `tensorPowModuleIsoOfIsoInt_mul_of_eq` move
between them, exactly as `DCAG.AlgebraicGeometry.ThetaMul.thetaInt_congr` and
`thetaInt_mul_of_eq` do in the model.

The monoidal structure is `DCAG.AlgebraicGeometry.ThetaMul.schemeMonoidal`, the strict structure
of Stacks Tag 01CA on `X.Modules`, brought in as a local instance: there is no global monoidal
instance on the modules of a scheme.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open DCAG.Ample DCAG.RelativeVeryAmple
open DCAG.AlgebraicGeometry.HyperplaneTwistSequence
open DCAG.AlgebraicGeometry.ThetaMul

namespace DCAG.AlgebraicGeometry.TensorPowCongrInt

attribute [local instance] DCAG.AlgebraicGeometry.ThetaMul.schemeMonoidal
  DCAG.AlgebraicGeometry.ThetaMul.strictSchemeMonoidal

/-! ### Free-shape bookkeeping lemmas

Each of these is the one monoidal step of a square below, with every object and morphism taken as
a variable.  At the tensor powers the degrees `n + 0`, `0 + n` and `n` are three spellings of one
object, so a rewrite inside the concrete composite does not fire. -/

/-! ### The two inverse laws of the integer tensor powers -/

variable (X : Scheme.{u})

/-- **The tensor powers of an invertible `𝒪_X`-module in the degrees `n` and `-n` are tensor
inverses**, `L^{⊗ n} ⊗ L^{⊗ (-n)} ≅ 𝒪_X`.  This is the addition law
`DCAG.Ample.tensorPowModuleAddIso` of [Stacks, Tag 01CU] at the bidegree `(n, -n)`, reindexed to
the degree `0`, where the power is the structure sheaf.

The mirror of `DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleInvIsoLeft`, whose two exponents
are in the opposite order, and the general form of the two copies of this statement that exist at
the twists of `Proj 𝒮` only (`DCAG.AlgebraicGeometry.ThetaMul.DegreeOpen.tensorPowModuleInvIso`
and `DCAG.AlgebraicGeometry.ThetaGlobal.tensorPowModuleInvIso`). -/
def tensorPowModuleInvIsoRight (L : X.Modules) [IsInvertibleModule X L] (n : ℤ) :
    tensorPowModule X L n ⊗ tensorPowModule X L (-n) ≅ 𝟙_ X.Modules :=
  tensorPowModuleAddIso X L n (-n) ≪≫
    tensorPowModuleCongr X L (show n + -n = 0 from by ring) ≪≫ tensorPowModuleZeroIso X L

end DCAG.AlgebraicGeometry.TensorPowCongrInt

end

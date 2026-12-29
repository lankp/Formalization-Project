/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTripleUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCongr
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.CommutativeAlgebra.Polynomial.Numerical
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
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
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.StructureSheafCoherent

/-!
# The unit coherent triple

Let `A` be a Noetherian local ring and `f ∈ A`. The structure sheaves of the punctured spectrum
and of the closed fibre, identified over the punctured closed fibre by the canonical comparison
of the inverse images of a structure sheaf, form a coherent triple for `(A, f)`: the *unit*
coherent triple. It is the source of the morphism of triples `(s, s₀)` out of which the induction
step of [Stacks, Tag 0F27] builds its short exact sequence, and it is the triple whose twists
[Stacks, Tag 0F2A] takes the Euler characteristics of.

The one condition that is not formal is `f`-torsion-freeness of the structure sheaf of the
punctured spectrum. It is carried as a hypothesis of the construction, and discharged here from
`f`-torsion-freeness of *any* invertible module: an invertible module and the structure sheaf
differ by a tensor factor which is again invertible, and `f`-torsion-freeness passes through such
a factor. In particular an invertible coherent triple discharges it, which is the situation both
of the induction step of Tag 0F27 and of Tag 0F2A.

## Implementation notes

The chain that moves `f`-torsion-freeness between invertible modules is the addition law for the
tensor powers in the two degrees it needs, both of which are instances of
`DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso`. At the exponent `-1` it gives
`M^{⊗ -1} ⊗ M ≅ M^{⊗ 0}`, and the zeroth tensor power *is* the structure sheaf — by `rfl`, since
`DCAG.SheafOfModules.TensorPower.tensorPower_zero` is an equality rather than an isomorphism.
At the exponent `0` it gives `𝒪_X ⊗ M ≅ M^{⊗ 1}`, which with
`DCAG.SheafOfModules.TensorPower.tensorPowerOneIso` is the left unit constraint.

One braiding is unavoidable. `DCAG.Algebraization.isFTorsionFree_tensorModules` carries
`f`-torsion-freeness from the *first* factor of a tensor product across an invertible *second*
factor, because the trivialisation it rests on trivialises the second factor; and the addition law
at `-1` presents the structure sheaf with `M^{⊗ -1}` in the first position. So the two are joined
by `DCAG.Algebraization.tensorModulesBraidingIso`, which is
`DCAG.SheafOfModules.tensorSheafBraiding` at the scheme spelling.

Coherence of the two structure sheaves is
`DCAG.AlgebraicGeometry.CoherentTFAE.isCoherent_unit`, and the identification over the punctured
closed fibre is `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` on each of the two
routes around the square, composed. No compatibility has to be checked: the identification is
*defined* as that composite, which is what the structure field asks for.

## What is not done

That the structure sheaf of the punctured spectrum is `f`-torsion-free for *every* nonzerodivisor
`f` of `A`, with no invertible module supplied, is not proved. The argument is that multiplication
by `f` is bijective on the local ring at every associated point of `A` — a nonzerodivisor lies in
no associated prime — so [Stacks, Tag 0AVL]
(`DCAG.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints`)
makes it a monomorphism; what is missing is the comparison of the associated points of the
structure sheaf of an open of `Spec A` with the associated primes of `A`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0F23](https://stacks.math.columbia.edu/tag/0F23)
* [Stacks Project, Tag 0F27](https://stacks.math.columbia.edu/tag/0F27)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.RelativeVeryAmple

universe u

namespace DCAG.Algebraization

/-! ### Two instances of the addition law, and the braiding -/

/-- **The tensor product of `𝒪_X`-modules is commutative**, at the spelling the triples'
identifications are written in. -/
public noncomputable def tensorModulesBraidingIso (X : Scheme.{u}) (M N : X.Modules) :
    tensorModules X M N ≅ tensorModules X N M :=
  DCAG.SheafOfModules.tensorSheafBraiding X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) M N

end DCAG.Algebraization

end

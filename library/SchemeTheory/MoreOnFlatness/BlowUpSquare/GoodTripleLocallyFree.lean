/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/BlowUpSquare/GoodTripleLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealGeneratedByNonzerodivisor
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.CohomologyOfSheaves.BoundedApproximation
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafDerived
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafCohomology
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.MoreOnFlatness.Divisors.EtaAffineComparison
public import SchemeTheory.Divisors.IdealSheafSections
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.BoundedFreeComplex
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.TrivialSummands
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.HomEquations
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineSectionsComparison
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.CommutativeAlgebra.Module.DirectLimit.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.Equiv.Basic
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.LaurentAway
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.LinearAlgebra.Quotient.Basic
public import SchemeTheory.Schemes.ModuleGlobalSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.NatCard
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeReflect

/-!
# Blowing up complexes, II: the décalage of a complex of vector bundles

Let `X` be a scheme, `D ⊆ X` an effective Cartier divisor with ideal sheaf `ℐ`, and `M` a
perfect object of `D(𝒪_X)`, and assume the triple `(X, D, M)` is good: every point of `D` lies
in an affine chart `(U, A, f, M^•)` all of whose determinantal ideals `I_i(M^•, f)` are
principal.  If `M` is represented by a locally bounded complex `ℳ^•` of finite locally free
`𝒪_X`-modules, then `Lη_ℐ M` is represented by one as well, namely by `η_ℐ ℳ^•`.

The terms of `ℳ^•` are flat, hence `ℐ`-torsion free, so `η_ℐ ℳ^•` is defined and represents
`Lη_ℐ M`.  Local boundedness of the décalage is inherited from that of `ℳ^•`.  Finite local
freeness of its terms is checked on affine opens: over an affine open `U` small enough for the
modules of sections `Γ(U, ℳ^i)` to be finite free, those sections form a bounded complex `N^•`
of finite free `Γ(X, U)`-modules which represents `M|_U`, the sections of `η_ℐ ℳ^•` over `U` are
`η_f N^•` for the equation `f` of `D ∩ U`, and the determinantal ideals `I_i(N^•, f)` are
principal — on a basic open of a good chart by the transfer of principality across an
isomorphism in `D(Γ(X, U))`, and away from `D` because there `f` is a unit.  The terms of
`η_f N^•` are then finite locally free modules.

## Implementation notes

The source states the conclusion for `𝒪_{X'}`-modules, but the complex its proof produces is
`η_ℐ ℳ^•`, a complex of `𝒪_X`-modules; no blowup of `X` occurs in the argument, and `X'` is the
scheme of the next lemma of the section.  The conclusion here is therefore about `𝒪_X`-modules.

Three spellings of the category of `𝒪_X`-modules meet here and are definitionally equal:
`AlgebraicGeometry.Scheme.Modules`, at which the sections functor, the tilde comparison and the
derived décalage of an effective Cartier divisor are written; `StrictlyPerfect.OXMod` of the
underlying ringed space, at which a triple records its perfect object; and
`SheafOfModules (structureSheaf _)`, at which the chain-level décalage is written.  Instance
search does not identify them, which is why `etaComplex` is given a name: ascribing the
scheme-level type to the décalage is what makes the module structure on its modules of sections
available.

The decisive input is `affineTildeModelComplexIso`, the comparison of a complex of
quasi-coherent modules with the tilde of its complex of sections over an affine open.  The
object-level comparison `DCAG.Modules.tildeIsoRestrictFromSpec` carries no naturality, so the
comparison is assembled instead from `DCAG.AffineTilde.tildeGammaComplexIso`, the counit of
the tilde–`Γ` adjunction read on complexes over a spectrum, transported along
`AlgebraicGeometry.IsAffineOpen.restrictFromSpecGlobalSectionsIso`.  This is what supplies the
hypothesis of `AffineChart.isPrincipal_idealI_of_eq_basicOpen`, which asks the complex whose
determinantal ideals are to be shown principal to represent `M` over the basic open.

A point off the divisor needs no chart: there the ideal of `D` is the unit ideal, so the
equation of `D` can be taken to be `1`, and `I_i(N^•, 1)` contains `1`.  The good-triple
condition, which quantifies only over the points of `D`, is used nowhere else.

The equation of `D` on the basic open is the restriction of the equation of the chart, not an
arbitrary generator: the two differ by a unit, but their determinantal ideals are identified
only through the comparison of the ideal sheaf with its restriction, which
`AffineChart.isPrincipal_idealI_of_eq_basicOpen` avoids by requiring the equations to agree.

## References

* [Stacks Project, Tag 0GTX](https://stacks.math.columbia.edu/tag/0GTX)
* [Stacks Project, Tag 0F8S](https://stacks.math.columbia.edu/tag/0F8S)
* [Stacks Project, Tag 0F8M](https://stacks.math.columbia.edu/tag/0F8M)
* [Stacks Project, Tag 0F8Q](https://stacks.math.columbia.edu/tag/0F8Q)
* [Stacks Project, Tag 0F7W](https://stacks.math.columbia.edu/tag/0F7W)
* [Stacks Project, Tag 0GSS](https://stacks.math.columbia.edu/tag/0GSS)
* [Stacks Project, Tag 0GT5](https://stacks.math.columbia.edu/tag/0GT5)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open StrictlyPerfect
open AlgebraicGeometry.Scheme.Modules (restrictFunctor restrictFunctorComp restrictFunctorCongr)

open DCAG.Divisors.Eta (idealSheaf idealSheafι)

universe u d

namespace DCAG.BlowUpComplexes

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-! ### Transfer of finite local freeness -/

/-- A zero object of a category of modules has only one element. -/
private theorem subsingleton_of_isZero {R : Type u} [Ring R] {N : ModuleCat.{u} R}
    (h : IsZero N) : Subsingleton N := by
  have hz := (IsZero.iff_id_eq_zero N).mp h
  have hall : ∀ c : N, c = 0 := fun c => by
    have hc := congrArg (fun (φ : N ⟶ N) => φ.hom c) hz
    simpa using hc
  exact ⟨fun a b => by rw [hall a, hall b]⟩

/-- A sheaf of modules vanishing on an open has no nonzero section over that open. -/
theorem subsingleton_sections_of_isZero (F : X.Modules) (U : X.Opens)
    (h : IsZero ((restrictModules X.toRingedSpace U).obj F)) : Subsingleton Γ(F, U) := by
  have h' : IsZero (Scheme.Modules.restrict F U.ι) :=
    IsZero.of_iso h
      ((AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X U).app F).symm
  have h2 : Subsingleton Γ(Scheme.Modules.restrict F U.ι, (⊤ : U.toScheme.Opens)) :=
    subsingleton_of_isZero
      (Functor.map_isZero (_root_.AlgebraicGeometry.sectionsOn U.toScheme ⊤) h')
  exact U.ι_image_top ▸ h2

end DCAG.BlowUpComplexes

end

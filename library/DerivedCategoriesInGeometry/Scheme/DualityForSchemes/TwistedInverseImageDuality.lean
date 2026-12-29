/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCoherator
public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeBiduality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelowPlus
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import Preliminaries.CohomologyOfSheaves.TransportAlongIso
public import Preliminaries.Categories.Monoidal.DualityFormulaYoneda
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionReduction

/-!
# The twisted inverse image of a dual

Let `f : X ⟶ Y` be a quasi-compact quasi-separated morphism of quasi-compact quasi-separated
schemes with `Y` Noetherian, let `a` be the right adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`
of [Stacks, Tag 0A9E] and let `K` be a dualizing complex on `Y`, with duality functor
`D_Y = R𝓗om(-, K)`. For `M` in `D^+_Coh(𝒪_Y)` there is an isomorphism

`a(M) ≅ R𝓗om(Lf^* D_Y(M), a(K))`,

natural in `M`. This is the step of the proof of [Stacks, Tag 0AU2] on the compactification: for
`F` in `D_QCoh(𝒪_X)` the morphisms `F ⟶ R𝓗om(Lf^* D_Y(M), a(K))` are, by [Stacks, Tag 08DJ],
the definition of `a`, [Stacks, Tag 08EU], [Stacks, Tag 08DJ] again and [Stacks, Tag 0A89], the
morphisms `Rf_* F ⟶ M`, that is the morphisms `F ⟶ a(M)`.

## Implementation notes

The derived internal Hom, the derived tensor product, the projection formula and biduality are
available at the standard model `CategoryTheory.HasDerivedCategory.standard`, and `a` at the
locally small model. The chain of bijections is formed at the standard model; the adjunction
`Rf_* ⊣ a` is read there through `DCAG.DerivedModel.schemeModulesComparison` and
`DCAG.DerivedModel.derivedPushforwardModelIso`
(`CategoryTheory.DualityFormula.transportedHomEquiv`).

## References

* [Stacks Project, Tag 0AU2](https://stacks.math.columbia.edu/tag/0AU2)
* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Duality

/-! ### Boundedness and pseudo-coherence of duals -/

section Bounds

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the homology sheaves of `E` are coherent, they are quasi-coherent. -/
private theorem isQuasicoherent_homology_of_isCoherent {X : Scheme.{u}}
    (E : DerivedCategory X.Modules)
    (h : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent :=
  have := h i
  (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent (X := X)
    ((DerivedCategory.homologyFunctor X.Modules i).obj E)).1

end Bounds

namespace TwistedInverseImageDuality

/-! ### The ingredients at the standard model -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- `D(𝒪_X)` at the standard model. -/
abbrev Std := DerivedCategory (SheafOfModules.{u}
  (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O))

end Standard

section Projection

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
  DCAG.AssociatedSheaf.abelianModulesRingSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `Lf^*` at the standard model. -/
abbrev pull : Std Y ⥤ Std X :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom

end Projection

/-! ### Duals, biduality and the subcategories at the standard model -/

/-- The comparison of the standard and the locally small model of `D(𝒪_X)`. -/
abbrev comparison (X : Scheme.{u}) : Std X ≌ DerivedCategory X.Modules :=
  DCAG.DerivedModel.schemeModulesComparison X

section StandardProperties

attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `D_QCoh` read at the standard model. -/
abbrev qcoh (X : Scheme.{u}) : ObjectProperty (Std X) :=
  DualityFormula.transportedProperty (comparison X) (Coherator.quasiCoherentProp X)

/-- An object of `D(𝒪_X)` at the standard model lies in `qcoh X` if and only if its cohomology
sheaves are quasi-coherent. -/
theorem qcoh_iff_isDQCoh (E : Std X) :
    qcoh X E ↔ DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E :=
  ⟨fun h i => (AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_standard_iff
      ((comparison X).functor.obj E) i).2 (h i),
    fun h i => (AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_standard_iff
      ((comparison X).functor.obj E) i).1 (h i)⟩

/-- On a locally Noetherian scheme, an object of `D(𝒪_X)` with coherent cohomology sheaves lies
in `qcoh X`. -/
theorem qcoh_of_isCoherent [IsLocallyNoetherian X] (E : Std X)
    (h : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent) : qcoh X E :=
  (qcoh_iff_isDQCoh E).2 (isQuasicoherent_homology_of_isCoherent E h)

/-- A dualizing complex on a locally Noetherian scheme has quasi-coherent cohomology. -/
theorem qcoh_of_isDualizingComplex [IsLocallyNoetherian Y] {K : Std Y} (hK : IsDualizingComplex K) :
    qcoh Y K :=
  qcoh_of_isCoherent K fun i => isCoherent_homology_of_isDualizingComplex hK i

end StandardProperties

end TwistedInverseImageDuality

end DCAG.Duality

end

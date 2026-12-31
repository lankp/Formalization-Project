/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SheafyTraceQuasiCoherentCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExactAlongAnIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProduct
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula

/-!
# Right adjoints of fully faithful functors and isomorphisms

Let `ι : C ⥤ D` be fully faithful with right adjoint `R`.  A morphism `g : A ⟶ B` in `D` is an
isomorphism if `R(g)` and the counits at `A` and `B` are.  For the inclusion of `D_QCoh(𝒪_Y)` in
`D(𝒪_Y)` this is a step in the proof of [Stacks, Tag 0GEV].

## Main results

* `DCAG.Duality.isIso_counit_app_of_prop`: the counit is an isomorphism at the objects of a full
  subcategory.
* `DCAG.Duality.isIso_of_isIso_rightAdjoint_map`: the criterion.

## References

* [Stacks Project, Tag 0GEV](https://stacks.math.columbia.edu/tag/0GEV)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Duality

variable {C D : Type*} [Category C] [Category D]

/-- Let `R` be a right adjoint of the inclusion of the full subcategory of the objects with
property `P`.  The counit is an isomorphism at every object with property `P`. -/
theorem isIso_counit_app_of_prop {P : ObjectProperty D} {R : D ⥤ P.FullSubcategory}
    (adj : P.ι ⊣ R) {A : D} (hA : P A) : IsIso (adj.counit.app A) :=
  adj.isIso_counit_app_of_iso (Y := ⟨A, hA⟩) (Iso.refl A)

/-- Let `ι : C ⥤ D` be fully faithful with right adjoint `R` and let `g : A ⟶ B` be a morphism of
`D`.  If `R(g)` and the counits at `A` and `B` are isomorphisms, then `g` is an isomorphism. -/
theorem isIso_of_isIso_rightAdjoint_map {ι : C ⥤ D} [ι.Full] [ι.Faithful] {R : D ⥤ C}
    (adj : ι ⊣ R) {A B : D} (g : A ⟶ B) (hA : IsIso (adj.counit.app A))
    (hB : IsIso (adj.counit.app B)) (hg : IsIso (R.map g)) : IsIso g := by
  have := hA
  have := hB
  have := hg
  have hnat : ι.map (R.map g) ≫ adj.counit.app B = adj.counit.app A ≫ g :=
    adj.counit.naturality g
  have hfac : g = inv (adj.counit.app A) ≫ ι.map (R.map g) ≫ adj.counit.app B := by
    rw [hnat, IsIso.inv_hom_id_assoc]
  rw [hfac]
  infer_instance

end DCAG.Duality

end

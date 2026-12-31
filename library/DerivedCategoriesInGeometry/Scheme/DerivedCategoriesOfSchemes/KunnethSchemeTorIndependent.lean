/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/KunnethSchemeTorIndependent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import Preliminaries.Categories.Adjunction.KunnethBaseChange
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorPullCompatibility
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackComplexMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaLocalizationOnTheBase
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.RelativeCupProductCommutativity
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.MoreOnAlgebra.TorIndependence
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product

/-!
# The projection formula map with the tensor factors interchanged

Let `L ⊣ R` be an adjunction between categories with tensor products, and suppose that `L` is
compatible with the tensor products and with their symmetries.  Then the two projection formula maps
`R G ⊗ H ⟶ R(G ⊗ L H)` and `H ⊗ R G ⟶ R(L H ⊗ G)` are conjugate under the symmetries, so one is
invertible if the other is.  For the derived tensor product on a ringed space the symmetry is
`K ⊗ᴸ L ≅ L ⊗ᴸ K`, induced by the symmetry of the tensor product of complexes ([Stacks, Tag 0FPB]).

## Main results

* `DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight_braiding`: the two maps are conjugate.
* `DCAG.Cohomology.DerivedKunneth.isIso_adjunctionTensorMapRight_of_braiding`: the second is
  invertible if the first is.
* `DCAG.Cohomology.DerivedKunneth.isIso_derivedBraiding`: the symmetry of the derived tensor product
  is invertible.

## References

* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.Cohomology.DerivedRelativeCupProduct
open DCAG.SheafOfModules.DerivedMonoidal
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedKunneth

attribute [local instance 100000] HasDerivedCategory.standard

-- `structureSheafRing` and `DCAG.SheafOfModules.Tensor.ringSheaf` are two names of the structure
-- sheaf of a ringed space, which instance search identifies only by unfolding.
attribute [local implicit_reducible] structureSheafRing

/-! ### The two orders of the projection formula -/

section Braiding

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)
  (sA : ∀ M N : C, A.obj (M, N) ⟶ A.obj (N, M))
  (sB : ∀ G G' : D, B.obj (G, G') ⟶ B.obj (G', G))

/-- **The two orders of the projection formula map differ by the two symmetries.**  Let `L ⊣ R` be
an adjunction, `A` and `B` bifunctors on its two categories, `α : L ∘ A ⟶ B ∘ (L × L)` a natural
transformation, and `sA`, `sB` symmetries of `A` and `B`.  If `sB` is natural and `α` carries `sA`
to `sB`, then the map `H ⊗ R G ⟶ R(L H ⊗ G)` is the map `R G ⊗ H ⟶ R(G ⊗ L H)` conjugated by `sA`
and `sB`. -/
theorem adjunctionTensorMapRight_braiding
    (hsB : ∀ {G G' H H' : D} (g : G ⟶ H) (g' : G' ⟶ H'),
      B.map (g ×ₘ g') ≫ sB H H' = sB G G' ≫ B.map (g' ×ₘ g))
    (hα : ∀ M N : C,
      L.map (sA M N) ≫ α.app (N, M) = α.app (M, N) ≫ sB (L.obj M) (L.obj N))
    (H : C) (G : D) :
    sA (R.obj G) H ≫ adjunctionTensorMapSnd adj A B α H G =
      CategoryTheory.adjunctionTensorMap adj A B α G H ≫ R.map (sB G (L.obj H)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adjunctionTensorMapSnd, CategoryTheory.adjunctionTensorMap,
    Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  simp only [Functor.comp_obj, Functor.prod_obj, Equiv.symm_apply_apply]
  rw [← Category.assoc, hα]
  simp only [Category.assoc]
  rw [hsB]

/-- **The map `H ⊗ R G ⟶ R(L H ⊗ G)` is invertible if `R G ⊗ H ⟶ R(G ⊗ L H)` is** and the two
symmetries are invertible. -/
theorem isIso_adjunctionTensorMapRight_of_braiding
    (hsB : ∀ {G G' H H' : D} (g : G ⟶ H) (g' : G' ⟶ H'),
      B.map (g ×ₘ g') ≫ sB H H' = sB G G' ≫ B.map (g' ×ₘ g))
    (hα : ∀ M N : C,
      L.map (sA M N) ≫ α.app (N, M) = α.app (M, N) ≫ sB (L.obj M) (L.obj N))
    (H : C) (G : D) (hsAiso : IsIso (sA (R.obj G) H)) (hsBiso : IsIso (sB G (L.obj H)))
    (hstd : IsIso (CategoryTheory.adjunctionTensorMap adj A B α G H)) :
    IsIso (adjunctionTensorMapSnd adj A B α H G) := by
  have hcomp : IsIso (sA (R.obj G) H ≫ adjunctionTensorMapSnd adj A B α H G) := by
    rw [adjunctionTensorMapRight_braiding adj A B α sA sB hsB hα H G]
    infer_instance
  exact IsIso.of_isIso_comp_left (sA (R.obj G) H) (adjunctionTensorMapSnd adj A B α H G)

end Braiding

/-- **The symmetry of the derived tensor product on `D(𝒪_Z)` is invertible.**  See also
[Stacks, Tag 0FPB]. -/
theorem isIso_derivedBraiding (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G G' : DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod Z.sheaf)) :
    IsIso (derivedBraiding Z G G') :=
  let := canonicalDerivedMonoidal Z.sheaf
  let := canonicalDerivedSymmetric Z.sheaf
  (β_ G G').isIso_hom

end DCAG.Cohomology.DerivedKunneth

end

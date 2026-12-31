/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorDeterminantTopPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPresentationExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
import Preliminaries.Tags.StacksAttribute

/-!
# Coproducts with one summand that is not zero
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace CategoryTheory.Sheaf

universe u v

namespace CategoryTheory.Limits

/-- A coproduct with all but one summand zero is that summand. -/
noncomputable def sigmaIsoOfIsZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} [DecidableEq ι] (P : ι → C) [HasCoproduct P] (r : ι)
    (h : ∀ i, i ≠ r → IsZero (P i)) : P r ≅ ∐ P where
  hom := Sigma.ι P r
  inv := Sigma.desc fun i ↦ if hi : i = r then eqToHom (by rw [hi]) else 0
  hom_inv_id := by
    rw [Sigma.ι_comp_desc]
    simp
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc]
    by_cases hi : i = r
    · subst hi
      simp
    · simp only [hi, dite_false, Limits.zero_comp]
      exact ((h i hi).eq_of_src (Sigma.ι P i) 0).symm

/-- The inclusion of the summand that is not zero is an isomorphism. -/
theorem isIso_sigmaι_of_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} (P : ι → C) [HasCoproduct P] (r : ι)
    (h : ∀ i, i ≠ r → IsZero (P i)) : IsIso (Sigma.ι P r) :=
  open scoped Classical in
  inferInstanceAs (IsIso (sigmaIsoOfIsZero P r h).hom)

end CategoryTheory.Limits

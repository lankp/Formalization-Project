/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorDeterminantTopPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import Preliminaries.SheavesOfModules.Invertible
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.InvertibleLocallyFree.Basic
public import Preliminaries.CohomologyOfSheaves.InternalHom.InternalHomSheafAsSheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPresentationExact
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
import Preliminaries.Tags.StacksAttribute

/-!
# The determinant of a finite locally free sheaf of modules is its top exterior power

Let `F` be a sheaf of modules on a topological space which is finite locally free of constant
rank `r`, and let `det(F) ⊆ ⋀(F)` be the determinant of [Stacks, Tag 0FJN], the annihilator of
the degree-one part of the exterior algebra, formed degree by degree. Then `⋀ʳ F ≅ det(F)`.

## References

* [Stacks Project, Tag 0B37](https://stacks.math.columbia.edu/tag/0B37)
* [Stacks Project, Tag 0FJN](https://stacks.math.columbia.edu/tag/0FJN)
* [Stacks Project, Tag 0FJA](https://stacks.math.columbia.edu/tag/0FJA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace CategoryTheory.Sheaf

universe u v

/-! ### A coproduct with a single nonzero summand -/

namespace CategoryTheory.Limits

/-- **A coproduct in which every summand but one is zero is that summand.** -/
noncomputable def sigmaIsoOfIsZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} [DecidableEq ι] (P : ι → C) [HasCoproduct P] (r : ι)
    (h : ∀ i, i ≠ r → IsZero (P i)) : P r ≅ ∐ P where
  hom := Sigma.ι P r
  inv := Sigma.desc fun i => if hi : i = r then eqToHom (by rw [hi]) else 0
  hom_inv_id := by
    rw [Sigma.ι_comp_desc]
    simp
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Category.comp_id, ← Category.assoc, Sigma.ι_comp_desc]
    by_cases hi : i = r
    · subst hi
      simp
    · simp only [hi, dite_false, Limits.zero_comp]
      exact ((h i hi).eq_of_src (Sigma.ι P i) 0).symm

/-- The inclusion of the surviving summand of a coproduct all of whose other summands are zero
is an isomorphism. -/
theorem isIso_sigmaι_of_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {ι : Type*} (P : ι → C) [HasCoproduct P] (r : ι)
    (h : ∀ i, i ≠ r → IsZero (P i)) : IsIso (Sigma.ι P r) :=
  open scoped Classical in
  inferInstanceAs (IsIso (sigmaIsoOfIsZero P r h).hom)

end CategoryTheory.Limits

end

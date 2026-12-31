/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ModulesAtSchemeUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Approximation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae

/-!
# Modules on the small étale site of an algebraic space at the universe of the schemes

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleModulesAbelianAtSchemeUniverse`,
  `AlgebraicGeometry.Space.smallEtaleModulesHasDerivedCategory`: the abelian category of
  `𝒪_X`-modules with sections in the universe of the schemes, and its derived category.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_eq_of_sheafIso`: isomorphic abelian sheaves have the same
  support.
* `AlgebraicGeometry.Space.isPseudoCoherentComplexFrom_of_le`,
  `AlgebraicGeometry.Space.isPseudoCoherentFrom_of_le`: an `a`-pseudo-coherent object is
  `b`-pseudo-coherent for `b ≥ a`.

## Implementation notes

The two instances are given by hand: with the locally small models of the derived category in scope,
the instance search leaves a universe constraint that has no solution.

## References

* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-! ### Instances pinned by hand -/

/-- The `𝒪_X`-modules with sections in the universe of the schemes form an abelian category. -/
@[instance_reducible] noncomputable def smallEtaleModulesAbelianAtSchemeUniverse :
    Abelian (Modules.{u, u} B S hS X hX) :=
  @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS X hX)
    (smallEtaleRingedSite_wEqualsLocallyBijective B S hS X hX)

attribute [local instance 10000] smallEtaleModulesAbelianAtSchemeUniverse in
/-- The derived category of the `𝒪_X`-modules with sections in the universe of the schemes. -/
@[instance_reducible] noncomputable def smallEtaleModulesHasDerivedCategory :
    HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X hX) :=
  @HasDerivedCategory.standard (Modules.{u, u} B S hS X hX) _
    (smallEtaleModulesAbelianAtSchemeUniverse B S hS X hX)

/-! ### Support is an invariant of an abelian sheaf on the small étale site -/

attribute [local instance 10000] smallEtaleModulesAbelianAtSchemeUniverse
  smallEtaleModulesHasDerivedCategory in
include hX in
/-- Isomorphic abelian sheaves on the small étale site of an algebraic space have the same support.
-/
theorem supportOfSheaf_eq_of_sheafIso
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{u}} (e : F ≅ G) :
    supportOfSheaf B S hS X F = supportOfSheaf B S hS X G :=
  -- instance search for `Mono e.hom` times out under Lean v4.35.0
  have := IsIso.mono_of_iso e.hom
  have := IsIso.mono_of_iso e.inv
  Set.eq_of_subset_of_subset (supportOfSheaf_subset_of_mono B S hS X hX e.hom)
    (supportOfSheaf_subset_of_mono B S hS X hX e.inv)

/-! ### Pseudo-coherence from a degree is monotone in that degree -/

attribute [local instance 10000] smallEtaleModulesAbelianAtSchemeUniverse
  smallEtaleModulesHasDerivedCategory in
/-- An `a`-pseudo-coherent complex of `𝒪_X`-modules is `b`-pseudo-coherent for `b ≥ a`. -/
theorem isPseudoCoherentComplexFrom_of_le
    (K : CochainComplex (Modules.{u, u} B S hS X hX) ℤ) {a b : ℤ}
    (h : (smallEtaleRingedSite B S hS X hX).IsPseudoCoherentComplexFrom K a) (hab : a ≤ b) :
    (smallEtaleRingedSite B S hS X hX).IsPseudoCoherentComplexFrom K b := by
  intro U
  obtain ⟨T, hT, hmem⟩ := h U
  refine ⟨T, hT, fun {V} g hg ↦ ?_⟩
  obtain ⟨P, hP, α, hiso, hepi⟩ := hmem g hg
  refine ⟨P, hP, α, fun j hj ↦ hiso j (lt_of_le_of_lt hab hj), ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hepi
  · have := hiso b hlt
    infer_instance

attribute [local instance 10000] smallEtaleModulesAbelianAtSchemeUniverse
  smallEtaleModulesHasDerivedCategory in
/-- An `a`-pseudo-coherent object of `D(𝒪_X)` is `b`-pseudo-coherent for `b ≥ a`. -/
theorem isPseudoCoherentFrom_of_le {E : DerivedCategory (Modules.{u, u} B S hS X hX)} {a b : ℤ}
    (h : (smallEtaleRingedSite B S hS X hX).IsPseudoCoherentFrom E a) (hab : a ≤ b) :
    (smallEtaleRingedSite B S hS X hX).IsPseudoCoherentFrom E b := by
  obtain ⟨K, hK, he⟩ := h
  exact ⟨K, isPseudoCoherentComplexFrom_of_le B S hS X hX K hK hab, he⟩

end AlgebraicGeometry.Space

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/SiblingFunctors/CoherentDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SiblingFunctors.Decomposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointSheaf
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import Preliminaries.SheavesOfModules.ProperMapping.CoherenceClosure
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
public import SchemeTheory.CohomologyOfSchemes.DerivedVarieties.Orlov.SkyscraperUnit
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.GroupoidSchemes.CoherentColimit
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic

/-!
# The coherent modules on a Noetherian scheme split along its isolated points

Let `X` be a scheme whose underlying space is Noetherian. A point `x` of `X` is *isolated* if
`{x}` is open and closed; there are finitely many of them, each one being an irreducible
component of `X`, and together they form an open and closed subset `X₀` of `X`. Every coherent
`𝒪_X`-module `𝓕` is the direct sum of its extension by zero from the complement `X₁` of `X₀` and
of its extensions by zero from the isolated points, and there are no nonzero morphisms between
coherent modules supported on disjoint open and closed subsets. This is the decomposition
`X = X₁ ⊔ ∐_{x ∈ X₀} {x}` of the proof of [Stacks, Tag 0G0C], as an orthogonal decomposition of
the abelian category `Coh(𝒪_X)` (`AlgebraicGeometry.OrthogonalDecomposition`).

When `X` is reduced the local ring at an isolated point is a field, so the coherent modules
supported at an isolated point form a semisimple category: every epimorphism between them splits.

## References

* [Stacks Project, Tag 0G0C](https://stacks.math.columbia.edu/tag/0G0C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

open ExtensionByZeroModules

/-! ### Modules supported at an isolated point -/

section IsolatedPoint

open DCAG.AlgebraicGeometry.DerivedVarieties.Orlov in
/-- **A module supported at a closed point `x` is the skyscraper of its stalk**: the unit of the
stalk-skyscraper adjunction is an isomorphism. -/
lemma isIso_stalkSkyscraperAdjunction_unit_app {X : Scheme.{u}} (x : X)
    (hx : IsClosed ({x} : Set X)) (M : SheafOfModules.{u} X.ringCatSheaf)
    (hM : SheafOfModules.supp M ⊆ {x}) :
    IsIso ((SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf x).unit.app M) := by
  rw [_root_.AlgebraicGeometry.SheafOfModules.isIso_iff_forall_isIso_stalkFunctor_map]
  intro y
  by_cases hy : y = x
  · subst hy
    have := isIso_stalkSkyscraperAdjunction_counit X y
    exact IsIso.of_isIso_fac_right
      ((SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf y).left_triangle_components M)
  · have h0 : IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf y).obj M) :=
      (Scheme.Modules.notMem_supp_iff_isZero_stalk M y).mp fun h => hy (hM h)
    have h1 := isZero_stalkFunctor_skyscraperObj_of_ne X x hx hy
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj M)
    exact h0.isIso h1 _

end IsolatedPoint

/-! ### The decomposition of `Coh(𝒪_X)` -/

section Decomposition

attribute [local instance 100000] CoherentAbelian.coherentModulesAbelian

/-- The finite biproducts of `Coh(𝒪_X)`, from its abelian structure. -/
abbrev cohHasFiniteBiproducts (X : Scheme.{u}) :
    HasFiniteBiproducts (SheafOfModules.CoherentModules X.ringCatSheaf) :=
  Abelian.hasFiniteBiproducts

end Decomposition

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor

/-!
# Separated presheaves and larger presieves

## Main results

* `CategoryTheory.Presieve.IsSeparatedFor.of_le`: a presheaf that is separated for a presieve is
  separated for every larger one.
* `CategoryTheory.Presheaf.isSeparatedFor_of_exists_isSeparatedFor_le`: it is separated for a sieve
  that contains a family for which it is separated.

## References

* [Stacks Project, Tag 022H](https://stacks.math.columbia.edu/tag/022H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v₂ u₂ v u

namespace CategoryTheory.Presieve

variable {C : Type u} [Category.{v} C] {X : C} {P : Cᵒᵖ ⥤ Type w}

/-- A presheaf that is separated for a presieve is separated for every larger one. -/
theorem IsSeparatedFor.of_le {R R' : Presieve X} (hR : IsSeparatedFor P R) (hle : R ≤ R') :
    IsSeparatedFor P R' := fun y t₁ t₂ ht₁ ht₂ ↦
  hR (y.restrict hle) t₁ t₂ (isAmalgamation_restrict hle y t₁ ht₁)
    (isAmalgamation_restrict hle y t₂ ht₂)

end CategoryTheory.Presieve

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type w)

/-- A presheaf is separated for a sieve that contains a family for which it is separated. See also
[SGA, 3 IV 6.2.3]. -/
theorem isSeparatedFor_of_exists_isSeparatedFor_le {X : C} (T : Sieve X) {I : Type w'}
    {Y : I → C} (g : ∀ i, Y i ⟶ X) (hgT : ∀ i, T (g i))
    (hg : Presieve.IsSeparatedFor P (Presieve.ofArrows Y g)) :
    Presieve.IsSeparatedFor P (T : Presieve X) :=
  hg.of_le (by rintro Z f ⟨i⟩; exact hgT i)

end CategoryTheory.Presheaf

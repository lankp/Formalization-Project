/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces.SmallEtaleGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Global sections of modules on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.globalSectionRingSmallEtale`: the ring $\Gamma(X, \mathcal{O}_X)$ of the
  small étale ringed site.
* `AlgebraicGeometry.Space.moduleGlobalSectionsSmallEtale`: the functor $\Gamma(X, -)$ from modules
  on `X` to modules over this ring.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The ring $\Gamma(X, \mathcal{O}_X)$ of the global sections of the structure sheaf of the small
étale site of `X`. -/
abbrev globalSectionRingSmallEtale :=
  GlobalSectionRing ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

/-- The global sections of a module on `X`, as a module over $\Gamma(X, \mathcal{O}_X)$. -/
abbrev moduleGlobalSectionsSmallEtale :
    Modules.{u, m} B S hS F hF ⥤
      ModuleCat.{max (u + 1) m} (globalSectionRingSmallEtale B S hS F hF) :=
  globalSectionsFunctor
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

end AlgebraicGeometry.Space

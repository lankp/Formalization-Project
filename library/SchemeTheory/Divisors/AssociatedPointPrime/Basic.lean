/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AssociatedPointPrime/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# The stalk of a module over the ring of sections

Let `X` be a scheme, `F` an `𝒪_X`-module, `U` an open of `X` and `x ∈ U`. The ring `Γ(X, U)` acts on
the stalk `F_x` through the germ map `Γ(X, U) ⟶ 𝒪_{X,x}`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.AssociatedPointsMono
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.AssociatedPointPrime

variable {X : Scheme.{u}}

/-! ### The stalk as a module over the sections of the structure sheaf -/

export DCAG.ModuleStalkSpecialization (sectionsStalkModule germₗ isLocalizedModule_germₗ)

/-- The action of `Γ(X, U)` on a stalk is the action of `𝒪_{X,x}` through the germ map. -/
theorem smul_stalk_eq (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) (r : Γ(X, U))
    (z : F.presheaf.stalk x) :
    letI := stalkModule F x
    letI := sectionsStalkModule F hx
    r • z = (X.presheaf.germ U x hx) r • z := rfl

end DCAG.AlgebraicGeometry.AssociatedPointPrime

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/Functor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness

/-!
# Global functions on open subschemes, and sheafification on the big fppf site

The identification `Γ(X, U) ≅ Γ(U, 𝒪_U)` of the sections of the structure sheaf over an open `U`
with the global functions on the open subscheme `U` is natural in `U`. Abelian presheaves on the big
fppf site over a scheme have a sheafification.

## Main results

* `AlgebraicGeometry.Scheme.Opens.topIso_inv_appTop`: `Γ(X, U) ≅ Γ(U, 𝒪_U)` is natural in `U`.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The identification `Γ(X, U) ≅ Γ(U, 𝒪_U)` is natural in the open `U`. -/
theorem Scheme.Opens.topIso_inv_appTop {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    (U.topIso).inv ≫ (X.homOfLE h).appTop
      = X.presheaf.map (homOfLE h).op ≫ (V.topIso).inv := by
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  exact ((X.presheaf.map_comp _ _).symm.trans
    (congrArg X.presheaf.map (Subsingleton.elim _ _))).trans (X.presheaf.map_comp _ _)

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves on the big fppf site over `S` have a sheafification. -/
instance hasWeakSheafify_topology :
    HasWeakSheafify (topology B S hS) AddCommGrpCat.{u} :=
  hasWeakSheafify B S hS .fppf

/-- The weak equivalences of abelian presheaves on the big fppf site over `S` are the locally
bijective morphisms. -/
instance wEqualsLocallyBijective_topology :
    (topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective B S hS .fppf

end BigFppfOver

end AlgebraicGeometry

end

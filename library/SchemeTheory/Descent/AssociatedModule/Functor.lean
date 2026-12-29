/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/Functor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Filtered.Connected
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.RingedSite

/-!
# The associated-module functor of the big fppf site of a scheme

The inclusion of the small Zariski site of `S` into the big fppf category of schemes over `S` is
a continuous functor of sites, and the structure sheaves of the two sites are compared by the
isomorphism `Γ(U, 𝒪_U) ≅ Γ(S, U)` identifying the global functions of an open subscheme with the
sections of the structure sheaf of `S` over that open. Those two data are a morphism of
*ringed* sites `((Sch/S)_fppf, 𝒪) → (S_Zar, 𝒪_S)`, and its pullback on sheaves of modules is the
associated-module functor `𝒪_S`-modules → `𝒪`-modules on the big fppf site of `S`.

Its right adjoint is the pushforward, which is restriction along the inclusion; being a left
adjoint, the associated-module functor preserves all colimits.

## Main results

* `AlgebraicGeometry.Scheme.Opens.topIso_inv_appTop`: the identification
  `Γ(S, U) ≅ Γ(U, 𝒪_U)` is natural in `U`.
* `AlgebraicGeometry.BigFppfOver.preservesColimitsOfSize_associatedModule`: the
  associated-module functor preserves all colimits, being a left adjoint.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
* [Stacks Project, Tag 03DC](https://stacks.math.columbia.edu/tag/03DC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Restricting a section of the structure sheaf of `S` over `U` to the global functions of the
open subscheme `U` is natural in `U`. -/
public theorem Scheme.Opens.topIso_inv_appTop {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    (U.topIso).inv ≫ (X.homOfLE h).appTop
      = X.presheaf.map (homOfLE h).op ≫ (V.topIso).inv := by
  simp only [Scheme.Opens.topIso_inv, Scheme.homOfLE_appTop]
  exact ((X.presheaf.map_comp _ _).symm.trans
    (congrArg X.presheaf.map (Subsingleton.elim _ _))).trans (X.presheaf.map_comp _ _)

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Abelian presheaves on the big fppf category over `S` have a sheafification. -/
public instance hasWeakSheafify_topology :
    HasWeakSheafify (topology B S hS) AddCommGrpCat.{u} :=
  hasWeakSheafify B S hS .fppf

/-- Weak equivalences of abelian presheaves on the big fppf category over `S` are the locally
bijective maps. -/
public instance wEqualsLocallyBijective_topology :
    (topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective B S hS .fppf

end BigFppfOver

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/LerayCollapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionRelativeLeray.Basic

/-!
# Higher direct images of a composite for acyclic modules

Let `π : Y ⟶ Z` and `g : Z ⟶ S` be morphisms and `F` a module on `Y` with `Rⁿ π_* F = 0` for
`n > 0`.  Then `Rⁿ (π ≫ g)_* F ≅ Rⁿ g_* (π_* F)`.

## Main definitions

* `rightDerivedPushforwardCompObjIso`: the isomorphism.

## Main results

* `forall_isCoherent_rightDerived_pushforward_pushforward_of_isZero`: if the `Rⁿ (π ≫ g)_* F` are
  coherent, then so are the `Rⁿ g_* (π_* F)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01F6
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ProperCoherenceWitnessLeray

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### The isomorphism -/

/-- The isomorphism `Rⁿ (π ≫ g)_* F ≅ Rⁿ g_* (π_* F)`, if `Rᵐ π_* F = 0` for all `m > 0`. -/
noncomputable def rightDerivedPushforwardCompObjIso {Y Z S : Scheme.{u}} (π : Y ⟶ Z) (g : Z ⟶ S)
    (F : Y.Modules)
    (hF : ∀ n : ℕ, 0 < n → IsZero (((Scheme.Modules.pushforward π).rightDerived n).obj F))
    (n : ℕ) :
    ((Scheme.Modules.pushforward (π ≫ g)).rightDerived n).obj F ≅
      ((Scheme.Modules.pushforward g).rightDerived n).obj
        ((Scheme.Modules.pushforward π).obj F) :=
  ((DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso
        (Scheme.Modules.pushforwardComp π g) n).symm.app F) ≪≫
    DCAG.RightDerivedComp.objIsoOfAcyclicImage (Scheme.Modules.pushforward π)
      (Scheme.Modules.pushforward g) hF
      (fun I hI ↦ (DCAG.RightDerivedComp.rightAcyclic_iff_acyclic
          (Scheme.Modules.pushforward g) _).1
        (ClosedImmersionRelativeLeray.rightAcyclic_pushforward_pushforward_obj_of_injective
          π g I hI)) n

/-! ### Coherence -/

/-- A module isomorphic to a coherent one is coherent. -/
private theorem isCoherent_of_iso_of_isCoherent {S : Scheme.{u}} {M N : S.Modules} (e : M ≅ N)
    (h : N.IsCoherent) : M.IsCoherent :=
  have := h
  DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf) e

/-- Let `Rᵐ π_* F = 0` for all `m > 0`.  If `Rⁿ (π ≫ g)_* F` is coherent, then so is
`Rⁿ g_* (π_* F)`. -/
theorem isCoherent_rightDerived_pushforward_pushforward_of_isZero {Y Z S : Scheme.{u}}
    (π : Y ⟶ Z) (g : Z ⟶ S) (F : Y.Modules)
    (hF : ∀ n : ℕ, 0 < n → IsZero (((Scheme.Modules.pushforward π).rightDerived n).obj F))
    (n : ℕ)
    (hn : (((Scheme.Modules.pushforward (π ≫ g)).rightDerived n).obj F).IsCoherent) :
    (((Scheme.Modules.pushforward g).rightDerived n).obj
      ((Scheme.Modules.pushforward π).obj F)).IsCoherent :=
  isCoherent_of_iso_of_isCoherent (rightDerivedPushforwardCompObjIso π g F hF n).symm hn

/-- Let `Rᵐ π_* F = 0` for all `m > 0`.  If all `Rⁿ (π ≫ g)_* F` are coherent, then so are all
`Rⁿ g_* (π_* F)`. -/
theorem forall_isCoherent_rightDerived_pushforward_pushforward_of_isZero {Y Z S : Scheme.{u}}
    (π : Y ⟶ Z) (g : Z ⟶ S) (F : Y.Modules)
    (hF : ∀ n : ℕ, 0 < n → IsZero (((Scheme.Modules.pushforward π).rightDerived n).obj F))
    (hcomp : ∀ n : ℕ,
      (((Scheme.Modules.pushforward (π ≫ g)).rightDerived n).obj F).IsCoherent)
    (n : ℕ) :
    (((Scheme.Modules.pushforward g).rightDerived n).obj
      ((Scheme.Modules.pushforward π).obj F)).IsCoherent :=
  isCoherent_rightDerived_pushforward_pushforward_of_isZero π g F hF n (hcomp n)

/-! ### Derived functors indexed by integers -/

/-- Coherence of `Rⁿ g_* M` does not depend on whether the derived functors are indexed by natural
numbers or by integers. -/
theorem isCoherentPlus_of_isCoherent {Y S : Scheme.{u}} (g : Y ⟶ S) (M : Y.Modules) (n : ℕ)
    (h : (((Scheme.Modules.pushforward g).rightDerived n).obj M).IsCoherent) :
    (((Scheme.Modules.pushforward g).rightDerivedPlus (n : ℤ)).obj M).IsCoherent :=
  isCoherent_of_iso_of_isCoherent
    ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward g) n).app M).symm h

end DCAG.AlgebraicGeometry.ProperCoherenceWitnessLeray

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleAffineAvoidance/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Trivialize
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic

/-!
# The basic open of a ratio of two sections

Let `a` and `t` be global sections of an invertible module and `U` an open on which `a` vanishes
nowhere. Then `t = f • a` on `U` for a function `f`, and the basic open of `f` is `U ∩ X_t`.

## Main results

* `DCAG.AmpleAffineAvoidance.exists_basicOpen_eq_inf`: this statement.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.ModuleStalk DCAG.NonvanishingOpen DCAG.SectionExtension

universe u

namespace DCAG.AmpleAffineAvoidance

variable {X : Scheme.{u}} {M : X.Modules} [IsInvertibleModule X M]

/-- For global sections `a` and `t` of an invertible module and an open `U ⊆ X_a`, the open `U ∩
X_t` is the basic open of a function on `U`. -/
theorem exists_basicOpen_eq_inf (a t : Γ(M, ⊤)) {U : X.Opens}
    (hU : U ≤ nonvanishingOpen X M a) :
    ∃ f : Γ(X, U), X.basicOpen f = U ⊓ nonvanishingOpen X M t := by
  obtain ⟨f, hf, -⟩ := DCAG.NonvanishingSpelling.existsUnique_smul_eq X M a hU (resTop U t)
  exact ⟨f, (DCAG.SectionExtension.nonvanishingOpen_inf_eq_basicOpen a t hU f hf.symm).symm.trans
    (inf_comm _ _)⟩

end DCAG.AmpleAffineAvoidance

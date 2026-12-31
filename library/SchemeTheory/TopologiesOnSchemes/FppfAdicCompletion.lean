/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FppfAdicCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.FppfCompletedLocalRing

/-!
# The spectrum of an adic completion in a big fppf site

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion`: if `Spec R` is in the site, so is
  the spectrum of the completion of `R` along any ideal.
-/

@[expose] public noncomputable section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry

namespace BigFppfSite

variable (B : BigFppfSite.{u})

/-- If `Spec R` is in the site, so is the spectrum of the completion of `R` along any ideal: its
cardinality is at most `#R ^ ℵ₀`. -/
theorem contains_spec_adicCompletion {R : Type u} [CommRing R]
    (hR : B.Contains (Spec (.of R))) (I : Ideal R) :
    B.Contains (Spec (.of (AdicCompletion I R))) := by
  refine Scheme.size_Spec_lt_of_mk_le B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
    (.of (AdicCompletion I R)) hR ((cardinal_mk_adicCompletion_le I).trans
      (Cardinal.power_le_power_right ?_))
  exact Scheme.size_Spec (.of R) ▸ le_max_right _ _

end BigFppfSite

end AlgebraicGeometry

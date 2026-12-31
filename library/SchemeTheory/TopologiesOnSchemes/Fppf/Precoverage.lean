/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Precoverage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The coverings of a big fppf site

The covering families of a big fppf site are the families whose image in schemes is an fppf
covering. So the stability properties of fppf coverings pass to them.

## Main results

* `AlgebraicGeometry.bigFppfPrecoverage_eq_comap`: the coverings as an inverse image.
* The instances `bigFppfPrecoverage_…`: isomorphisms are coverings; coverings are stable under base
  change and composition, and have fibre products with all morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An isomorphism of schemes is an fppf covering. -/
instance fppfPrecoverage_hasIsos : Scheme.fppfPrecoverage.{u}.HasIsos where
  mem_coverings_of_isIso f _ := f.singleton_mem_fppfPrecoverage

/-- A family in a big fppf site is a covering exactly if its image in schemes is an fppf
covering. -/
theorem bigFppfPrecoverage_eq_comap (B : BigFppfSite.{u}) :
    B.precoverage = Scheme.fppfPrecoverage.comap B.inclusion := by
  ext X R
  rw [Precoverage.mem_comap_iff]
  constructor
  · rintro ⟨E, rfl, hE⟩
    exact Precoverage.mem_comap_iff.1 hE.1
  · intro hR
    let E := R.preZeroHypercover
    have hE : E.presieve₀ = R := R.presieve₀_preZeroHypercover
    have hEt : IsFppfCovering ⟨X, E⟩ := by
      change E.presieve₀ ∈ (Scheme.fppfPrecoverage.comap B.inclusion).coverings X
      rwa [Precoverage.mem_comap_iff, hE]
    obtain ⟨V, hV, hXV, hcomb⟩ := B.fppf_has_representative ⟨X, E⟩ hEt
    cases hXV
    exact ⟨V.2, hE.symm.trans
      (PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hcomb), hV⟩

/-- An isomorphism is a covering in a big fppf site. -/
instance bigFppfPrecoverage_hasIsos (B : BigFppfSite.{u}) : B.precoverage.HasIsos := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

/-- Coverings in a big fppf site are stable under base change. -/
instance bigFppfPrecoverage_isStableUnderBaseChange (B : BigFppfSite.{u}) :
    B.precoverage.IsStableUnderBaseChange := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

/-- Coverings in a big fppf site are stable under composition. -/
instance bigFppfPrecoverage_isStableUnderComposition (B : BigFppfSite.{u}) :
    B.precoverage.IsStableUnderComposition := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

/-- The members of a covering in a big fppf site have fibre products with every morphism to its
target. -/
instance bigFppfPrecoverage_hasPullbacks (B : BigFppfSite.{u}) :
    B.precoverage.HasPullbacks := by
  rw [bigFppfPrecoverage_eq_comap B]
  infer_instance

end AlgebraicGeometry

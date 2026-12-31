/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/SpectralSequence/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.PageInfinity

/-!
# Degeneration of a spectral sequence

## Main definitions

* `CategoryTheory.SpectralSequence.DegeneratesAt`: all differentials are zero from the page `r` on.
* `CategoryTheory.SpectralSequence.DegeneratesAt.pageInfinityIso`: the isomorphism `E_∞ ≅ E_{r'}`
  for `r' ≥ r` in this case.

## References

* [Stacks Project, Tag 011O](https://stacks.math.columbia.edu/tag/011O)
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

namespace SpectralSequence

variable {C : Type*} [Category* C] [Abelian C]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

variable (E : SpectralSequence C c r₀) (pq : κ)

/-- The spectral sequence degenerates at the page `r`: all differentials are zero from the page
`r` on. -/
@[stacks 011O "(2) degeneration at `E_r`: all differentials `d_{r'}`, `r' ≥ r`, vanish"]
def DegeneratesAt (r : ℤ) (hr : r₀ ≤ r := by lia) : Prop :=
  ∀ (r' : ℤ) (_ : r ≤ r') (pq pq' : κ), (E.page r').d pq pq' = 0

namespace DegeneratesAt

variable {E} {r : ℤ} {hr : r₀ ≤ r} (h : E.DegeneratesAt r hr)
include h

/-- If `E` degenerates at `r`, then the differentials from `pq` are zero on the page `r' ≥ r`. -/
theorem hasEdgeEpiAt (r' : ℤ) (hr' : r ≤ r') (pq : κ) : E.HasEdgeEpiAt pq r' :=
  ⟨by lia, fun pq' ↦ h r' hr' pq pq'⟩

/-- If `E` degenerates at `r`, then the differentials into `pq` are zero on the page `r' ≥ r`. -/
theorem hasEdgeMonoAt (r' : ℤ) (hr' : r ≤ r') (pq : κ) : E.HasEdgeMonoAt pq r' :=
  ⟨by lia, fun pq' ↦ h r' hr' pq' pq⟩

/-- If `E` degenerates at `r`, then it has an infinity page. -/
theorem hasPageInfinityAt (pq : κ) : E.HasPageInfinityAt pq :=
  ⟨⟨r, hr, fun r' hr' ↦ h.hasEdgeMonoAt r' hr' pq⟩,
    ⟨r, hr, fun r' hr' ↦ h.hasEdgeEpiAt r' hr' pq⟩⟩

/-- If `E` degenerates at `r`, then `E.rToMin pq ≤ r`. -/
theorem rToMin_le (pq : κ) [E.HasPageInfinityAt pq] : E.rToMin pq ≤ r :=
  E.rToMin_LE pq r ⟨hr, fun r' hr' ↦ h.hasEdgeMonoAt r' hr' pq⟩

/-- If `E` degenerates at `r`, then `E.rFromMin pq ≤ r`. -/
theorem rFromMin_le (pq : κ) [E.HasPageInfinityAt pq] : E.rFromMin pq ≤ r :=
  E.rFromMin_LE pq r ⟨hr, fun r' hr' ↦ h.hasEdgeEpiAt r' hr' pq⟩

/-- If `E` degenerates at `r`, then the differentials into `pq` are zero from the page `r` on. -/
theorem hasEdgeMonoAtFrom (pq : κ) [E.HasPageInfinityAt pq] : E.HasEdgeMonoAtFrom pq r :=
  ⟨h.rToMin_le pq⟩

/-- If `E` degenerates at `r`, then the differentials from `pq` are zero from the page `r` on. -/
theorem hasEdgeEpiAtFrom (pq : κ) [E.HasPageInfinityAt pq] : E.HasEdgeEpiAtFrom pq r :=
  ⟨h.rFromMin_le pq⟩

/-- If `E` degenerates at `r`, then `E_∞^{pq} ≅ E_{r'}^{pq}` for `r' ≥ r`. -/
@[stacks 011O "remark: degeneration at `E_r` gives `E_r = E_{r+1} = ⋯ = E_∞`"]
noncomputable def pageInfinityIso (pq : κ) (r' : ℤ) (hr' : r ≤ r' := by lia) :
    E.pageInfinity pq ≅ (E.page r' (hr.trans hr')).X pq :=
  haveI := h.hasPageInfinityAt pq
  haveI := h.hasEdgeMonoAtFrom pq
  haveI := h.hasEdgeEpiAtFrom pq
  haveI := E.hasEdgeMonoAtFrom_of_GE pq r r' hr'
  haveI := E.hasEdgeEpiAtFrom_of_GE pq r r' hr'
  E.pageInfinityIso pq r'

end DegeneratesAt

end SpectralSequence

end CategoryTheory

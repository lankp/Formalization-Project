/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingSpelling/UnitHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison

/-!
# Global sections and compatible families of sections

A global section of a module `M` on a scheme `X` gives a compatible family of sections on all opens.
The equivalences `DCAG.NonvanishingSpelling.sectionsEquiv : M.sections ≃ Γ(M, ⊤)` and
`AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv : Γ(M, ⊤) ≃ M.sections` are inverse to each
other.

## Main results

* `DCAG.NonvanishingSpelling.sectionsEquiv_sectionsTopEquiv`: the statement above. Both equivalences
  evaluate a family at `⊤`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.NonvanishingSpelling

variable (X : Scheme.{u}) (M : X.Modules)

/-! ### The two equivalences agree -/

/-- **The two equivalences between compatible families of sections and global sections are mutually
inverse.** `DCAG.NonvanishingSpelling.sectionsEquiv` and the inverse of
`AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv` both evaluate a family at `⊤`. -/
theorem sectionsEquiv_sectionsTopEquiv (x : Γ(M, ⊤)) :
    sectionsEquiv X M (Scheme.Modules.sectionsTopEquiv M x) = x :=
  (DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal M
    (isTerminalTop (α := X.Opens))).apply_symm_apply x

end DCAG.NonvanishingSpelling

end

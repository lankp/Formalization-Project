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
# The nonvanishing locus of the section carried by a morphism out of the structure sheaf

`library/SchemeTheory/PropertiesOfSchemes/NonvanishingSpelling/Basic.lean` identifies the three
spellings of
the nonvanishing locus of [Stacks, Tag 01CY] that this repository carries, as functions of a
*section*: of a restriction-compatible family `s : M.sections`, or of a global section
`s : Γ(M, ⊤)`. This file adds the one leg that identification was missing, the leg through the
**morphism out of the structure sheaf** that a global section also is: a consumer that multiplies
by a section writes that section as `σ : 𝒪_X ⟶ M` and names its nonvanishing locus through
`SheafOfModules.unitHomEquiv`, while every producer of a nonvanishing section delivers a
`Γ(M, ⊤)` and names the locus through `DCAG.NonvanishingOpen.nonvanishingOpen`.

## Main results

* `DCAG.NonvanishingSpelling.sectionsEquiv_sectionsTopEquiv`: the two terminal-object
  section equivalences of the repository, `DCAG.NonvanishingSpelling.sectionsEquiv` (through
  `DCAG.SectionRingGeometric.sectionsEquivObj`) and
  `AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv` (through
  `DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal`), are inverse to each other.
  Both evaluate a family at `⊤`, so this is `Equiv.apply_symm_apply` once the two are seen to be
  the same map.

## Implementation notes

**Nothing here is about invertibility, except where the bundled open is.** The locus
identification holds for any `𝒪_X`-module; only
`forall_exists_opens_mem_stalkNonvanishingLocus_unitHomEquivTop`, which names
`DCAG.NonvanishingOpen.nonvanishingOpen`, needs `DCAG.Ample.IsInvertibleModule`, and that is
because the openness of the locus is where invertibility enters.

**`DCAG.Ample.unitModule X` and `AlgebraicGeometry.Scheme.unitModule X` are the same module.**
Both are `SheafOfModules.unit X.ringCatSheaf`; the first is an `abbrev` and the second a `def`,
so a morphism produced by `AlgebraicGeometry.Scheme.Modules.unitHomEquivTop` is accepted where
one out of `DCAG.Ample.unitModule X` is wanted, by unfolding and not by transport.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.NonvanishingSpelling

variable (X : Scheme.{u}) (M : X.Modules)

/-! ### The two terminal-object section equivalences agree -/

/-- **The repository's two section-against-global-section equivalences are mutually inverse.**
`DCAG.NonvanishingSpelling.sectionsEquiv` is
`DCAG.SectionRingGeometric.sectionsEquivObj` and
`AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv` is the inverse of
`DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal`; both forward maps evaluate a
restriction-compatible family at `⊤`, so the two equivalences are equal and this is
`Equiv.apply_symm_apply`. -/
theorem sectionsEquiv_sectionsTopEquiv (x : Γ(M, ⊤)) :
    sectionsEquiv X M (Scheme.Modules.sectionsTopEquiv M x) = x :=
  (DCAG.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal M
    (isTerminalTop (α := X.Opens))).apply_symm_apply x

end DCAG.NonvanishingSpelling

end

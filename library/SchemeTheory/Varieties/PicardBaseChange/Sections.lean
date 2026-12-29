/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardBaseChange/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ZeroSchemeData
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SheavesOfModules.Invertible

/-!
# Global sections of an invertible module trivialized by a faithfully flat base change

Let `X` be a quasi-compact, quasi-separated scheme over a ring `A`, let `φ : A →+* B` be
faithfully flat, and let `L` be an invertible `𝒪_X`-module whose pullback to `X_B` is trivial.
Tag 0CDX asserts, among other things, that `Γ(X, L)` is then an invertible module over
`Γ(X, 𝒪_X)`. This file proves that clause.

Its three ingredients are now all available:

* `Γ(X, 𝒪_X) → Γ(X_B, 𝒪_{X_B})` is faithfully flat —
  `DCAG.AlgebraicGeometry.PicardBaseChange.faithfullyFlat_appTop_pullback_fst`;
* `Γ(X, L)` base changes to `Γ(X_B, L_B)` along it — degree-zero flat base change for a
  quasi-coherent module,
  `DCAG.AlgebraicGeometry.SectionsBaseChange.isBaseChange_appTop_pullbackSections`;
* invertibility of a module descends along a faithfully flat ring map —
  `Module.Invertible.of_trivial_baseChange_of_faithfullyFlat`.

## Main definitions

* `DCAG.AlgebraicGeometry.PicardBaseChange.unitModule`: the structure sheaf as an
  `𝒪_Y`-module, spelled at `Y.Modules` so that the module structure on its sections is found by
  instance search.

## Main results

* `DCAG.AlgebraicGeometry.PicardBaseChange`
  `.invertible_globalSections_of_faithfullyFlat_trivialization`:
  **Tag 0CDX, the clause about the global sections of the sheaf.**

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a plain `def`, so instance search does not see through it;
`unitModule` is an `abbrev` at `Y.Modules` for this reason, and it is what
makes `Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤)` carry its `Γ(Y, ⊤)`-module structure. Without
it the triviality hypothesis cannot be read on sections at all.

The `Γ(X, 𝒪_X)`-algebra structure on `Γ(Y, 𝒪_Y)` and the `Γ(X, 𝒪_X)`-module structure on
`Γ(Y, p^* L)` are restrictions of scalars along `p` and are not instances; the general form takes
the algebra structure as a hypothesis pinned by its algebra map, and builds the module structure
from `DCAG.AlgebraicGeometry.SectionsBaseChange.baseModule`.

The hypotheses are those of the Chapter 33 decomposition of Tag 0CDX, with Tag 01CS's
`IsInvertible` and `IsTrivial` read as `AlgebraicGeometry.SheafOfModules.IsInvertible` and
`AlgebraicGeometry.SheafOfModules.IsTrivial`, and the ringed-space pullback
`RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom` read as
`AlgebraicGeometry.Scheme.Modules.pullback p`, to which it is equal by `rfl`.

Only this one clause of Tag 0CDX is proved here. The clause for the inverse tensor power is in
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/InverseSections.lean`; it needs **no**
comparison between the pullback of a tensor power and the
tensor power of the pullback — the binary Tag 01CD comparison and the defining iteration of
Tag 01CU suffice. The clause about the canonical multiplication is in
`library/SchemeTheory/Varieties/PicardBaseChange/MulIsomorphism.lean`, transcribed with
Tag 01CU's coherent multiplication
in `StacksFrontier/AlgebraicGeometry/PicardBaseChange/CoherentMul.lean`; the
compatibility of that multiplication with base change is available and is proved there. The tag
is part-qualified exactly as the decomposition qualifies it, with one site per clause.

## References

* [Stacks Project, Tag 0CDX](https://stacks.math.columbia.edu/tag/0CDX)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 058S](https://stacks.math.columbia.edu/tag/058S)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.SectionsBaseChange

namespace DCAG.AlgebraicGeometry.PicardBaseChange

/-- The structure sheaf as an `𝒪_Y`-module, spelled at `Y.Modules`. The spelling matters:
`AlgebraicGeometry.Scheme.Modules` is a plain `def`, so the module structure on
`Γ(SheafOfModules.unit Y.ringCatSheaf, U)` is not found by instance search, while the one on
`Γ(unitModule Y, U)` is. -/
abbrev unitModule (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- Over the whole space, `AlgebraicGeometry.Scheme.Hom.appLE` is
`AlgebraicGeometry.Scheme.Hom.app`. -/
theorem appLE_top_top {X Y : Scheme.{u}} (p : Y ⟶ X) :
    p.appLE ⊤ ⊤ (le_preimage_top p ⊤) = p.app ⊤ := by
  simp [Scheme.Hom.app_eq_appLE]

end DCAG.AlgebraicGeometry.PicardBaseChange

end

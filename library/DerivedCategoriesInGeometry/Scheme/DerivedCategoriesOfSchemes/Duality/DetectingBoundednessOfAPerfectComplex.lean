/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DetectingBoundednessOfAPerfectComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectHomVanishingWindowGeneral
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.KoszulTruncatedOrthogonality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointBoundedBelow
import Preliminaries.Tags.StacksAttribute

/-!
# Detecting boundedness of a quasi-coherent complex against a perfect complex

Let `X` be a quasi-compact and quasi-separated scheme, let `P` be a perfect object of `D(𝒪_X)`,
let `E` be an object of `D_QCoh(𝒪_X)` and let `a` be an integer. [Stacks, Tag 0GEL] says that

1. `Hom_{D(𝒪_X)}(P⟦-i⟧, E) = 0` for `i ≫ 0`, and
2. `Hom_{D(𝒪_X)}(P⟦-i⟧, τ_{≥a}E) = 0` for `i ≫ 0`

are equivalent. That is what
`DCAG.DerivedQCoh.eventually_subsingleton_hom_iff_truncGE_of_isPerfect` below states, at the
source's own hypotheses.

## Implementation notes

**The argument.** Both directions are the truncation triangle
`τ_{≤a-1}E ⟶ E ⟶ τ_{≥a}E ⟶ (τ_{≤a-1}E)⟦1⟧` together with the vanishing of
`Hom(P⟦-i⟧, τ_{≤a-1}E)` and of `Hom(P⟦-i⟧, (τ_{≤a-1}E)⟦1⟧)` for large `i`; those two transports
are `DCAG.DerivedTruncation.subsingleton_hom_of_subsingleton_hom_truncGE` and
`DCAG.DerivedTruncation.subsingleton_hom_truncGE_of_subsingleton_hom`. Each of the two targets
lies in `D_QCoh(𝒪_X)` — truncation and shift preserve quasi-coherence of the cohomology sheaves —
and each is bounded above, by `a - 1` and by `a - 2`, so a single threshold
`i ≥ a - 1 + c` serves both.

The vanishing for a target bounded above is
`exists_threshold_subsingleton_hom_negShift_of_isPerfect`, and that is
[Stacks, Tag 09M4] part (1),
`DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect_general`, read through the shift
adjunction: part (1) produces a window `[a₀, b₀]` such that an object of `D_QCoh(𝒪_X)` with no
cohomology in the window receives no nonzero morphism from `P`, and if `M` has no cohomology above
`b` then `M⟦i⟧` has none above `b - i`, hence none in the window as soon as `i ≥ b + 1 - a₀`.
So `c = 1 - a₀`.

Both the window and the threshold depend on `P` and on `X` alone, which is what makes the
equivalence above an equivalence of two eventual statements rather than a statement about a
single degree.

**Derived global sections.** [Stacks, Tag 09M4] is stated for an arbitrary total right derived
functor of `DCAG.Cohomology.sectionsFunctor X ⊤` on the unbounded derived category, presented
as a functor together with its structure morphism. `DCAG.DerivedQCoh.schemeDerivedSections` and
`DCAG.DerivedQCoh.schemeDerivedSectionsUnit` below are the canonical such pair, Mathlib's
`CategoryTheory.Functor.totalRightDerived` along `DerivedCategory.Qh`: it exists because
`X.Modules` is a Grothendieck abelian category, so every cochain complex of `𝒪_X`-modules admits
a K-injective resolution and [Stacks, Tag 070K] applies.

**The derived category is the standard model.** As in
`DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectHomVanishingWindow`, which the
proof calls,
`CategoryTheory.HasDerivedCategory.standard` is a local instance here, so `DerivedCategory
X.Modules` is the localization at the universe of `X.Modules` itself. The two abstract transports
quoted above are universe-polymorphic in the derived category, and only this file's statements are
pinned.

## References

* [Stacks Project, Tag 0GEL](https://stacks.math.columbia.edu/tag/0GEL)
* [Stacks Project, Tag 09M4](https://stacks.math.columbia.edu/tag/09M4)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology (sectionsFunctor)

universe u

namespace DCAG.DerivedQCoh

/-! ### Derived global sections as a total right derived functor -/

section Scheme

attribute [local instance 100000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- **Derived global sections of a scheme on the unbounded derived category.** The total right
derived functor of `DCAG.Cohomology.sectionsFunctor X ⊤` along `DerivedCategory.Qh`. It exists
because `X.Modules` is a Grothendieck abelian category: every cochain complex of `𝒪_X`-modules
has a K-injective resolution, and [Stacks, Tag 070K] turns that into existence of the right
derived functor on the whole of `D(𝒪_X)`. -/
abbrev schemeDerivedSections :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)) :=
  ((sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The structure morphism of `DCAG.DerivedQCoh.schemeDerivedSections`, comparing the global
sections of a complex with the derived global sections of its image in `D(𝒪_X)`. -/
abbrev schemeDerivedSectionsUnit :
    (sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ schemeDerivedSections X :=
  ((sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-! ### A uniform threshold for Hom-vanishing into a complex bounded above -/

variable [CompactSpace X] [QuasiSeparatedSpace X]

/-! ### [Stacks, Tag 09M4] -/

/-- **[Stacks, Tag 09M4], part (1).** Let `X` be a quasi-compact and quasi-separated scheme and
let `K` be a perfect object of `D(𝒪_X)`. Then there are integers `a ≤ b` such that every
`L ∈ D_QCoh(𝒪_X)` whose cohomology sheaves vanish in the degrees `a, …, b` admits no nonzero
morphism `K ⟶ L`.

This is `DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect_general` at the derived
global sections `DCAG.DerivedQCoh.schemeDerivedSections X`, which exist for every scheme; the
statement mentions no derived global sections functor and carries no hypothesis beyond the
source's. -/
@[stacks 09M4 "part (1)"]
theorem exists_window_subsingleton_hom_of_isPerfect_qcqs (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    ∃ a b : ℤ, a ≤ b ∧
      ∀ L : DerivedCategory X.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsQuasicoherent) →
        (∀ i : ℤ, a ≤ i → i ≤ b → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj L)) →
        Subsingleton (K ⟶ L) :=
  exists_window_subsingleton_hom_of_isPerfect_general X (schemeDerivedSections X)
    (schemeDerivedSectionsUnit X) K hK

end Scheme

end DCAG.DerivedQCoh

end

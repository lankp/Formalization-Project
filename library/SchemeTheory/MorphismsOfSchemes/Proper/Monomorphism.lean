/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Segre/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Proper monomorphisms

A monomorphism over a scheme `S` from a proper `S`-scheme to a separated `S`-scheme is a closed
immersion [Stacks, Tag 04XV].

## Main results

* `isClosedImmersion_of_mono_of_isProper_of_comp`: a monomorphism over `S` from a proper `S`-scheme
  to a separated `S`-scheme is a closed immersion.

## References

* [Stacks Project, Tag 04XV](https://stacks.math.columbia.edu/tag/04XV)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A monomorphism over `S` from a proper `S`-scheme to a separated `S`-scheme is a closed
immersion. -/
@[ega "IV 18.12.6" "(b)⇒(a)", ega "IV 8.11.5" "b ⇒ a", sga "3 VIB 1.4.2" "more general"]
theorem isClosedImmersion_of_mono_of_isProper_of_comp {X Y S : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) (θ : X ⟶ Y) (hθ : θ ≫ g = f) [IsProper f] [IsSeparated g] [Mono θ] :
    IsClosedImmersion θ := by
  have hp : IsProper (θ ≫ g) := by rw [hθ]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono θ).mpr ⟨IsProper.of_comp θ g, ‹Mono θ›⟩

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/ChosenResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution

/-!
# A chosen K-flat resolution

Every cochain complex of modules over a commutative ring has a quasi-isomorphism from a K-flat
complex; one is chosen for each complex.

## Main definitions

* `CochainComplex.KFlat.Resolution`: a K-flat complex with a quasi-isomorphism onto a given
  complex.
* `CochainComplex.KFlat.chosenResolution`: a choice of such a resolution for every complex.

## References

* [The Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [The Stacks Project, Tag 08YU](https://stacks.math.columbia.edu/tag/08YU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace CochainComplex.KFlat

variable {R : Type u} [CommRing R]

/-- A K-flat resolution of `N`: a K-flat complex together with a quasi-isomorphism onto `N`. -/
structure Resolution (N : CochainComplex (ModuleCat.{max u v} R) ℤ) where
  /-- The resolving complex. -/
  complex : CochainComplex (ModuleCat.{max u v} R) ℤ
  /-- The resolving map. -/
  π : complex ⟶ N
  /-- The resolving complex is K-flat. -/
  kFlat : CochainComplex.KFlat.{u, v} complex
  /-- The resolving map is a quasi-isomorphism. -/
  quasiIso : QuasiIso π

/-- A choice of K-flat resolution of `N`, taken from the existence theorem so that the complex,
the map and the two properties all come from one package. -/
def chosenResolution (N : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    Resolution.{u, v} N :=
  let h := CochainComplex.KFlat.exists_kFlat_resolution.{u, v} N
  { complex := h.choose
    π := h.choose_spec.choose
    kFlat := h.choose_spec.choose_spec.1
    quasiIso := h.choose_spec.choose_spec.2.2.1 }

end CochainComplex.KFlat

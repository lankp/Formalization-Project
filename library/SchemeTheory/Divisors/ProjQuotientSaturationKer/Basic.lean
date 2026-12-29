/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjQuotientSaturationKer/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ClosedSubschemeProjQuotient.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The saturation identification as an equality of ideal sheaves

Let `i : Z ⟶ Proj 𝒮` be a closed immersion and `I` its graded ideal of equations.
`DCAG.ClosedSubschemeProjQuotient.SaturationIdentification 𝒮 i`, an isomorphism
`Z ≅ Proj (𝒮 / I)` over `Proj 𝒮`, is equivalent to the equality of kernel ideal sheaves
`i.ker = (ambientHom 𝒮 i).ker` on `Proj 𝒮`. That equality may be checked on the kernels of the
maps on sections over a family of affine opens covering `Proj 𝒮`, in particular over standard
opens `D₊(f k)`.

## Main results

* `DCAG.ProjQuotientSaturationKer.ker_eq_of_saturationIdentification`: the identification
  implies `i.ker = (ambientHom 𝒮 i).ker`.
* `DCAG.ProjQuotientSaturationKer.saturationIdentification_of_ker_eq`: the converse.

## References

* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 03GL](https://stacks.math.columbia.edu/tag/03GL)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open DCAG.ClosedSubschemeProjQuotient

universe u

namespace DCAG.ProjQuotientSaturationKer

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (𝒮 : ℕ → Submodule R S)
  [GradedAlgebra 𝒮]

/-! ### The equivalence with an equality of ideal sheaves -/

/-- If `Z` is isomorphic to `Proj (𝒮 / I)` over `Proj 𝒮`, then `i` and `ambientHom 𝒮 i` have the
same kernel ideal sheaf. -/
public theorem ker_eq_of_saturationIdentification {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    [IsClosedImmersion i] (h : SaturationIdentification 𝒮 i) :
    i.ker = (ambientHom 𝒮 i).ker := by
  obtain ⟨e, he⟩ := h
  conv_lhs => rw [← he]
  exact Scheme.Hom.ker_comp_of_isIso e.hom (ambientHom 𝒮 i)

/-- If `i` and `ambientHom 𝒮 i` have the same kernel ideal sheaf, then `Z` is isomorphic to
`Proj (𝒮 / I)` over `Proj 𝒮`. -/
public theorem saturationIdentification_of_ker_eq {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    [IsClosedImmersion i] (h : i.ker = (ambientHom 𝒮 i).ker) :
    SaturationIdentification 𝒮 i := by
  have : IsClosedImmersion (ambientHom 𝒮 i) := isClosedImmersion_ambientHom 𝒮 i
  have : IsIso (IsClosedImmersion.lift (ambientHom 𝒮 i) i h.symm.le) :=
    IsClosedImmersion.isIso_lift (ambientHom 𝒮 i) i h.symm
  exact ⟨asIso (IsClosedImmersion.lift (ambientHom 𝒮 i) i h.symm.le),
    IsClosedImmersion.lift_fac (ambientHom 𝒮 i) i h.symm.le⟩

end DCAG.ProjQuotientSaturationKer

end

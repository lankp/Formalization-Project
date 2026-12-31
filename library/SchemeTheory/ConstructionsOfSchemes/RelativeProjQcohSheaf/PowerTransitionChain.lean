/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/PowerTransitionChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionColimit

/-!
# Classes of quadruples and equal degrees

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  For `d = e`, a class
in `F_d(T)` and its image in `F_e(T)` give the same element of the union `F(T)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.toF_congrDegree`

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

namespace Quadruple

variable {d : ℤ}

/-- A quadruple read in the degree `d = d` is strictly equivalent to itself. -/
theorem strictlyEquivalent_congrDegree_self (P : Quadruple f A d) (h : d = d) :
    StrictlyEquivalent (P.congrDegree h) P :=
  (strictlyEquivalent_iff_exists_hom _ _).mpr ⟨Iso.refl _, fun n ↦ by simp⟩

end Quadruple

/-- The map `F_d(T) → F_d(T)` given by the equality `d = d` is the identity. -/
@[simp] theorem Fd.congrDegree_self {d : ℤ} (h : d = d) (ξ : Fd A d T) :
    Fd.congrDegree h ξ = ξ := by
  obtain ⟨g, x⟩ := ξ
  induction x using Quotient.ind with
  | _ P => exact (Fd.mk_eq_mk_iff _ _).mpr (P.strictlyEquivalent_congrDegree_self h)

/-- The map `F_d(T) → F_e(T)` for `d = e` is compatible with the maps to `F(T)`. -/
theorem Fd.toF_congrDegree {d e : ℤ} (hd : 0 < d) (he : 0 < e) (h : d = e) (ξ : Fd A d T) :
    Fd.toF he (Fd.congrDegree h ξ) = Fd.toF hd ξ := by
  subst h
  rw [Fd.congrDegree_self]

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

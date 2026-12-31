/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Sheaves/FiniteFreeAlgebra/SpecFiniteCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Cartesian squares in the big fppf site

## Main results

* `AlgebraicGeometry.FiniteFreeAlgebra.isPullback_of_isPullback_toScheme`: a square in the big fppf
  site over `S` is cartesian if the square of schemes is.

## References

* [Stacks Project, Tag 021S](https://stacks.math.columbia.edu/tag/021S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry.FiniteFreeAlgebra

variable (𝒞 : BigFppfSite.{u}) (S : Scheme.{u}) (hS : 𝒞.Contains S) (d : ℕ) [NeZero d]

variable {𝒞 S hS d}

/-- A square in the big fppf site over `S` is cartesian if the square of schemes is. -/
theorem isPullback_of_isPullback_toScheme {P Q R W : BigFppfOver 𝒞 S hS} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ W} {e : R ⟶ W}
    (h : IsPullback ((BigFppfOver.toScheme 𝒞 S hS).map a) ((BigFppfOver.toScheme 𝒞 S hS).map b)
      ((BigFppfOver.toScheme 𝒞 S hS).map c) ((BigFppfOver.toScheme 𝒞 S hS).map e)) :
    IsPullback a b c e := by
  have _ : ReflectsLimit (cospan c e) (BigFppfOver.toScheme 𝒞 S hS) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  exact IsPullback.of_map_of_faithful (BigFppfOver.toScheme 𝒞 S hS) h

end AlgebraicGeometry.FiniteFreeAlgebra

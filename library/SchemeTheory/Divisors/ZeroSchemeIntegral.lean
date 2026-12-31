/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFlatFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Divisors.RegularSectionIntegral

/-!
# Inverse images of zero schemes on integral schemes

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero`: if the inverse image of
  a section of an invertible module on an integral scheme is not zero, the inverse image of its zero
  scheme is an effective Cartier divisor.

## References

* [Stacks Project, Tag 0B6Y](0B6Y)
-/

public section

open AlgebraicGeometry CategoryTheory
open DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- Let `g : Y ⟶ X` with `Y` integral, and `s` a section of an invertible module on `X` with `g^* s
≠ 0`.  Then the inverse image in `Y` of the zero scheme of `s` is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_comap_zeroScheme_of_ne_zero {X Y : Scheme.{u}}
    (g : Y ⟶ X) [IsIntegral Y] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : Γ(L, ⊤))
    (hs : pullbackGlobalSections g L s ≠ 0) :
    IsEffectiveCartierDivisor ((zeroScheme X L s).comap g) := by
  rw [← DCAG.Divisors.zeroScheme_pullback g L s]
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero _ _ hs

end AlgebraicGeometry

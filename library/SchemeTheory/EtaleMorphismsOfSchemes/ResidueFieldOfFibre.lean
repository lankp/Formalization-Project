/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/GeometricallyIrreducibleFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# Residue fields and fibres that are spectra of fields

## Main results

* `AlgebraicGeometry.isIso_residueFieldMap_of_isIso_fiberToSpecResidueField`: if the fibre of `f`
  through `x` is the spectrum of the residue field of `f x`, then `f` induces an isomorphism of the
  residue fields at `x`.

## References

* [Stacks Project, Tag 02LC](https://stacks.math.columbia.edu/tag/02LC)
* [Stacks Project, Tag 01S4](https://stacks.math.columbia.edu/tag/01S4)
* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- If the fibre of `f` through `x` is the spectrum of the residue field of `f x`, then `f` induces
an isomorphism of the residue fields at `x`. -/
theorem isIso_residueFieldMap_of_isIso_fiberToSpecResidueField (f : X ⟶ S) (x : X)
    [IsIso (f.fiberToSpecResidueField (f x))] : IsIso (f.residueFieldMap x) := by
  have h₁ : IsIso ((f.fiberι (f x)).residueFieldMap (f.asFiber x)) :=
    isIso_residueFieldMap_of_isPreimmersion _ _
  have h₂ : IsIso ((S.fromSpecResidueField (f x)).residueFieldMap
      (f.fiberToSpecResidueField (f x) (f.asFiber x))) :=
    isIso_residueFieldMap_of_isPreimmersion _ _
  have hRHS : IsIso ((f.fiberToSpecResidueField (f x) ≫
      S.fromSpecResidueField (f x)).residueFieldMap (f.asFiber x)) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' h₂ inferInstance
  rw [← Scheme.Hom.fiber_fac f (f x), Scheme.residueFieldMap_comp] at hRHS
  have hfin : IsIso (f.residueFieldMap (f.fiberι (f x) (f.asFiber x))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((f.fiberι (f x)).residueFieldMap (f.asFiber x))
      h₁ hRHS
  rwa [Scheme.Hom.fiberι_asFiber] at hfin

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FlatPullbackCycles/SchemeTheoreticImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

import Preliminaries.Tags.EgaSgaAttribute

/-!
# Scheme-theoretic images of reduced and integral schemes

## Main results

* `DCAG.Chow.ker_eq_vanishingIdeal_support_of_isReduced`: the kernel ideal sheaf of a quasi-compact
  morphism out of a reduced scheme is the vanishing ideal sheaf of its own support.
* `DCAG.Chow.isReduced_image`: the scheme-theoretic image of a reduced scheme under a quasi-compact
  morphism is reduced.
* `DCAG.Chow.irreducibleSpace_image`: the scheme-theoretic image of an irreducible scheme under a
  quasi-compact morphism is irreducible.
* `DCAG.Chow.isIntegral_image`: the scheme-theoretic image of an integral scheme under a
  quasi-compact morphism is integral.

## References

* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-- The kernel ideal sheaf of a quasi-compact morphism out of a reduced scheme is the vanishing
ideal sheaf of its own support. -/
theorem ker_eq_vanishingIdeal_support_of_isReduced {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [IsReduced X] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal f.ker.support := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  refine (Ideal.radical_eq_iff.mpr ?_).symm
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective (RingHom.kerLift (f.app U).hom) (RingHom.kerLift_injective _)

/-- The scheme-theoretic image of a reduced scheme under a quasi-compact morphism is reduced. -/
theorem isReduced_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image := by
  rw [show f.image = (Scheme.IdealSheafData.vanishingIdeal f.ker.support).subscheme from
    congrArg Scheme.IdealSheafData.subscheme (ker_eq_vanishingIdeal_support_of_isReduced f)]
  infer_instance

/-- The scheme-theoretic image of an irreducible scheme under a quasi-compact morphism is
irreducible. -/
@[ega "I 9.5.9" "(ii), irreducible case"]
theorem irreducibleSpace_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [IrreducibleSpace X] : IrreducibleSpace f.image := by
  have hclosure := ((IrreducibleSpace.isIrreducible_univ X).image f.toImage.base
    f.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, (IsDominant.denseRange (f := f.toImage)).closure_range] at hclosure
  exact (irreducibleSpace_def _).mpr hclosure

/-- The scheme-theoretic image of an integral scheme under a quasi-compact morphism is integral. -/
@[ega "I 9.5.9" "(ii), integral case"]
theorem isIntegral_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image :=
  have := irreducibleSpace_image f
  have := isReduced_image f
  isIntegral_of_irreducibleSpace_of_isReduced _

end DCAG.Chow

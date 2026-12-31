/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingPullback/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing

/-!
# Nonvanishing loci and `pullbackGlobalSections`

## Main results

* `DCAG.NonvanishingPullback.pullbackGlobalSections_eq_pullbackGlobalSection`: the two definitions
  of the pullback of a global section agree.
* `DCAG.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections`: the inverse image
  of a nonvanishing locus is that of the pullback.

## References

* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace DCAG.NonvanishingPullback

variable {X Y : Scheme.{u}} (i : X ⟶ Y) (M : Y.Modules)

/-- The two definitions of the pullback of a global section agree. -/
theorem pullbackGlobalSections_eq_pullbackGlobalSection (s : Γ(M, ⊤)) :
    pullbackGlobalSections i M s = pullbackGlobalSection i M s := by
  change ((Scheme.Modules.pullback i).obj M).presheaf.map
      (eqToHom (show i ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ from rfl)).op
      (pullbackGlobalSection i M s) = _
  exact Functor.map_id_apply _ _ _

/-- The inverse image of the nonvanishing locus of a global section is the nonvanishing locus of its
pullback. -/
theorem preimage_nonvanishingLocus_pullbackGlobalSections (s : Γ(M, ⊤)) :
    i.base ⁻¹' DCAG.Ample.nonvanishingLocus M s =
      DCAG.Ample.nonvanishingLocus ((Scheme.Modules.pullback i).obj M)
        (pullbackGlobalSections i M s) := by
  rw [pullbackGlobalSections_eq_pullbackGlobalSection]
  exact preimage_nonvanishingLocus i M s

end DCAG.NonvanishingPullback

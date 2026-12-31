/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullback/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.PullbackSections.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic

/-!
# Ampleness and pullback along affine morphisms

## Main results

* `AlgebraicGeometry.Scheme.Modules.isAmple_pullback_of_isAffineHom`: the pullback of an ample
  invertible module along an affine morphism from a quasi-compact scheme is ample. For a closed
  immersion this is [Stacks, Tag 01PU].

## References

* [Stacks Project, Tag 01PU](https://stacks.math.columbia.edu/tag/01PU)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.SheafOfModules.Invertible

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
  [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property L]
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property ((Scheme.Modules.pullback f).obj L)]

/-- The pullback of an ample invertible module along an affine morphism from a quasi-compact scheme
is ample. -/
theorem isAmple_pullback_of_isAffineHom [IsAffineHom f] [CompactSpace X]
    (h : IsAmple Y L) : IsAmple X ((Scheme.Modules.pullback f).obj L) := by
  refine ⟨‹CompactSpace X›, fun x ↦ ?_⟩
  obtain ⟨n, hn, s, hxs, haff⟩ := h.exists_affine_nonvanishingLocus (f.base x)
  have key : DCAG.SheafOfModules.nonvanishingOpen
        (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property
          ((Scheme.Modules.pullback f).obj L) (n : ℤ))
        (SheafOfModules.sectionsMap (pullbackTensorPowerIso f L n).hom
          (DCAG.SheafOfModules.modulePullbackSection f.toLRSHom _ s)) =
      f ⁻¹ᵁ DCAG.SheafOfModules.nonvanishingOpen
        (DCAG.SheafOfModules.TensorPower.tensorPower Y.toRingedSpace.presheaf
          (structureSheafRing Y.toRingedSpace).property L (n : ℤ)) s :=
    (TopologicalSpace.Opens.ext (DCAG.SheafOfModules.nonvanishingLocus_sectionsMap
      X.toRingedSpace (pullbackTensorPowerIso f L n) _)).trans
        (DCAG.SheafOfModules.preimage_nonvanishingOpen f _ s).symm
  exact ⟨n, hn, _, key.ge hxs, key ▸ haff.preimage f⟩

end AlgebraicGeometry.Scheme.Modules

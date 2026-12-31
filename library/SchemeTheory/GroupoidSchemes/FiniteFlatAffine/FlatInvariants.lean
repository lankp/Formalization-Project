/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/FlatInvariants.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.InvariantSpectrum

/-!
# Invariant functions after a flat extension of the invariant ring

Extending the invariant ring of an affine groupoid scheme along a flat ring map creates no new
invariant functions.

## Main results

* `AlgebraicGeometry.GroupoidScheme.canonicalMapToInvariantFunctions_bijective_of_flat`: the
  canonical map from the new base ring to the invariant functions is bijective.

## References

* [Stacks Project, Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)
-/

@[expose] public section

open DCAG.Groupoids
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- For a flat extension of the invariant ring of an affine groupoid scheme, the canonical map
from the new base ring to the invariant functions of the base-changed groupoid is bijective. -/
@[stacks 03BK "part (3), flat extensions of the invariant ring"]
theorem canonicalMapToInvariantFunctions_bijective_of_flat {S : Scheme.{u}}
    {G : GroupoidScheme S} {C' : Type u} [CommRing C'] [Algebra (invariantRing G) C']
    [Module.Flat (invariantRing G) C'] (G' : AffineInvariantBaseChange G C') :
    Function.Bijective G'.canonicalMapToInvariantFunctions := by
  let : Algebra (invariantRing G) Γ(G.arrows.left, ⊤) := invariantRingAlgebraArrow G
  let i := Algebra.linearMap (invariantRing G) Γ(G.objects.left, ⊤)
  let d := (sourceAlgHom G).toLinearMap - (targetAlgHom G).toLinearMap
  have hexact : Function.Exact i d := fun a ↦
    ⟨fun ha ↦ ⟨⟨a, sub_eq_zero.mp ha⟩, rfl⟩, fun ⟨c, hc⟩ ↦ hc ▸ sub_eq_zero.mpr c.2⟩
  have hi (x : C') : i.rTensor C' (1 ⊗ₜ x) =
      G'.objectRingEquiv (G'.canonicalMapToInvariantFunctions x).val := by
    rw [G'.objectRingEquiv_canonicalMapToInvariantFunctions, LinearMap.rTensor_tmul,
      Algebra.linearMap_apply, map_one, Algebra.TensorProduct.includeRight_apply]
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have h : (1 : invariantRing G) ⊗ₜ[invariantRing G] x = 1 ⊗ₜ y :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := C') i Subtype.val_injective
        (by rw [hi, hi, hxy])
    simpa using congrArg (TensorProduct.lid (invariantRing G) C') h
  · have hz : d.rTensor C' (G'.objectRingEquiv z.val) = 0 := by
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
      exact (G'.arrowRingEquiv_sourceMap z.val).symm.trans
        ((congrArg G'.arrowRingEquiv z.2).trans (G'.arrowRingEquiv_targetMap z.val))
    obtain ⟨t, ht⟩ := (Module.Flat.rTensor_exact C' hexact _).mp hz
    refine ⟨TensorProduct.lid _ _ t, Subtype.ext (G'.objectRingEquiv.injective ?_)⟩
    rw [← hi, ← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply, ht]

end AlgebraicGeometry.GroupoidScheme

end

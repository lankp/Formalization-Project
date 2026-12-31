/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/FibreRegularSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.Depth

/-!
# Lifting a maximal regular sequence of a Cohen–Macaulay fibre

## Main results

* `DCAG.AlgebraicGeometry.exists_lift_fibre_isRegular_of_isCohenMacaulayLocalRing`: if the local
  ring of the fibre of `f : X ⟶ S` through `x` is Cohen–Macaulay of dimension `r`, then there are
  `r` elements of `𝒪_{X, x}` whose images in it form a regular sequence.

## References

* [Stacks Project, Lemma 37.23.4 (Tag 0570)](https://stacks.math.columbia.edu/tag/0570)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry

/-- The transport along an equality followed by the transport back is the identity. -/
private theorem cast_symm_cast_eq {α : Sort*} {β : α → Sort*} {a b : α} (h : a = b) (y : β a) :
    h.symm ▸ (h ▸ y) = y := by
  cases h
  rfl

/-- If the local ring of the fibre of `f` through `x` is Cohen–Macaulay, there are elements of
`𝒪_{X, x}`, as many as its Krull dimension, whose images in it form a regular sequence. -/
theorem exists_lift_fibre_isRegular_of_isCohenMacaulayLocalRing {X S : Scheme.{u}} (f : X ⟶ S)
    (x : X) (hf : ∀ y : S, IsLocallyNoetherian (f.fiber y))
    (hCM : letI := hf (f x)
      IsCohenMacaulayLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) :
    ∃ (r : ℕ) (h : Fin r → X.presheaf.stalk x),
      (r : WithBot ℕ∞) = ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) ∧
        RingTheory.Sequence.IsRegular ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
          (List.ofFn fun i : Fin r ↦
            ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
              ((f.fiberι_asFiber x).symm ▸ h i)) := by
  let _ := hf (f x)
  set R := (f.fiber (f x)).presheaf.stalk (f.asFiber x)
  obtain ⟨ss, -, hreg, hlen⟩ := exists_isRegular_length_eq_depth_of_cohenMacaulay hCM
  have hdepth : (Module.depthSup R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) =
      ringKrullDim R := by
    rwa [← Module.supportDim_self_eq_ringKrullDim]
  choose h hh using fun i ↦ (f.fiberι (f x)).stalkMap_surjective (f.asFiber x) (ss.get i)
  refine ⟨ss.length, fun i ↦ f.fiberι_asFiber x ▸ h i,
    (congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) hlen).trans hdepth, ?_⟩
  have hfun : (fun i : Fin ss.length ↦
      ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
        ((f.fiberι_asFiber x).symm ▸ (f.fiberι_asFiber x ▸ h i))) = ss.get := by
    funext i
    rw [cast_symm_cast_eq (β := fun z ↦ ↑(X.presheaf.stalk z)) (f.fiberι_asFiber x) (h i)]
    exact hh i
  rwa [hfun, List.ofFn_get]

end DCAG.AlgebraicGeometry

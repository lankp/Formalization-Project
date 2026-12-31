/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank128/FiberDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
public import SchemeTheory.Varieties.Defs.Dimension.Formula

/-!
# The dimension of a fibre at a point

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg`: for a morphism
  `f` locally of finite type, `dim_x X_{f x} = dim 𝒪_{X_{f x}, x} + trdeg κ(x)⁄κ(f x)`.

## References

* [Stacks Project, Tag 02FX](https://stacks.math.columbia.edu/tag/02FX)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- For a morphism `f` locally of finite type, the dimension at `x` of the fibre through `x` is the
dimension of its local ring at `x` plus the transcendence degree of `κ(x)` over `κ(f x)` ([Stacks,
Tag 02FX]). -/
@[stacks 02FX, ega "IV 17.15.8" "more general", sga "1 II 5.8" "n = p + trdeg_k κ(x)"]
theorem topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg
    (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) +
        (Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) :
          WithBot ℕ∞) := by
  let k := S.residueField (f x)
  let g : f.fiber (f x) ⟶ Spec (.of k) := f.fiberToSpecResidueField (f x)
  let _ : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  have h := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k (f.fiber (f x)) g (f.asFiber x)
  rw [f.trdeg_residueField_fiber x] at h
  rw [h, add_comm]

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FinitelyPresented/FreeMapAtGenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import SchemeTheory.MoreOnFlatness.Flat.CompleteDevissageStep

/-!
# The kernel of a map to a tensor product with a flat algebra

## Main results

* `Algebra.ker_map_id_of_flat`: for a flat `D`-algebra `C`, the kernel of `C ⊗[D] N → C ⊗[D] P` is
  the extension of the kernel of `N → P`.
* `Algebra.ker_algebraMap_tensorProduct_left`: for a flat `D`-algebra `C`, the kernel of
  `C → C ⊗[D] N` is the extension of the kernel of `D → N`.

## References

* [Stacks Project, Tag 05IA](https://stacks.math.columbia.edu/tag/05IA)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

/-- For a flat `D`-algebra `C` and a map `f : N → P` of `D`-algebras, the kernel of
`C ⊗[D] N → C ⊗[D] P` is the extension of the kernel of `f`. -/
theorem Algebra.ker_map_id_of_flat {D C N P : Type*} [CommRing D] [CommRing C]
    [CommRing N] [CommRing P] [Algebra D C] [Algebra D N] [Algebra D P] [Module.Flat D C]
    (f : N →ₐ[D] P) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id D C) f) =
      (RingHom.ker f).map (Algebra.TensorProduct.includeRight : N →ₐ[D] C ⊗[D] N) := by
  rw [← Submodule.restrictScalars_inj D]
  change LinearMap.ker
    (TensorProduct.AlgebraTensorModule.lTensor D C f.toLinearMap) = _
  rw [Module.Flat.ker_lTensor_eq]
  exact (Ideal.map_includeRight_eq (RingHom.ker f)).symm

/-- For a flat `D`-algebra `C`, the kernel of `C → C ⊗[D] N` is the extension to `C` of the kernel
of `D → N`. -/
theorem Algebra.ker_algebraMap_tensorProduct_left (D C N : Type*) [CommRing D]
    [CommRing C] [CommRing N] [Algebra D C] [Algebra D N] [Module.Flat D C] :
    RingHom.ker (algebraMap C (C ⊗[D] N)) =
      (RingHom.ker (algebraMap D N)).map (algebraMap D C) := by
  let e := Algebra.TensorProduct.rid D C C
  have he : (algebraMap C (C ⊗[D] N)).comp e.toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id D C) (Algebra.ofId D N)).toRingHom := by
    refine RingHom.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul x y =>
      change (y • x) ⊗ₜ[D] (1 : N) = x ⊗ₜ[D] algebraMap D N y
      rw [TensorProduct.smul_tmul]
      simp [Algebra.smul_def]
  have h := Algebra.ker_map_id_of_flat (C := C) (Algebra.ofId D N)
  change RingHom.ker (Algebra.TensorProduct.map (AlgHom.id D C)
    (Algebra.ofId D N)).toRingHom = _ at h
  rw [← he, ← RingHom.comap_ker] at h
  have hh := congrArg (Ideal.map e.toRingHom) h
  rw [Ideal.map_comap_of_surjective e.toRingHom e.surjective] at hh
  change RingHom.ker (algebraMap C (C ⊗[D] N)) =
    Ideal.map e.toRingHom
      ((RingHom.ker (algebraMap D N)).map
        (Algebra.TensorProduct.includeRight : D →ₐ[D] C ⊗[D] D).toRingHom) at hh
  rw [Ideal.map_map] at hh
  have hcomp : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : D →ₐ[D] C ⊗[D] D).toRingHom = algebraMap D C := by
    ext x
    simp [e, Algebra.smul_def]
  simpa only [hcomp] using hh

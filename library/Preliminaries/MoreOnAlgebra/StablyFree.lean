/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/StablyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Free modules modulo an ideal

Let `I` be an ideal of a ring `R` and `ι` a type.  The kernel of the reduction `Rᶥ → (R ⧸ I)ᶥ` is
`I • ⊤` if `ι` is finite.

## References

* [Stacks Project, Tag 0BC3](https://stacks.math.columbia.edu/tag/0BC3)
* [Stacks Project, Tag 0BC4](https://stacks.math.columbia.edu/tag/0BC4)
* [Stacks Project, Tag 0BC5](https://stacks.math.columbia.edu/tag/0BC5)
-/

@[expose] public section

universe u v w x

namespace Module

section Lift

variable {R : Type u} [CommRing R]

/-- Coordinatewise reduction `Rᶥ → (R ⧸ I)ᶥ`, as a map of `R`-modules. -/
def quotientPiMap (I : Ideal R) {ι : Type v} : (ι → R) →ₗ[R] (ι → R ⧸ I) where
  toFun x i := Ideal.Quotient.mk I (x i)
  map_add' x y := by ext i; simp
  map_smul' r x := by
    ext i
    change Ideal.Quotient.mk I (r * x i) =
      Ideal.Quotient.mk I r * Ideal.Quotient.mk I (x i)
    exact (Ideal.Quotient.mk I).map_mul r (x i)

/-- Coordinatewise reduction `Rᶥ → (R ⧸ I)ᶥ` is surjective. -/
theorem quotientPiMap_surjective (I : Ideal R) {ι : Type v} :
    Function.Surjective (quotientPiMap I (ι := ι)) := by
  classical
  intro y
  choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (y i)
  exact ⟨x, funext hx⟩

/-- On a finite free module, `I • ⊤` is the submodule of tuples with all coordinates in `I`. -/
theorem ideal_smul_top_pi (I : Ideal R) {ι : Type v} [Finite ι] :
    I • (⊤ : Submodule R (ι → R)) =
      Submodule.pi Set.univ (fun _ : ι ↦ (I : Submodule R R)) := by
  classical
  have := Fintype.ofFinite ι
  ext x
  constructor
  · rintro hx i -
    have hproj : Function.Surjective (LinearMap.proj i : (ι → R) →ₗ[R] R) :=
      fun y ↦ ⟨fun _ ↦ y, rfl⟩
    have hmap : (I • (⊤ : Submodule R (ι → R))).map (LinearMap.proj i) = I := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hproj]
      simp
    have hm : (LinearMap.proj i) x ∈ (I • (⊤ : Submodule R (ι → R))).map
        (LinearMap.proj i) := Submodule.mem_map_of_mem hx
    simpa [LinearMap.proj_apply] using hmap ▸ hm
  · intro hx
    have hx' : ∀ i, x i ∈ I := fun i ↦ (Submodule.mem_pi.mp hx) i (Set.mem_univ i)
    have hsum : x = ∑ i, x i • (Pi.single i (1 : R)) := by
      calc
        x = ∑ i, Pi.single i (x i) := (LinearMap.sum_single_apply (fun _ : ι ↦ R) x).symm
        _ = ∑ i, x i • (Pi.single i (1 : R)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext j
          by_cases hij : i = j <;> simp [hij]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hx' i) (by simp)

end Lift

end Module

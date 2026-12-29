/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/StablyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.CommutativeAlgebra.Jacobson.Ideal

/-!
# Stably free modules

Two modules over a ring are *stably isomorphic* if they become isomorphic after adding a finite
free summand to each, and a module is *stably free* if it is stably isomorphic to a free module.
Stable freeness itself is Mathlib's `Module.IsStablyFree`, which is phrased as the existence of a
finite free module `N` with `M × N` free; the first result below identifies that with the source
definition.

This file collects the elementary theory of stable freeness: its behaviour on the terms of a
short exact sequence, and the fact that stably free modules lift along an ideal contained in the
Jacobson radical.

## Implementation notes

A finite free summand is spelled `Fin n → R`, and an arbitrary free module — needed to state
stable isomorphy to a *free* module without fixing a universe — is packaged as an object of
`ModuleCat R`. A short exact sequence `0 → P' → P → P'' → 0` is given by two linear maps together
with injectivity of the first, exactness at the middle term, and surjectivity of the second. The
reduction of a module `M` along an ideal `I` is `M ⧸ I • ⊤` with its `R ⧸ I`-module structure.

Projectivity of the outer terms is not assumed in `Module.isStablyFree_two_out_of_three`: a
stably free module is projective, so only the quotient, whose projectivity splits the sequence,
needs the hypothesis.

## References

* [Stacks Project, Tag 0BC3](https://stacks.math.columbia.edu/tag/0BC3)
* [Stacks Project, Tag 0BC4](https://stacks.math.columbia.edu/tag/0BC4)
* [Stacks Project, Tag 0BC5](https://stacks.math.columbia.edu/tag/0BC5)
-/

universe u v w x

@[expose] public section

namespace Module

section Lift

variable {R : Type u} [CommRing R]

/-- Coordinatewise reduction `Rᶥ → (R ⧸ I)ᶥ`, as a map of `R`-modules. -/
public def quotientPiMap (I : Ideal R) {ι : Type v} : (ι → R) →ₗ[R] (ι → R ⧸ I) where
  toFun x i := Ideal.Quotient.mk I (x i)
  map_add' x y := by ext i; simp
  map_smul' r x := by
    ext i
    change Ideal.Quotient.mk I (r * x i) =
      Ideal.Quotient.mk I r * Ideal.Quotient.mk I (x i)
    exact (Ideal.Quotient.mk I).map_mul r (x i)

/-- Coordinatewise reduction `Rᶥ → (R ⧸ I)ᶥ` is surjective. -/
public theorem quotientPiMap_surjective (I : Ideal R) {ι : Type v} :
    Function.Surjective (quotientPiMap I (ι := ι)) := by
  classical
  intro y
  choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
  exact ⟨x, funext hx⟩

/-- On a finite free module, `I • ⊤` is the submodule of tuples with all coordinates in `I`. -/
public theorem ideal_smul_top_pi (I : Ideal R) {ι : Type v} [Finite ι] :
    I • (⊤ : Submodule R (ι → R)) =
      Submodule.pi Set.univ (fun _ : ι => (I : Submodule R R)) := by
  classical
  have := Fintype.ofFinite ι
  ext x
  constructor
  · rintro hx i -
    have hproj : Function.Surjective (LinearMap.proj i : (ι → R) →ₗ[R] R) :=
      fun y => ⟨fun _ => y, rfl⟩
    have hmap : (I • (⊤ : Submodule R (ι → R))).map (LinearMap.proj i) = I := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hproj]
      simp
    have hm : (LinearMap.proj i) x ∈ (I • (⊤ : Submodule R (ι → R))).map
        (LinearMap.proj i) := Submodule.mem_map_of_mem hx
    simpa [LinearMap.proj_apply] using hmap ▸ hm
  · intro hx
    have hx' : ∀ i, x i ∈ I := fun i => (Submodule.mem_pi.mp hx) i (Set.mem_univ i)
    have hsum : x = ∑ i, x i • (Pi.single i (1 : R)) := by
      calc
        x = ∑ i, Pi.single i (x i) := (LinearMap.sum_single_apply (fun _ : ι => R) x).symm
        _ = ∑ i, x i • (Pi.single i (1 : R)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ext j
          by_cases hij : i = j <;> simp [hij]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx' i) (by simp)

end Lift

end Module

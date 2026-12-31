/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCluster/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance

/-!
# Finite sets in affine basic opens

If a scheme has an open immersion `j` into `Spec R`, then every finite set in an open `W` lies in
`j ⁻¹ᵁ D(g) ⊆ W` for some `g : R`, and this open is affine.

## Main results

* `DCAG.AmpleCluster.exists_affine_preimage_basicOpen_of_finite`: this statement.
* `DCAG.AmpleCluster.exists_affine_basicOpen_of_finite_of_isQuasiAffine`: the case of a quasi-affine
  scheme and `R = Γ(X, ⊤)`.

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AmpleCluster

/-- A finite set of points of an open `W` of the spectrum of a ring is contained in a basic open
that is contained in `W`. -/
theorem exists_basicOpen_of_finite {R : Type*} [CommRing R] {E : Set (PrimeSpectrum R)}
    (hE : E.Finite) (W : Opens (PrimeSpectrum R)) (hEW : E ⊆ (W : Set (PrimeSpectrum R))) :
    ∃ g : R, E ⊆ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ∧
      PrimeSpectrum.basicOpen g ≤ W := by
  obtain ⟨g, hgI, hg⟩ := exists_mem_forall_notMem_of_forall_not_le
    (hE.image PrimeSpectrum.asIdeal) (by rintro _ ⟨x, -, rfl⟩; exact x.isPrime)
    (I := Ideal.span {r | PrimeSpectrum.basicOpen r ≤ W}) (by
      rintro _ ⟨x, hx, rfl⟩ hle
      obtain ⟨_, ⟨r, rfl⟩, hxr, hrW⟩ :=
        Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens (hEW hx)
      exact hxr (hle (Ideal.subset_span hrW)))
  exact ⟨g, fun x hx ↦ hg _ ⟨x, hx, rfl⟩, fun p hp ↦ by_contra fun hpW ↦
    hp (Ideal.span_le.mpr (fun r (hr : _ ≤ W) ↦ by_contra fun h ↦ hpW (hr h)) hgI)⟩

/-- Let `j : X ⟶ Spec R` be an open immersion and `E` a finite set in an open `W`. There is `g : R`
such that `j ⁻¹ᵁ D(g)` is affine, contains `E` and is contained in `W`. -/
theorem exists_affine_preimage_basicOpen_of_finite {X : Scheme.{u}} {R : CommRingCat.{u}}
    (j : X ⟶ Spec R) [IsOpenImmersion j] {E : Set X} (hE : E.Finite)
    (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ g : R, IsAffineOpen (j ⁻¹ᵁ PrimeSpectrum.basicOpen g) ∧
      E ⊆ (j ⁻¹ᵁ PrimeSpectrum.basicOpen g : Set X) ∧
      j ⁻¹ᵁ PrimeSpectrum.basicOpen g ≤ W := by
  obtain ⟨g, hEg, hgW⟩ := exists_basicOpen_of_finite (hE.image j) (j ''ᵁ W)
    (Set.image_mono hEW)
  have himg : j ''ᵁ (j ⁻¹ᵁ PrimeSpectrum.basicOpen g) = PrimeSpectrum.basicOpen g := by
    refine Opens.ext ?_
    rw [Scheme.Hom.coe_image]
    exact Set.image_preimage_eq_of_subset (hgW.trans (j.image_le_opensRange W))
  refine ⟨g, ?_, fun x hx ↦ hEg ⟨x, hx, rfl⟩, fun y hy ↦ ?_⟩
  · rw [← j.isAffineOpen_iff_of_isOpenImmersion, himg]
    exact IsAffineOpen.Spec_basicOpen g
  · have h2 : y ∈ j ⁻¹ᵁ (j ''ᵁ W) := hgW hy
    rwa [j.preimage_image_eq] at h2

/-- On a quasi-affine scheme, a finite set in an open `W` lies in an affine basic open of a global
function that is contained in `W`. -/
theorem exists_affine_basicOpen_of_finite_of_isQuasiAffine {X : Scheme.{u}} [X.IsQuasiAffine]
    {E : Set X} (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ g : Γ(X, ⊤), IsAffineOpen (X.basicOpen g) ∧ E ⊆ (X.basicOpen g : Set X) ∧
      X.basicOpen g ≤ W := by
  obtain ⟨g, haff, hEU, hUW⟩ := exists_affine_preimage_basicOpen_of_finite X.toSpecΓ hE W hEW
  rw [X.toSpecΓ_preimage_basicOpen] at haff hEU hUW
  exact ⟨g, haff, hEU, hUW⟩

end DCAG.AmpleCluster

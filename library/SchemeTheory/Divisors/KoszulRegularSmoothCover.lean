/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/KoszulRegularSmoothCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.MoreOnAlgebra.Descent
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Stalkwise
public import SchemeTheory.Divisors.RegularImmersion.RelativeFlatness

/-!
# Koszul-regular immersions after a smooth cover

A Koszul-regular closed immersion becomes regular after base change along a surjective smooth
morphism.

## Main results

* `DCAG.AlgebraicGeometry.exists_affine_koszul_kernel`: a Koszul-regular family generates the
  kernel on sections over an affine open around each point.

## References

* [Stacks Project, Lemma 31.21.5 (Tag 0692)](https://stacks.math.columbia.edu/tag/0692)
* [Stacks Project, Lemma 31.20.4 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Definition 31.21.1 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Tag 068Q](https://stacks.math.columbia.edu/tag/068Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace DCAG.AlgebraicGeometry

/-! ### Properness of the ideal spanned by generators of a defining ideal -/

/-- A family of elements killed by a ring map to a nontrivial ring spans a proper ideal. -/
theorem span_ne_top_of_map_to_nontrivial {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {r : ℕ} (f : Fin r → R) (hf : ∀ i, φ (f i) = 0) :
    Ideal.span (Set.range f) ≠ ⊤ :=
  ne_top_of_le_ne_top (RingHom.ker_ne_top φ)
    (Ideal.span_le.mpr (Set.range_subset_iff.2 fun i ↦ RingHom.mem_ker.mpr (hf i)))

/-- A family of sections over an open meeting the image of `j` that vanishes in the source of `j`
spans a proper ideal. -/
theorem span_ne_top_of_sections_map_eq_zero {Z X : Scheme.{u}} (j : Z ⟶ X) (U : X.Opens)
    (z : Z) (hz : j z ∈ U) {r : ℕ} (f : Fin r → Γ(X, U))
    (hf : ∀ k, (j.app U).hom (f k) = 0) :
    Ideal.span (Set.range f) ≠ ⊤ := by
  have hS : (0 : Γ(Z, j ⁻¹ᵁ U)) ≠ 1 := by
    intro h
    have hg := congrArg (Z.presheaf.germ (j ⁻¹ᵁ U) z hz) h
    simp only [map_zero, map_one] at hg
    exact (zero_ne_one : (0 : Z.presheaf.stalk z) ≠ 1) hg
  have : Nontrivial Γ(Z, j ⁻¹ᵁ U) := nontrivial_of_ne 0 1 hS
  exact span_ne_top_of_map_to_nontrivial (j.app U).hom f hf

/-! ### The affine chart with a Koszul-regular generating family -/

/-- Around every point of the source of a closed immersion with Koszul-regular defining ideal
sheaf there is an affine open of the target over which the kernel on sections is spanned by a
Koszul-regular family generating a proper ideal. -/
theorem exists_affine_koszul_kernel {Z X : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    (hj : IsKoszulRegularIdealSheaf X.toRingedSpace (definingIdealOfHom j)) (z : Z) :
    ∃ (U : X.affineOpens) (_hz : j z ∈ U.1) (r : ℕ) (f : Fin r → Γ(X, U.1)),
      Koszul.IsKoszulRegular f ∧
        RingHom.ker (j.app U.1).hom = Ideal.span (Set.range f) ∧
        Ideal.span (Set.range f) ≠ ⊤ := by
  obtain ⟨U, hz, r, f, hgen, hf⟩ :=
    (RegularIdealSheaf.isKoszulRegularIdealSheaf_iff_affine X (definingIdealOfHom j)).mp hj (j z)
      (AlgebraicGeometry.mem_idealQuotientSupport_definingIdealOfHom j z)
  have hker : RingHom.ker (j.app U.1).hom = Ideal.span (Set.range f) :=
    ker_app_eq_span_range j U.2 f hgen
  refine ⟨U, hz, r, f, hf, hker, ?_⟩
  exact span_ne_top_of_sections_map_eq_zero j U.1 z hz f fun k ↦
    RingHom.mem_ker.mp (hker.ge (Ideal.subset_span ⟨k, rfl⟩))

/-! ### Transport of Koszul regularity -/

open scoped TensorProduct

/-- Transporting Koszul regularity along a ring isomorphism. -/
theorem isKoszulRegular_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {n : ℕ} {f : Fin n → R} (hf : Koszul.IsKoszulRegular f) :
    Koszul.IsKoszulRegular fun k ↦ e (f k) := by
  let _ := e.toRingHom.toAlgebra
  have : Module.Flat R S := RingHom.Flat.of_bijective e.bijective
  intro k hk
  have h := hf k hk
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  obtain ⟨E⟩ := Koszul.koszulHomology_baseChange_equiv (S := S) f k
  exact E.toEquiv.subsingleton

/-! ### Regularity of an immersion through an isomorphism of the source -/

/-- Precomposing with an isomorphism does not change the defining ideal of a morphism. -/
theorem definingIdealOfHom_comp_iso {Z Z' X : Scheme.{u}} (e : Z' ≅ Z) (i : Z ⟶ X) :
    definingIdealOfHom (e.hom ≫ i) = definingIdealOfHom i := by
  refine eq_definingIdealOfHom_of_mem_iff i _ fun U s ↦ ?_
  change ((e.hom ≫ i).app U) s = 0 ↔ (i.app U) s = 0
  rw [Scheme.Hom.comp_app]
  change (e.hom.app (i ⁻¹ᵁ U)) ((i.app U) s) = 0 ↔ (i.app U) s = 0
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (e.hom.app _)).injective

end DCAG.AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Normalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality

/-!
# Normalized dualizing complexes

A dualizing complex `ω` over a Noetherian local ring with residue field `k` is normalized if
`RHom(k, ω)` is `k` in degree zero.

## Main definitions

* `Dualizing.IsNormalizedDualizingComplex`: normalized dualizing complexes.

## Main results

* `Dualizing.residueSingle_shift_hom_eq_zero`: over a field there is no nonzero morphism from the
  field to its shift by `n ≠ 0`.

## References

* [Stacks Project, Tag 0AX1](https://stacks.math.columbia.edu/tag/0AX1)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- A dualizing complex `ω` over a Noetherian local ring with residue field `k` is normalized if
`RHom(k, ω)` is `k` in degree zero. -/
@[stacks 0A7M "normalization of dualizing complexes"]
def IsNormalizedDualizingComplex {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (K : DerivedCategory (ModuleCat.{max v u} A)) : Prop :=
  IsDualizingComplex K ∧
    Nonempty
      ((derivedHom.{u, v} (IsLocalRing.residue A)).obj K ≅
        (DerivedCategory.singleFunctor
          (ModuleCat.{max v u} (IsLocalRing.ResidueField A)) 0).obj
            ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField A)).obj
              (ModuleCat.of (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A))))

/-- A finite local homomorphism is finite on residue fields. -/
theorem residueFieldMap_finite
    {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f] (hf : f.Finite) :
    (IsLocalRing.ResidueField.map f).Finite := by
  apply RingHom.Finite.of_comp_finite
    (f := IsLocalRing.residue A) (g := IsLocalRing.ResidueField.map f)
  rw [IsLocalRing.ResidueField.map_comp_residue]
  exact (RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective).comp hf

/-- A field extension `K ⟶ L` has a retraction that is linear over every ring `A` acting through
`K`. -/
theorem exists_linearMap_retraction_of_fieldExtension
    {A K L : Type*} [CommRing A] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] :
    ∃ (r : L →ₗ[A] K) (i : K →ₗ[A] L), r.comp i = LinearMap.id := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨r.restrictScalars A, (Algebra.linearMap K L).restrictScalars A, ?_⟩
  ext x
  exact LinearMap.congr_fun hr x

/-- The identity of a field in degree zero is a nonzero morphism in the derived category. -/
theorem residueSingle_id_ne_zero (k : Type u) [Field k] :
    (𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj
      ((ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k))) :
        (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj
          ((ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj
          ((ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k))) ≠ 0 := by
  exact fun h ↦ not_subsingleton (ULift.{v} k) (ModuleCat.isZero_iff_subsingleton.mp
    (Limits.IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0) _
      ((Limits.IsZero.iff_id_eq_zero _).mpr h)))

/-- Over a field there is no nonzero morphism from the field to its shift by `n ≠ 0`. -/
theorem residueSingle_shift_hom_eq_zero (k : Type u) [Field k]
    (n : ℤ) (hn : n ≠ 0) :
    ∀ φ : ((DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj
      ((ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k))) ⟶
        (((DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj
          ((ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)))⟦n⟧), φ = 0 := by
  let M := (ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)
  let S := (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj M
  intro φ
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hLE : S.IsLE 0 := inferInstance
    have hGE : (S⟦n⟧).IsGE (-n) :=
      DerivedCategory.TStructure.t.isGE_shift _ 0 n (-n) (by lia)
    exact DerivedCategory.TStructure.t.zero φ 0 (-n) (by lia)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℤ) := ⟨(n - 1).toNat, by lia⟩
    have := HasExt.standard (ModuleCat.{max v u} k)
    let e : Abelian.Ext M M (m + 1) :=
      (Abelian.Ext.homLinearEquiv (R := k) (X := M) (Y := M)).symm φ
    simpa [e] using congrArg (Abelian.Ext.homLinearEquiv (R := k) (X := M) (Y := M))
      (Abelian.Ext.eq_zero_of_projective e)

end Dualizing

end

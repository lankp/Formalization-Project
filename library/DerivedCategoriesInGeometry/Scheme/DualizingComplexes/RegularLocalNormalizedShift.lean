/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RegularLocalNormalizedShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DepthFromExt
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# The normalized dualizing complex of a regular local ring

Let `A` be a regular local ring of dimension `d`. Then the shift of `A` in degree zero by `d` is a
normalized dualizing complex.

## Main results

* `Dualizing.exists_ringKrullDim_eq_and_isNormalizedDualizingComplex_single_self_shift`: the shift
  by the dimension is normalized.

## References

* [Stacks Project, Tag 0A7L](https://stacks.math.columbia.edu/tag/0A7L)
* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0AWX](https://stacks.math.columbia.edu/tag/0AWX)
* [Stacks Project, Tag 0G02](https://stacks.math.columbia.edu/tag/0G02)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- For a nonzero ring `A` the group `Ext^{-n}(A, A[n])` is nonzero. -/
theorem nontrivial_ext_single_self_shift (A : Type u) [CommRing A] [Nontrivial A]
    (n : ℤ) :
    Nontrivial (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
      (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))⟦n⟧)
      (-n)) := by
  let S := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let e : (S⟦n⟧)⟦-n⟧ ≅ S :=
    (shiftFunctorCompIsoId (DerivedCategory (ModuleCat.{u} A)) n (-n) (by lia)).app S
  refine ⟨⟨e.inv, 0, fun h ↦ not_subsingleton A (ModuleCat.isZero_iff_subsingleton.mp
    (Limits.IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0) (ModuleCat.of A A)
      ((Limits.IsZero.iff_id_eq_zero S).mpr ?_)))⟩⟩
  exact e.inv_hom_id.symm.trans ((congrArg (· ≫ e.hom) h).trans Limits.zero_comp)

/-- Let `A` be a regular local ring of dimension `d`. Then `A[d]` is a normalized dualizing complex.
-/
theorem exists_ringKrullDim_eq_and_isNormalizedDualizingComplex_single_self_shift
    (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    ∃ d : ℕ, ringKrullDim A = (d : ℕ∞) ∧
      IsNormalizedDualizingComplex.{u, 0}
        ((((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A A))⟦(d : ℤ)⟧)) := by
  set S := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  obtain ⟨m, hm⟩ := exists_isNormalizedDualizingComplex_shift.{u, 0} S
    (IsRegularLocalRing.isGorensteinLocalRing A)
  obtain ⟨delta, hleast, hdepth⟩ :=
    depth_eq_least_nonzero_negative_ext.{u, 0} (A := A) (M := A) (S⟦-m⟧) hm inferInstance
  have hkrull : ringKrullDim A = ((delta : ℕ∞) : WithBot ℕ∞) := by
    rw [← depth_eq_ringKrullDim_of_isRegularLocalRing A, hdepth]
  have hsupp : Module.supportDim A A = ((delta : ℕ) : WithBot ℕ∞) :=
    (Module.supportDim_self_eq_ringKrullDim (R := A)).trans hkrull
  have hnt : Nontrivial (DerivedCategory.Ext S (S⟦-m⟧) m) := by
    simpa using nontrivial_ext_single_self_shift A (-m)
  have hIcc := ext_degree_mem_Icc_of_nontrivial.{u, 0} (A := A) (M := A) (S⟦-m⟧) hm delta hsupp
    m hnt
  have hupper : m ≤ 0 := hIcc.2
  have hlower : -(delta : ℤ) ≤ m := hIcc.1
  have hmem : Nontrivial (DerivedCategory.Ext S (S⟦-m⟧) (-(((-m).toNat : ℕ) : ℤ))) := by
    rwa [show -(((-m).toNat : ℕ) : ℤ) = m by lia]
  have hd : ((delta : ℕ) : ℤ) = -m := by
    have := hleast.2 hmem
    lia
  exact ⟨delta, hkrull, by rwa [hd]⟩

end Dualizing

end

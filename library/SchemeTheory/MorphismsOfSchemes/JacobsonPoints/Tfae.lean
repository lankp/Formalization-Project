/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/JacobsonPoints/Tfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField

/-!
# Jacobson schemes and finite type points

## Main results

* `AlgebraicGeometry.jacobsonSpace_finiteTypePoints_tfae`: a scheme `S` is Jacobson if and only if
  its finite type points are its closed points, and if and only if morphisms locally of finite type
  to `S` take closed points to closed points.

## References

* [Stacks Project, Tag 01TB](https://stacks.math.columbia.edu/tag/01TB)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A point that is closed in `T` is closed in its fibre. -/
private theorem isClosed_singleton_asFiber {T S : Scheme.{u}} (f : T ⟶ S) {t : T}
    (ht : IsClosed ({t} : Set T)) : IsClosed ({f.asFiber t} : Set (f.fiber (f t))) := by
  have hpre : (f.fiberι (f t)) ⁻¹' ({t} : Set T) = {f.asFiber t} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (f.fiberι (f t)).isEmbedding.injective.eq_iff' (f.fiberι_asFiber t)
  exact hpre ▸ ht.preimage (f.fiberι _).continuous

/-- For a scheme `S` the following are equivalent: `S` is Jacobson; its finite type points are its
closed points; every morphism `T ⟶ S` locally of finite type takes closed points to closed points;
it does so with finite extensions of residue fields ([Stacks, Tag 01TB]). -/
@[stacks 01TB, ega "IV 10.4.7" "(1) => (3)", ega "IV 10.9.2" "more general"]
theorem jacobsonSpace_finiteTypePoints_tfae (S : Scheme.{u}) :
    List.TFAE [
      JacobsonSpace S,
      S.finiteTypePoints = {s | IsClosed ({s} : Set S)},
      ∀ (T : Scheme.{u}) (f : T ⟶ S) [LocallyOfFiniteType f] (t : T),
        IsClosed ({t} : Set T) → IsClosed ({f t} : Set S),
      ∀ (T : Scheme.{u}) (f : T ⟶ S) [LocallyOfFiniteType f] (t : T),
        IsClosed ({t} : Set T) → (
          IsClosed ({f t} : Set S) ∧
            letI := (f.residueFieldMap t).hom.toAlgebra
            Module.Finite (S.residueField (f t)) (T.residueField t))] := by
  tfae_have 1 → 4 := by
    intro _ T f _ t ht
    exact ⟨mem_closedPoints_iff.mp (f.closedPoints_subset_preimage_closedPoints
      (mem_closedPoints_iff.mpr ht)),
      (isClosed_asFiber_iff_finite_residueField f t).mp (isClosed_singleton_asFiber f ht)⟩
  tfae_have 4 → 3 := by
    intro h T f _ t ht
    exact (h T f t ht).1
  tfae_have 3 → 2 := by
    refine fun h ↦ Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · change AlgebraicGeometry.IsFiniteTypePoint x at hx
      have : LocallyOfFiniteType (S.fromSpecResidueField x) := hx.1
      change IsClosed ({x} : Set S)
      simpa only [Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint _)] using
        h (Spec (.of (S.residueField x))) (S.fromSpecResidueField x)
          (IsLocalRing.closedPoint (S.residueField x))
          (IsLocalRing.isClosed_singleton_closedPoint _)
    · obtain ⟨y, hy, hfin⟩ := inter_finiteTypePoints_nonempty hx.isLocallyClosed ⟨x, rfl⟩
      simpa only [Set.mem_singleton_iff.mp hy] using hfin
  tfae_have 2 → 1 := fun h ↦ ⟨by
    intro Z hZ
    change closure (Z ∩ {s | IsClosed ({s} : Set S)}) = Z
    rw [← h]
    exact closure_inter_finiteTypePoints (S := S) (T := Z) hZ⟩
  tfae_finish

end AlgebraicGeometry

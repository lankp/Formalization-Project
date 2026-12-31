/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/NormalCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# Normal locally Noetherian schemes

## Main results

* `AlgebraicGeometry.isNormal_iff_exists_iso_coproduct_integral_normal`: a locally Noetherian scheme
  is normal if and only if it is a disjoint union of integral normal schemes ([Stacks, Tag 033N]).
* `AlgebraicGeometry.isNormal_iff_exists_iso_finite_coproduct_integral_normal`: a Noetherian scheme
  is normal if and only if it is a finite disjoint union of integral normal schemes ([Stacks, Tag
  033M]).

## References

* [Stacks Project, Tag 033M](https://stacks.math.columbia.edu/tag/033M)
* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A locally Noetherian scheme is normal if and only if it is a disjoint union of integral normal
schemes ([Stacks, Tag 033N]). -/
@[stacks 033N]
theorem isNormal_iff_exists_iso_coproduct_integral_normal
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    IsNormal X ↔
      ∃ (ι : Type u) (Y : ι → Scheme.{u})
          (_ : ∀ i, IsNormal (Y i)) (_ : ∀ i, IsIntegral (Y i)),
        Nonempty (X ≅ ∐ Y) :=
  isNormal_iff_exists_iso_coproduct (X := X) (finite_irreducibleComponents_of_isCompact X)

/-- A Noetherian scheme is normal if and only if it is a finite disjoint union of integral normal
schemes ([Stacks, Tag 033M]). -/
@[stacks 033M]
theorem isNormal_iff_exists_iso_finite_coproduct_integral_normal
    (X : Scheme.{u}) [IsNoetherian X] :
    IsNormal X ↔
      ∃ (ι : Type u) (_ : Finite ι) (Y : ι → Scheme.{u})
          (_ : ∀ i, IsNormal (Y i)) (_ : ∀ i, IsIntegral (Y i)),
        Nonempty (X ≅ ∐ Y) := by
  have h := isNormal_iff_exists_iso_coproduct_integral_normal X
  constructor
  · intro hnormal
    obtain ⟨ι, Y, hnormalY, hintegralY, ⟨e⟩⟩ := h.mp hnormal
    let : CompactSpace (Σ i, Y i) := (e.hom.homeomorph.trans (sigmaMk Y).symm).compactSpace
    let : TopologicalSpace ι := ⊥
    let : DiscreteTopology ι := ⟨rfl⟩
    have hsurj : Function.Surjective (Sigma.fst : (Σ i, Y i) → ι) := fun i ↦ by
      let : IsIntegral (Y i) := hintegralY i
      exact ⟨⟨i, Classical.choice (IsIntegral.nonempty : Nonempty (Y i))⟩, rfl⟩
    have hc : IsCompact (Set.univ : Set ι) := by
      simpa [Set.range_eq_univ.mpr hsurj] using isCompact_univ.image
        (continuous_sigma fun _ ↦ continuous_const : Continuous (Sigma.fst : (Σ i, Y i) → ι))
    let : Finite ι := Finite.of_finite_univ hc.finite_of_discrete
    exact ⟨ι, inferInstance, Y, hnormalY, hintegralY, ⟨e⟩⟩
  · rintro ⟨ι, _, Y, hnormalY, hintegralY, e⟩; exact h.mpr ⟨ι, Y, hnormalY, hintegralY, e⟩

end AlgebraicGeometry

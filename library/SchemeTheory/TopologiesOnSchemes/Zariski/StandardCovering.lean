/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Zariski/StandardCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.StandardCoverings

/-!
# Refinement of Zariski coverings by standard coverings

## Main results

* `AlgebraicGeometry.Scheme.OpenCover.exists_isStandardZariski_refinement`: every Zariski covering
  of an affine scheme has a refinement by finitely many standard opens.

## References

* [Stacks Project, Tag 020Q](https://stacks.math.columbia.edu/tag/020Q)
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace

universe u v

namespace AlgebraicGeometry.Scheme

private theorem OpenCover.exists_isStandardZariski_refinement_aux {T : Scheme}
    {𝒰 : T.OpenCover.{v}} :
    let β := Σ i, {f : Γ(T, ⊤) // T.basicOpen f ≤ (𝒰.f i).opensRange}
    ∀ (t : Finset β),
    Set.univ ⊆ ⋃ i ∈ t, (↑(T.basicOpen (↑i.snd : (↑Γ(T, ⊤) : Type u))) : Set ↥T) →
    let φ : Fin t.card → β := fun j ↦ t.equivFin.symm j
    let U : ULift.{v} (Fin t.card) → T.Opens := fun j ↦ T.basicOpen (φ j.down).2.1
    IsOpenCover U := by
  intro β t ht φ U
  apply IsOpenCover.mk
  apply Opens.ext
  ext x
  simp only [Opens.coe_iSup, Set.mem_iUnion, Opens.coe_top, Set.mem_univ, iff_true]
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  refine ⟨ULift.up (t.equivFin ⟨b, hb⟩), ?_⟩
  have hφ : φ (t.equivFin ⟨b, hb⟩) = b := by simp [φ]
  change x ∈ T.basicOpen (φ (t.equivFin ⟨b, hb⟩)).2.1
  rw [hφ]
  exact hxb

/-- Every Zariski covering of an affine scheme has a refinement by finitely many standard opens. -/
@[stacks 020Q]
theorem OpenCover.exists_isStandardZariski_refinement {T : Scheme.{u}} [IsAffine T]
    (𝒰 : T.OpenCover.{v}) :
    ∃ (𝒱 : T.OpenCover.{v}) (_refinement : 𝒱 ⟶ 𝒰),
      IsStandardZariskiCovering 𝒱 := by
  let β := Σ i, {f : Γ(T, ⊤) // T.basicOpen f ≤ (𝒰.f i).opensRange}
  have hcov : (Set.univ : Set T) ⊆ ⋃ b : β, (T.basicOpen b.2.1 : Set T) := by
    intro x _
    have hxrange : x ∈ Set.range (𝒰.f (𝒰.idx x)) := 𝒰.covers x
    obtain ⟨V, hVB, hxV, hV⟩ :=
      (isBasis_basicOpen T).exists_subset_of_mem_open hxrange
        (IsOpenImmersion.isOpen_range (𝒰.f (𝒰.idx x)))
    obtain ⟨_, ⟨f, rfl⟩, rfl⟩ := hVB
    exact Set.mem_iUnion.mpr ⟨⟨𝒰.idx x, f, hV⟩, hxV⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun b : β ↦ (T.basicOpen b.2.1 : Set T))
    (fun b ↦ (T.basicOpen b.2.1).isOpen) hcov
  let φ : Fin t.card → β := fun j ↦ t.equivFin.symm j
  let U : ULift.{v} (Fin t.card) → T.Opens := fun j ↦ T.basicOpen (φ j.down).2.1
  have hU : IsOpenCover U := OpenCover.exists_isStandardZariski_refinement_aux t ht
  let 𝒱 : T.OpenCover.{v} := T.openCoverOfIsOpenCover U hU
  let refinement : 𝒱 ⟶ 𝒰 :=
    { s₀ := fun j ↦ (φ j.down).1
      h₀ := fun j ↦ T.homOfLE (φ j.down).2.2 ≫ (𝒰.f (φ j.down).1).isoOpensRange.inv
      w₀ := fun b ↦ by
        change (T.homOfLE (φ b.down).2.2 ≫
          (𝒰.f (φ b.down).1).isoOpensRange.inv) ≫ 𝒰.f (φ b.down).1 =
            (T.basicOpen (φ b.down).2.1).ι
        simp [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp] }
  refine ⟨𝒱, refinement, Finite.of_injective ULift.down ULift.down_injective, ?_⟩
  exact fun j ↦ ⟨(φ j.down).2.1, Iso.refl _, (Category.id_comp _).symm⟩

end AlgebraicGeometry.Scheme

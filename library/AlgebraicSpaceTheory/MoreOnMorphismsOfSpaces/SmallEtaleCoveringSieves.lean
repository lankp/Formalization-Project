/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/EtaleTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite

/-!
# Covering sieves of the small étale site

## Main results

* `SmallEtale.mem_topology_iff_exists_mem_range`: a sieve on an étale chart is a covering if and
  only if its morphisms are jointly surjective.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- A sieve on an étale chart `A` is a covering for the small étale topology if and only if each
point of the scheme `A` is in the image of a morphism of the sieve. -/
theorem SmallEtale.mem_topology_iff_exists_mem_range (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) {A : SmallEtale B S hS F}
    (T : Sieve A) :
    T ∈ SmallEtale.topology B S hS F A ↔
      ∀ x : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj A),
        ∃ (V : SmallEtale B S hS F) (g : V ⟶ A), T.arrows g ∧
          x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
            ((SmallEtale.toOver B S hS F).map g)) := by
  refine ⟨fun hT x ↦ ?_, fun hT ↦ (SmallEtale.topology B S hS F).superset_covering ?_
    (SmallEtale.ofArrows_mem_topology B S hS F
      (fun i : Σ V : SmallEtale B S hS F, {g : V ⟶ A // T.arrows g} ↦ i.1) (fun i ↦ i.2.1) ?_)⟩
  · obtain ⟨R, hR, hRT⟩ := (SmallEtale.mem_topology_iff B S hS F).1 hT
    obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S hS F).1 hR
    have h := hE.2
    rw [IsEtaleCovering, PreZeroHypercover.presieve₀_map, PreZeroHypercover.presieve₀,
      Presieve.map_ofArrows] at h
    obtain ⟨i, hi⟩ := (ofArrows_mem_etalePrecoverage_iff.1 h).1 x
    exact ⟨E.X i, E.f i, hRT _ _ (Presieve.ofArrows.mk i), hi⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro V g ⟨i⟩
    exact i.2.2
  · refine ofArrows_mem_etalePrecoverage_iff.2
      ⟨fun x ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS F i.2.1⟩
    obtain ⟨V, g, hg, hx⟩ := hT x
    exact ⟨⟨V, ⟨g, hg⟩⟩, hx⟩

end AlgebraicGeometry.Space

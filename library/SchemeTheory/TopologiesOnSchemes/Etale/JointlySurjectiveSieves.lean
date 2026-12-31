/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/JointlySurjectiveSieves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# Covering sieves of the small étale site

A sieve on an object of the small étale site of a scheme is covering exactly if its members are
jointly surjective on points.

## Main results

* `AlgebraicGeometry.SmallEtale.generate_ofArrows_mem_topology_of_jointlySurjective`: a jointly
  surjective family generates a covering sieve.
* `AlgebraicGeometry.SmallEtale.exists_mem_arrows_mem_range`: covering sieves are jointly
  surjective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A jointly surjective family in the small étale site generates a covering sieve. -/
theorem generate_ofArrows_mem_topology_of_jointlySurjective
    {V : SmallEtale B S hS} {ι : Type*}
    (W : ι → SmallEtale B S hS) (g : ∀ i, W i ⟶ V)
    (h : ∀ x : V.obj.left.1, ∃ i, x ∈ Set.range (B.inclusion.map (g i).hom.left)) :
    Sieve.generate (Presieve.ofArrows W g) ∈ SmallEtale.topology B S hS V :=
  mem_topology_of_jointlySurjective fun x ↦
    (h x).elim fun i hi ↦ ⟨W i, g i, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i), hi⟩

/-- Every point of `V` is in the image of a member of a given covering sieve on `V`. -/
theorem exists_mem_arrows_mem_range
    {V : SmallEtale B S hS} {R : Sieve V} (hR : R ∈ SmallEtale.topology B S hS V)
    (x : (SmallEtale.toScheme B S hS).obj V) :
    ∃ (W : SmallEtale B S hS) (g : W ⟶ V), R g ∧
      x ∈ Set.range ((SmallEtale.toScheme B S hS).map g) := by
  obtain ⟨Rp, hRp, hle⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hR
  obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S hS).mp hRp
  have hcov : (E.map (SmallEtale.toScheme B S hS)).presieve₀ ∈
      Scheme.etalePrecoverage ((SmallEtale.toScheme B S hS).obj V) := hE.1
  obtain ⟨i, hi⟩ :=
    ((Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).mp hcov).1 x
  exact ⟨E.X i, E.f i, hle _ _ (Presieve.ofArrows.mk i), hi⟩

end AlgebraicGeometry.SmallEtale

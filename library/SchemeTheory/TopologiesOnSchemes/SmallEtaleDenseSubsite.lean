/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleDenseSubsite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Preliminaries.SetTheory.FiniteType
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# The small étale site is a dense subsite of the site of all étale schemes

Let `S` be a scheme in a big étale site. The small étale site of `S` consists of étale schemes over
`S` below a cardinal, with coverings whose index types are bounded; Mathlib's small étale site has
neither bound. The categories of sheaves on the two sites are equivalent.

## Main results

* `AlgebraicGeometry.SmallEtale.isCoverDense_toEtaleSite`: every étale scheme over `S` has a
  covering by objects of the small étale site.
* `AlgebraicGeometry.SmallEtale.topology_eq_restrictedTopology`: the topology is the restriction of
  the topology of Mathlib's site.
* `AlgebraicGeometry.SmallEtale.isDenseSubsite_toEtaleSite`: the small étale site is a dense
  subsite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v' u' u

namespace AlgebraicGeometry

namespace SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every point of an étale scheme over `S` is in the image of an object of the small étale site. -/
theorem exists_obj_mem_range (T : S.Etale) (t : T.left) :
    ∃ (V : SmallEtale B S hS) (g : (toEtaleSite B S hS).obj V ⟶ T),
      t ∈ Set.range g.left := by
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := t) (U := ⊤) (by simp)
  have hjf : Etale (j ≫ T.hom) := inferInstance
  have hR : B.Contains (Spec R) :=
    (Scheme.size_le_of_locallyOfFiniteType (j ≫ T.hom)).trans_lt hS
  exact ⟨⟨CategoryTheory.Over.mk
      (ObjectProperty.homMk (j ≫ T.hom) : B.obj (Spec R) hR ⟶ B.obj S hS), hjf⟩,
    MorphismProperty.Over.homMk j rfl (by trivial), hj⟩

/-- Every étale scheme over `S` has a covering by objects of the small étale site. -/
instance isCoverDense_toEtaleSite :
    (toEtaleSite B S hS).IsCoverDense S.smallEtaleTopology where
  is_cover T := by
    choose V g hg using exists_obj_mem_range B S hS T
    refine S.smallEtaleTopology.superset_covering ?_
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).2
        (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hg x⟩))
    rw [Sieve.generate_le_iff]
    rintro W f ⟨t⟩
    exact Presieve.in_coverByImage _ (g t)

/-- A covering sieve of the small étale site generates a covering sieve of Mathlib's site. -/
theorem topology_le_restrictedTopology :
    topology B S hS ≤ (toEtaleSite B S hS).restrictedTopology S.smallEtaleTopology := by
  rw [CategoryTheory.Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X R hR
  obtain ⟨E, rfl, hE⟩ := hR
  rw [GrothendieckTopology.mem_toPrecoverage_iff]
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  rw [← PreZeroHypercover.sieve₀_map]
  refine (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_)
  exact ((Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1
    (BigEtaleSite.IsCovering.etale hE)).1 x

/-- The members of a covering sieve of Mathlib's small étale site are jointly surjective. -/
@[sga "4 VII 1.2" "Direction"]
private theorem exists_mem_range_of_mem_smallEtaleTopology {U : S.Etale} (T : Sieve U)
    (hT : T ∈ S.smallEtaleTopology U) (t : U.left) :
    ∃ (W : S.Etale) (f : W ⟶ U), T f ∧ t ∈ Set.range f.left := by
  obtain ⟨ι, Z, g, rfl⟩ := T.exists_eq_ofArrows
  obtain ⟨i, ha⟩ := Set.mem_iUnion.1
    (((Scheme.ofArrows_mem_smallEtaleTopology_iff g).1 hT) ▸ Set.mem_univ t)
  exact ⟨Z i, g i, Sieve.ofArrows_mk _ _ i, ha⟩

/-- A sieve of the small étale site is covering if it generates a covering sieve of Mathlib's
site. -/
theorem restrictedTopology_le_topology :
    (toEtaleSite B S hS).restrictedTopology S.smallEtaleTopology ≤ topology B S hS := by
  intro X R hR
  rw [Functor.mem_restrictedTopology_iff] at hR
  refine mem_topology_of_jointlySurjective fun t ↦ ?_
  obtain ⟨W, a, ha, w, hw⟩ := exists_mem_range_of_mem_smallEtaleTopology S
    (R.functorPushforward (toEtaleSite B S hS)) hR t
  obtain ⟨Y, g, k, hg, hfac⟩ := ha
  exact ⟨Y, g, hg, k.left w, (congrArg (fun φ ↦ φ.left w) hfac).symm.trans hw⟩

/-- The topology of the small étale site is the restriction of that of Mathlib's site. -/
theorem topology_eq_restrictedTopology :
    topology B S hS = (toEtaleSite B S hS).restrictedTopology S.smallEtaleTopology :=
  le_antisymm (topology_le_restrictedTopology B S hS) (restrictedTopology_le_topology B S hS)

/-- The small étale site is a dense subsite of Mathlib's site. -/
instance isDenseSubsite_toEtaleSite :
    (toEtaleSite B S hS).IsDenseSubsite (topology B S hS) S.smallEtaleTopology := by
  rw [topology_eq_restrictedTopology]
  infer_instance

/-- The functor to Mathlib's small étale site is continuous. -/
theorem isContinuous_toEtaleSite :
    (toEtaleSite B S hS).IsContinuous (topology B S hS) S.smallEtaleTopology :=
  inferInstance

end SmallEtale

end AlgebraicGeometry

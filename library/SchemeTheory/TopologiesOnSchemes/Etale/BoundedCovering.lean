/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/BoundedCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites

/-!
# Jointly surjective families in the small étale site

The coverings of a big étale site are étale coverings whose index type is bounded by a cardinal. On
covering sieves the bound has no effect.

## Main results

* `AlgebraicGeometry.SmallEtale.etale_toScheme_map`: the morphisms of the small étale site are
  étale.
* `AlgebraicGeometry.SmallEtale.exists_isCovering_le`: every jointly surjective family contains the
  members of a covering of the site.
* `AlgebraicGeometry.SmallEtale.mem_topology_of_jointlySurjective`: a jointly surjective sieve is a
  covering sieve.
-/

@[expose] public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry

variable {B : BigEtaleSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace SmallEtale

/-- The functor from the small étale site to the big étale site that forgets the morphism to `S`.
It is an abbreviation, so that the instances on composites apply. -/
abbrev toBigScheme (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    SmallEtale B S hS ⥤ B.Scheme :=
  inclusion B S hS ⋙ CategoryTheory.Over.forget (B.obj S hS)

/-- The morphisms of the small étale site are étale. -/
instance etale_toScheme_map {X Y : SmallEtale B S hS} (g : X ⟶ Y) :
    Etale ((toScheme B S hS).map g) := by
  have hw : (toScheme B S hS).map g ≫ B.inclusion.map Y.obj.hom =
      B.inclusion.map X.obj.hom :=
    (B.inclusion.map_comp _ _).symm.trans
      (congrArg B.inclusion.map (CategoryTheory.Over.w ((inclusion B S hS).map g)))
  have : Etale ((toScheme B S hS).map g ≫ B.inclusion.map Y.obj.hom) := by
    rw [hw]; infer_instance
  exact Etale.of_comp ((toScheme B S hS).map g) (B.inclusion.map Y.obj.hom)

/-- A jointly surjective family in the small étale site is an étale covering. -/
theorem isEtaleCovering_map_toBigScheme {X : SmallEtale B S hS}
    (E : PreZeroHypercover.{u + 1} X)
    (hE : ∀ x : (toScheme B S hS).obj X, ∃ i, x ∈ Set.range ((toScheme B S hS).map (E.f i))) :
    IsEtaleCovering ⟨(toBigScheme B S hS).obj X, E.map (toBigScheme B S hS)⟩ :=
  (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2
    ⟨hE, fun i ↦ etale_toScheme_map (E.f i)⟩

/-- For every jointly surjective family in the small étale site there is a covering of the site
whose members are members of the family. -/
theorem exists_isCovering_le {X : SmallEtale B S hS} (E : PreZeroHypercover.{u + 1} X)
    (hE : ∀ x : (toScheme B S hS).obj X, ∃ i, x ∈ Set.range ((toScheme B S hS).map (E.f i))) :
    ∃ E' : PreZeroHypercover.{u + 1} X, IsCovering B S hS ⟨X, E'⟩ ∧
      E'.presieve₀ ≤ E.presieve₀ := by
  obtain ⟨⟨V, F⟩, hF, hV, hce⟩ := B.exists_covering_rep
    ⟨(toBigScheme B S hS).obj X, E.map (toBigScheme B S hS)⟩
    (isEtaleCovering_map_toBigScheme E hE)
  dsimp only at hV hce
  subst hV
  obtain ⟨β, hX, hf⟩ := hce.2
  refine ⟨⟨F.I₀, fun j ↦ E.X (β j), fun j ↦ E.f (β j)⟩, ⟨?_, hF.2⟩, fun _ _ ⟨j⟩ ↦ ⟨β j⟩⟩
  refine (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2 ⟨fun x ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := ((Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 hF.1).1 x
    have hrange : Set.range (B.inclusion.map (F.f j)) ⊆
        Set.range ((toScheme B S hS).map (E.f (β j))) := by
      rw [hf j, B.inclusion.map_comp]
      rintro _ ⟨y, rfl⟩
      exact ⟨(B.inclusion.map (eqToHom (hX j))).base y, rfl⟩
    exact ⟨j, hrange hj⟩
  · exact inferInstanceAs (Etale ((toScheme B S hS).map (E.f (β j))))

/-- A sieve in the small étale site is covering if its members are jointly surjective. -/
theorem mem_topology_of_jointlySurjective {X : SmallEtale B S hS} {R : Sieve X}
    (hR : ∀ x : (toScheme B S hS).obj X, ∃ (Y : SmallEtale B S hS) (g : Y ⟶ X), R g ∧
      x ∈ Set.range ((toScheme B S hS).map g)) :
    R ∈ topology B S hS X := by
  choose Y g hg hx using hR
  obtain ⟨E', hE', hle⟩ := exists_isCovering_le
    (X := X) ⟨ULift.{u + 1} ((toScheme B S hS).obj X), fun i ↦ Y i.down, fun i ↦ g i.down⟩
    fun x ↦ ⟨ULift.up x, hx x⟩
  refine topology B S hS |>.superset_covering ?_
    (CategoryTheory.Precoverage.generate_mem_toGrothendieck ⟨E', rfl, hE'⟩)
  rw [Sieve.generate_le_iff]
  intro Z f hf
  obtain ⟨i⟩ := hle _ f hf
  exact hg i.down

end SmallEtale

end AlgebraicGeometry

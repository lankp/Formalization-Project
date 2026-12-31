/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/ZariskiPrecoverage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits

/-!
# The coverings of the big Zariski sites

The covering families of a big Zariski site, and of its slice over a scheme `S`, are the families
whose image in schemes is a Zariski covering. So the stability properties of Zariski coverings pass
to them.

## Main results

* `AlgebraicGeometry.BigZariskiSite.precoverage_eq_comap`,
  `AlgebraicGeometry.BigZariskiOver.precoverage_eq_comap`: the coverings as inverse images.
* `AlgebraicGeometry.BigZariskiOver.topology_eq_over`: the topology over `S` is that of the slice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A family in a big Zariski site is a covering exactly if its image in schemes is a Zariski
covering. -/
theorem BigZariskiSite.precoverage_eq_comap (B : BigZariskiSite.{u}) :
    B.precoverage = Scheme.zariskiPretopology.toPrecoverage.comap B.inclusion := by
  ext X R
  rw [Precoverage.mem_comap_iff]
  change (∃ E : PreZeroHypercover X, B.IsCovering ⟨X, E⟩ ∧ R = E.presieve₀) ↔ _
  constructor
  · rintro ⟨E, hE, hR⟩
    rw [hR, ← PreZeroHypercover.presieve₀_map]
    exact hE.1
  · intro hR
    let E : PreZeroHypercover.{u + 1} X :=
      ⟨R.uncurry, fun i ↦ i.1.1, fun i ↦ i.1.2⟩
    have hE : E.presieve₀ = R := by
      funext Y g
      exact propext ⟨fun ⟨i⟩ ↦ i.2, fun hg ↦ Presieve.ofArrows.mk (⟨⟨Y, g⟩, hg⟩ : R.uncurry)⟩
    have hZ : IsZariskiCovering ⟨X, E⟩ := by
      change (E.map B.inclusion).presieve₀ ∈ Scheme.zariskiPretopology _
      rw [PreZeroHypercover.presieve₀_map, hE]
      exact hR
    obtain ⟨E', hE', hXE, hcomb⟩ := B.covering_representative ⟨X, E⟩ hZ
    cases hXE
    exact ⟨E'.2, hE', hE.symm.trans
      (PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hcomb)⟩

/-- A family over `S` is a covering in the big Zariski site over `S` exactly if it is one in the big
Zariski site. -/
theorem BigZariskiOver.precoverage_eq_comap
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    BigZariskiOver.precoverage B S.obj S.property =
      B.precoverage.comap (Over.forget (⟨S.obj, S.property⟩ : B.Schemes)) := by
  ext U R
  rw [BigZariskiOver.mem_precoverage_iff, Precoverage.mem_comap_iff]
  constructor
  · rintro ⟨E, hR, hE⟩
    refine ⟨E.map (Over.forget (⟨S.obj, S.property⟩ : B.Schemes)), hE, ?_⟩
    rw [hR, ← PreZeroHypercover.presieve₀_map]
  · rintro ⟨E, hE, hR⟩
    let E' : PreZeroHypercover.{u + 1} U :=
      ⟨E.I₀, fun i ↦ Over.mk (E.f i ≫ U.hom),
        fun i ↦ Over.homMk (E.f i) (by simp)⟩
    have hmap : E'.map (Over.forget (⟨S.obj, S.property⟩ : B.Schemes)) = E := by
      cases E
      rfl
    have hpresieve : R.map (Over.forget (⟨S.obj, S.property⟩ : B.Schemes)) =
        E'.presieve₀.map (Over.forget (⟨S.obj, S.property⟩ : B.Schemes)) := by
      rw [hR, ← hmap, ← PreZeroHypercover.presieve₀_map]
    have hR' : R = E'.presieve₀ := (Presieve.overEquiv U).injective hpresieve
    refine ⟨E', hR', ?_⟩
    change B.IsCovering
      ⟨(Over.forget (⟨S.obj, S.property⟩ : B.Schemes)).obj U,
        (E'.map (Over.forget (⟨S.obj, S.property⟩ : B.Schemes)))⟩
    simpa [BigZariskiOver.IsCovering, hmap] using hE

/-- An isomorphism is a covering in a big Zariski site. -/
instance BigZariskiSite.precoverage_hasIsos (B : BigZariskiSite.{u}) :
    B.precoverage.HasIsos where
  mem_coverings_of_isIso g _ := ⟨.singleton g, B.coverings_isSite.1 g, by simp⟩

/-- Zariski coverings of schemes are stable under composition. -/
lemma Scheme.zariskiPrecoverage_isStableUnderComposition :
    (Scheme.zariskiPrecoverage : Precoverage Scheme.{u}).IsStableUnderComposition := by
  infer_instance

/-- Zariski coverings of schemes are stable under base change. -/
lemma Scheme.zariskiPrecoverage_isStableUnderBaseChange :
    (Scheme.zariskiPrecoverage : Precoverage Scheme.{u}).IsStableUnderBaseChange := by
  infer_instance

/-- Coverings in a big Zariski site are stable under base change. -/
instance BigZariskiSite.precoverage_isStableUnderBaseChange
    (B : BigZariskiSite.{u}) : B.precoverage.IsStableUnderBaseChange := by
  have : Scheme.zariskiPretopology.toPrecoverage.IsStableUnderBaseChange :=
    Scheme.zariskiPrecoverage_isStableUnderBaseChange.{u}
  rw [BigZariskiSite.precoverage_eq_comap B]
  infer_instance

/-- Coverings in a big Zariski site are stable under composition. -/
instance BigZariskiSite.precoverage_isStableUnderComposition
    (B : BigZariskiSite.{u}) : B.precoverage.IsStableUnderComposition := by
  have : Scheme.zariskiPretopology.toPrecoverage.IsStableUnderComposition :=
    Scheme.zariskiPrecoverage_isStableUnderComposition.{u}
  rw [BigZariskiSite.precoverage_eq_comap B]
  infer_instance

/-- An isomorphism is a covering in the big Zariski site over `S`. -/
instance BigZariskiOver.precoverage_hasIsos
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    (BigZariskiOver.precoverage B S.obj S.property).HasIsos := by
  rw [BigZariskiOver.precoverage_eq_comap B S]
  infer_instance

/-- Coverings of the big Zariski site over `S` are stable under base change. -/
instance BigZariskiOver.precoverage_isStableUnderBaseChange
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    (BigZariskiOver.precoverage B S.obj S.property).IsStableUnderBaseChange := by
  rw [BigZariskiOver.precoverage_eq_comap B S]
  infer_instance

/-- Coverings of the big Zariski site over `S` are stable under composition. -/
instance BigZariskiOver.precoverage_isStableUnderComposition
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    (BigZariskiOver.precoverage B S.obj S.property).IsStableUnderComposition := by
  have : Scheme.zariskiPretopology.toPrecoverage.IsStableUnderComposition :=
    Scheme.zariskiPrecoverage_isStableUnderComposition.{u}
  rw [BigZariskiOver.precoverage_eq_comap B S, BigZariskiSite.precoverage_eq_comap B,
    ← Precoverage.comap_comp]
  infer_instance

/-- The topology of the big Zariski site over `S` is that of the slice of the big Zariski site. -/
theorem BigZariskiOver.topology_eq_over (B : BigZariskiSite.{u}) (S : B.Schemes) :
    BigZariskiOver.topology B S.obj S.property = B.grothendieckTopology.over S := by
  rw [BigZariskiOver.topology, BigZariskiOver.precoverage_eq_comap B S,
    ← CategoryTheory.over_toGrothendieck_eq_toGrothendieck_comap_forget]
  rfl

end AlgebraicGeometry

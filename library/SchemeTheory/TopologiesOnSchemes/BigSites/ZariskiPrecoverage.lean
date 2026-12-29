/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/ZariskiPrecoverage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits

/-!
# The Zariski covering families as a comap of the Zariski pretopology

The distinguished covering families of a big Zariski site, of its slice over a scheme `S`, and
of the small Zariski site of `S` are in each case exactly the families whose image in schemes
is a Zariski covering. Each of those precoverages is therefore the preimage — the `comap` — of
Mathlib's Zariski pretopology along the relevant functor, and the standard stability
properties of Zariski coverings transfer to them.

## Main results

* `AlgebraicGeometry.BigZariskiSite.precoverage_eq_comap`,
  `AlgebraicGeometry.BigZariskiOver.precoverage_eq_comap` and
  `AlgebraicGeometry.SmallZariski.precoverage_eq_comap` present the three precoverages as
  preimages.
* The `precoverage_hasIsos`, `precoverage_isStableUnderBaseChange` and
  `precoverage_isStableUnderComposition` instances record the resulting stability properties.
* `AlgebraicGeometry.BigZariskiOver.topology_eq_over` identifies the topology of the slice
  with the localization of the ambient topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The distinguished covering families of a big Zariski site are exactly those whose image in
schemes is a Zariski covering: the site's precoverage is the preimage of Mathlib's Zariski
pretopology along the inclusion. -/
public theorem BigZariskiSite.precoverage_eq_comap (B : BigZariskiSite.{u}) :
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
      ⟨R.uncurry, fun i => i.1.1, fun i => i.1.2⟩
    have hE : E.presieve₀ = R := by
      funext Y g
      exact propext ⟨fun ⟨i⟩ => i.2, fun hg => Presieve.ofArrows.mk (⟨⟨Y, g⟩, hg⟩ : R.uncurry)⟩
    have hZ : IsZariskiCovering ⟨X, E⟩ := by
      change (E.map B.inclusion).presieve₀ ∈ Scheme.zariskiPretopology _
      rw [PreZeroHypercover.presieve₀_map, hE]
      exact hR
    obtain ⟨E', hE', hXE, hcomb⟩ := B.covering_representative ⟨X, E⟩ hZ
    cases hXE
    exact ⟨E'.2, hE', hE.symm.trans
      (PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hcomb)⟩

/-- The precoverage of the big Zariski site over `S` is the preimage of the precoverage of the
ambient site along the forgetful functor of the slice. -/
public theorem BigZariskiOver.precoverage_eq_comap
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
      ⟨E.I₀, fun i => Over.mk (E.f i ≫ U.hom),
        fun i => Over.homMk (E.f i) (by simp)⟩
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

/-- A singleton isomorphism is a distinguished covering family of a big Zariski site. -/
public instance BigZariskiSite.precoverage_hasIsos (B : BigZariskiSite.{u}) :
    B.precoverage.HasIsos := by
  constructor
  intro U V g hg
  change ∃ E : PreZeroHypercover V, B.IsCovering ⟨V, E⟩ ∧
      Presieve.singleton g = E.presieve₀
  refine ⟨PreZeroHypercover.singleton g, B.coverings_isSite.1 g, ?_⟩
  simp

/-- Zariski coverings of schemes are stable under composition. -/
public lemma Scheme.zariskiPrecoverage_isStableUnderComposition :
    (Scheme.zariskiPrecoverage : Precoverage Scheme.{u}).IsStableUnderComposition := by
  let : MorphismProperty.IsStableUnderComposition
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (@IsOpenImmersion : MorphismProperty Scheme.{u})).toIsStableUnderComposition
  unfold Scheme.zariskiPrecoverage Scheme.precoverage
  infer_instance

/-- Zariski coverings of schemes are stable under base change. -/
public lemma Scheme.zariskiPrecoverage_isStableUnderBaseChange :
    (Scheme.zariskiPrecoverage : Precoverage Scheme.{u}).IsStableUnderBaseChange := by
  let : Scheme.IsJointlySurjectivePreserving
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) :=
    Scheme.isJointlySurjectivePreserving _
  let : MorphismProperty.IsStableUnderBaseChange
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) := inferInstance
  unfold Scheme.zariskiPrecoverage Scheme.precoverage
  infer_instance

/-- The distinguished covering families of a big Zariski site are stable under base change. -/
public instance BigZariskiSite.precoverage_isStableUnderBaseChange
    (B : BigZariskiSite.{u}) : B.precoverage.IsStableUnderBaseChange := by
  let : Scheme.zariskiPretopology.toPrecoverage.IsStableUnderBaseChange :=
    Scheme.zariskiPrecoverage_isStableUnderBaseChange.{u}
  let : PreservesLimitsOfShape WalkingCospan B.inclusion :=
    preservesPullbacks_bigZariskiSiteInclusion B
  rw [BigZariskiSite.precoverage_eq_comap B]
  infer_instance

/-- The distinguished covering families of a big Zariski site are stable under composition. -/
public instance BigZariskiSite.precoverage_isStableUnderComposition
    (B : BigZariskiSite.{u}) : B.precoverage.IsStableUnderComposition := by
  let : MorphismProperty.IsStableUnderComposition
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (@IsOpenImmersion : MorphismProperty Scheme.{u})).toIsStableUnderComposition
  let : Scheme.zariskiPretopology.toPrecoverage.IsStableUnderComposition :=
    Scheme.zariskiPrecoverage_isStableUnderComposition.{u}
  rw [BigZariskiSite.precoverage_eq_comap B]
  infer_instance

/-- A singleton isomorphism covers in the big Zariski site over `S`. -/
public instance BigZariskiOver.precoverage_hasIsos
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    (BigZariskiOver.precoverage B S.obj S.property).HasIsos := by
  rw [BigZariskiOver.precoverage_eq_comap B S]
  infer_instance

/-- Coverings of the big Zariski site over `S` are stable under base change. -/
public instance BigZariskiOver.precoverage_isStableUnderBaseChange
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    (BigZariskiOver.precoverage B S.obj S.property).IsStableUnderBaseChange := by
  let : B.precoverage.IsStableUnderBaseChange :=
    BigZariskiSite.precoverage_isStableUnderBaseChange B
  rw [BigZariskiOver.precoverage_eq_comap B S]
  infer_instance

/-- Coverings of the big Zariski site over `S` are stable under composition. -/
public instance BigZariskiOver.precoverage_isStableUnderComposition
    (B : BigZariskiSite.{u}) (S : B.Schemes) :
    (BigZariskiOver.precoverage B S.obj S.property).IsStableUnderComposition := by
  let : B.precoverage.IsStableUnderComposition :=
    BigZariskiSite.precoverage_isStableUnderComposition B
  let : Scheme.zariskiPretopology.toPrecoverage.IsStableUnderComposition :=
    Scheme.zariskiPrecoverage_isStableUnderComposition.{u}
  rw [BigZariskiOver.precoverage_eq_comap B S, BigZariskiSite.precoverage_eq_comap B,
    ← Precoverage.comap_comp]
  infer_instance

/-- The topology of the big Zariski site over `S` is the localization at `S` of the topology
of the ambient big Zariski site. -/
public theorem BigZariskiOver.topology_eq_over (B : BigZariskiSite.{u}) (S : B.Schemes) :
    BigZariskiOver.topology B S.obj S.property = B.grothendieckTopology.over S := by
  rw [BigZariskiOver.topology, BigZariskiOver.precoverage_eq_comap B S,
    ← CategoryTheory.over_toGrothendieck_eq_toGrothendieck_comap_forget]
  rfl

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/Precoverage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits

/-!
# The coverings of the étale sites

The covering families of a big étale site, of its slice over a scheme and of the small étale site
are the families whose image in schemes is an étale covering. So the stability properties of étale
coverings pass to them.

## Main results

* `AlgebraicGeometry.bigEtalePrecoverage_eq_comap`,
  `AlgebraicGeometry.bigEtaleOver_precoverage_eq_comap`,
  `AlgebraicGeometry.smallEtale_precoverage_eq_comap`: the coverings as inverse images.
* `AlgebraicGeometry.bigEtaleOver_topology_eq`: the topology over `S` is that of the slice.

## References

* [Stacks Project, Tag 021H](https://stacks.math.columbia.edu/tag/021H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A family in a big étale site is a covering exactly if its image in schemes is an étale
covering. -/
theorem bigEtalePrecoverage_eq_comap
    (B : BigEtaleSite.{u}) :
    B.precoverage = Scheme.etalePrecoverage.comap B.inclusion := by
  ext X R
  rw [BigEtaleSite.mem_precoverage_iff, Precoverage.mem_comap_iff]
  refine ⟨fun ⟨E, hR, hE⟩ ↦ hR ▸ E.presieve₀_map (F := B.inclusion) ▸ hE.1, fun hR ↦ ?_⟩
  let E := R.preZeroHypercover
  have hE : E.presieve₀ = R := R.presieve₀_preZeroHypercover
  have hEt : IsEtaleCovering ⟨X, E⟩ := by
    change (E.map B.inclusion).presieve₀ ∈ _
    rw [PreZeroHypercover.presieve₀_map, hE]
    exact hR
  obtain ⟨V, hV, hXV, hcomb⟩ := B.exists_covering_rep ⟨X, E⟩ hEt
  cases hXV
  exact ⟨V.2, hE.symm.trans
    (PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hcomb), hV⟩

/-- Two presieves with the same image under `F` are equal if `F` is injective on morphisms to
`X`. -/
private theorem presieve_eq_of_map_eq {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {X : C} {R Q : Presieve X}
    (key : ∀ {Y Z : C} (g : Y ⟶ X) (a : Z ⟶ X) (P : Presieve X), P a →
      ∀ hZ : F.obj Z = F.obj Y, F.map a = eqToHom hZ ≫ F.map g → P g)
    (h : R.map F = Q.map F) : R = Q := by
  have this (P Q : Presieve X) (hmap : P.map F = Q.map F) {Y : C} (g : Y ⟶ X) (hp : P g) : Q g := by
    obtain ⟨Z, hZ, a, ha, hfac⟩ := Presieve.map_iff.1 (hmap ▸ Presieve.map_map hp)
    exact key g a Q ha hZ hfac
  funext Y g
  exact propext ⟨this R Q h g, this Q R h.symm g⟩

/-- A presieve on an object of a slice category is determined by its image under the forgetful
functor. -/
theorem overForget_presieve_map_injective {C : Type*} [Category C]
    {X : C} {U : Over X} {R Q : Presieve U}
    (h : R.map (Over.forget X) = Q.map (Over.forget X)) : R = Q := by
  refine presieve_eq_of_map_eq (fun {V W} g a P ha hW hfac ↦ ?_) h
  change a.left = eqToHom hW ≫ g.left at hfac
  have hWV : W = V := CostructuredArrow.obj_ext W V hW <| by
    simpa only [Functor.id_map, ← Over.w g, Category.assoc, ← Over.w a]
      using congrArg (· ≫ U.hom) hfac.symm
  cases hWV
  have hag : a = g := Over.OverMorphism.ext (by simpa using hfac)
  simpa [hag] using ha

/-- A family over `S` is a covering in the big étale site over `S` exactly if it is one in the big
étale site. -/
theorem bigEtaleOver_precoverage_eq_comap
    (B : BigEtaleSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    BigEtaleOver.precoverage B S hS =
      B.precoverage.comap (Over.forget (B.obj S hS)) := by
  ext U R
  rw [BigEtaleOver.mem_precoverage_iff, Precoverage.mem_comap_iff,
    BigEtaleSite.mem_precoverage_iff]
  refine ⟨fun ⟨E, hR, hE⟩ ↦
    ⟨E.map (Over.forget (B.obj S hS)), hR ▸ (E.presieve₀_map (F := Over.forget _)).symm, hE⟩,
    fun ⟨E, hR, hE⟩ ↦ ?_⟩
  let E' : PreZeroHypercover.{u + 1} U :=
    ⟨E.I₀, fun i ↦ Over.mk (E.f i ≫ U.hom),
      fun i ↦ Over.homMk (E.f i) (by simp)⟩
  have hE' : (E'.map (Over.forget (B.obj S hS))) = E := by
    cases E
    rfl
  have hmap : R.map (Over.forget (B.obj S hS)) = E'.presieve₀.map
      (Over.forget (B.obj S hS)) := by
    rw [hR, ← hE', ← PreZeroHypercover.presieve₀_map]
  exact ⟨E', overForget_presieve_map_injective hmap, by
    simpa [BigEtaleOver.IsCovering, hE'] using hE⟩

/-- An isomorphism is a covering in a big étale site. -/
instance bigEtalePrecoverage_hasIsos
    (B : BigEtaleSite.{u}) :
    B.precoverage.HasIsos where
  mem_coverings_of_isIso g _ := B.mem_precoverage_iff.2
    ⟨.singleton g, by simp, B.coverings_isSite.1 g⟩

/-- An isomorphism is a covering in the big étale site over `S`. -/
instance bigEtaleOver_precoverage_hasIsos
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (BigEtaleOver.precoverage B S hS).HasIsos := by
  rw [bigEtaleOver_precoverage_eq_comap B S hS]
  infer_instance

/-- Étale coverings of schemes are stable under base change. -/
instance etalePrecoverage_isStableUnderBaseChange :
    Scheme.etalePrecoverage.IsStableUnderBaseChange where
  mem_coverings_of_isPullback f hf _ g _ p₁ p₂ h :=
    ⟨Precoverage.mem_coverings_of_isPullback f hf.1 g p₁ p₂ h, fun _ _ ⟨i⟩ ↦
      MorphismProperty.of_isPullback (h i).flip (hf.2 ⟨i⟩)⟩

/-- Coverings in a big étale site are stable under base change. -/
instance bigEtalePrecoverage_stableUnderBaseChange
    (B : BigEtaleSite.{u}) :
    B.precoverage.IsStableUnderBaseChange := by
  rw [bigEtalePrecoverage_eq_comap B]
  infer_instance

/-- Coverings in the big étale site over `S` are stable under base change. -/
instance bigEtaleOver_precoverage_stableUnderBaseChange
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (BigEtaleOver.precoverage B S hS).IsStableUnderBaseChange := by
  rw [bigEtaleOver_precoverage_eq_comap B S hS]
  infer_instance

/-- Étale coverings of schemes are stable under composition. -/
private theorem etalePrecoverage_isStableUnderComposition :
    Scheme.etalePrecoverage.IsStableUnderComposition where
  comp_mem_coverings f hf _ _ g hg := by
    have : MorphismProperty.IsStableUnderComposition @Etale :=
      (inferInstance : MorphismProperty.IsMultiplicative @Etale).toIsStableUnderComposition
    have hf' := (Scheme.ofArrows_mem_precoverage_iff (@Etale)).mp hf
    have hg' i := (Scheme.ofArrows_mem_precoverage_iff (@Etale)).mp (hg i)
    refine (Scheme.ofArrows_mem_precoverage_iff (@Etale)).mpr ⟨fun z ↦ ?_, fun ⟨i, j⟩ ↦
      MorphismProperty.comp_mem @Etale (g i j) (f i) ((hg' i).2 j) (hf'.2 i)⟩
    obtain ⟨i, y, rfl⟩ := hf'.1 z
    obtain ⟨j, x, rfl⟩ := (hg' i).1 y
    exact ⟨⟨i, j⟩, x, rfl⟩

/-- Coverings in the big étale site over `S` are stable under composition. -/
instance bigEtaleOver_precoverage_stableUnderComposition
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (BigEtaleOver.precoverage B S hS).IsStableUnderComposition := by
  have := etalePrecoverage_isStableUnderComposition.{u}
  rw [bigEtaleOver_precoverage_eq_comap B S hS, bigEtalePrecoverage_eq_comap B,
    ← Precoverage.comap_comp]
  infer_instance

/-- The topology of the big étale site over `S` is that of the slice of the big étale site. -/
theorem bigEtaleOver_topology_eq (B : BigEtaleSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    BigEtaleOver.topology B S hS = B.topology.over (B.obj S hS) := by
  rw [BigEtaleOver.topology, bigEtaleOver_precoverage_eq_comap B S hS]
  exact (over_toGrothendieck_eq_toGrothendieck_comap_forget
    B.precoverage (B.obj S hS)).symm

/-- The slices of a big étale site have equalizers. -/
instance bigEtaleOver_hasEqualizers (B : BigEtaleSite.{u})
    (X : B.Scheme) : HasEqualizers (Over X) := by
  have : HasBinaryProducts (Over X) := Over.ConstructProducts.over_binaryProduct_of_pullback
  exact hasEqualizers_of_hasPullbacks_and_binary_products

/-- A presieve on an object of the small étale site is determined by its image in the big étale
site. -/
theorem smallEtale_presieve_map_injective
    {B : BigEtaleSite.{u}} {T : Scheme.{u}}
    {hT : B.Contains T} {X : SmallEtale B T hT} {R Q : Presieve X}
    (h : R.map (SmallEtale.inclusion B T hT) =
      Q.map (SmallEtale.inclusion B T hT)) : R = Q := by
  refine presieve_eq_of_map_eq (fun {Y Z} g a P ha hZ hfac ↦ ?_) h
  have hZY : Z = Y := by
    cases Z
    cases Y
    cases hZ
    rfl
  cases hZY
  have hfac' : a = g := (SmallEtale.inclusion B T hT).map_injective (by simpa using hfac)
  simpa [hfac'] using ha

private theorem smallEtale_precoverage_eq_comap_aux {B : BigEtaleSite} {T : B.Scheme}
    {X : SmallEtale B T.obj T.property}
    {E : PreZeroHypercover ((SmallEtale.inclusion B T.obj T.property).obj X)}
    (hcover : (PreZeroHypercover.map (BigEtaleOver.toScheme B T.obj T.property) E).presieve₀ ∈
        Scheme.jointlySurjectivePrecoverage.coverings
          ((BigEtaleOver.toScheme B T.obj T.property).obj
            ((SmallEtale.inclusion B T.obj T.property).obj X)) ∧
      (PreZeroHypercover.map (BigEtaleOver.toScheme B T.obj T.property) E).presieve₀ ∈
        (MorphismProperty.precoverage @Etale).coverings
          ((BigEtaleOver.toScheme B T.obj T.property).obj
            ((SmallEtale.inclusion B T.obj T.property).obj X))) {i : E.I₀} :
    Etale (B.inclusion.map (Over.hom (E.X i))) := by
  rw [← Over.w (E.f i), Functor.map_comp]
  have : Etale (B.inclusion.map (E.f i).left) :=
    MorphismProperty.ofArrows_mem_precoverage.mp hcover.2 i
  have : Etale (B.inclusion.map ((SmallEtale.inclusion B T.obj T.property).obj X).hom) :=
    X.property
  infer_instance

/-- A family in the small étale site of `T` is a covering exactly if it is one in the big étale site
over `T`. -/
theorem smallEtale_precoverage_eq_comap
    (B : BigEtaleSite.{u}) (T : B.Scheme) :
    SmallEtale.precoverage B T.obj T.property =
      (BigEtaleOver.precoverage B T.obj T.property).comap
        (SmallEtale.inclusion B T.obj T.property) := by
  ext X R
  rw [SmallEtale.mem_precoverage_iff, Precoverage.mem_comap_iff,
    BigEtaleOver.mem_precoverage_iff]
  refine ⟨fun ⟨E, hR, hE⟩ ↦ ⟨E.map (SmallEtale.inclusion B T.obj T.property),
    hR ▸ (E.presieve₀_map (F := SmallEtale.inclusion B T.obj T.property)).symm, hE⟩,
    fun ⟨E, hR, hE⟩ ↦ ?_⟩
  change B.IsCovering _ at hE
  have hcover := BigEtaleSite.IsCovering.etale hE
  change (E.map (BigEtaleOver.toScheme B T.obj T.property)).presieve₀ ∈
    Scheme.jointlySurjectivePrecoverage _ ∧
      (E.map (BigEtaleOver.toScheme B T.obj T.property)).presieve₀ ∈
        (MorphismProperty.precoverage @Etale) _ at hcover
  have hEtale (i : E.I₀) : Etale (B.inclusion.map (E.X i).hom) :=
    smallEtale_precoverage_eq_comap_aux hcover
  let E' : PreZeroHypercover.{u + 1} X :=
    ⟨E.I₀, fun i ↦ ⟨E.X i, hEtale i⟩, fun i ↦ ObjectProperty.homMk (E.f i)⟩
  have hmap : E'.map (SmallEtale.inclusion B T.obj T.property) = E := by
    cases E
    rfl
  have hpresieve :
      E'.presieve₀.map (SmallEtale.inclusion B T.obj T.property) = E.presieve₀ := by
    rw [← PreZeroHypercover.presieve₀_map, hmap]
  refine ⟨E', smallEtale_presieve_map_injective (hR.trans hpresieve.symm), ?_⟩
  change B.IsCovering
    ⟨(Over.forget (B.obj T.obj T.property)).obj X.obj,
      (E'.map (SmallEtale.inclusion B T.obj T.property)).map
        (Over.forget (B.obj T.obj T.property))⟩
  change B.IsCovering
    ⟨(Over.forget (B.obj T.obj T.property)).obj X.obj, E.map _⟩ at hE
  simpa [hmap] using hE

/-- An isomorphism is a covering in the small étale site. -/
instance smallEtale_precoverage_hasIsos (B : BigEtaleSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (SmallEtale.precoverage B S hS).HasIsos := by
  rw [smallEtale_precoverage_eq_comap B ⟨S, hS⟩]
  infer_instance

/-- Coverings in the small étale site are stable under base change. -/
instance smallEtale_precoverage_stableUnderBaseChange
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (SmallEtale.precoverage B S hS).IsStableUnderBaseChange := by
  rw [smallEtale_precoverage_eq_comap B ⟨S, hS⟩]
  infer_instance

/-- Coverings in the small étale site are stable under composition. -/
instance smallEtale_precoverage_stableUnderComposition
    (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (SmallEtale.precoverage B S hS).IsStableUnderComposition := by
  rw [smallEtale_precoverage_eq_comap B ⟨S, hS⟩]
  infer_instance

end AlgebraicGeometry

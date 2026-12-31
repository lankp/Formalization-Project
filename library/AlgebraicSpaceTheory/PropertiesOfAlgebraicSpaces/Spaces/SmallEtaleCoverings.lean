/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleComparison.lean
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleDenseSubsite.lean
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartEquivalence.lean
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkExactness.lean
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentEtaleChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the parts on coverings; shorter
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings

/-!
# Coverings of the small étale site

A sieve of the small étale site is a covering exactly when its morphisms are jointly surjective on
the points of the scheme of the chart.  The bound which the big fppf site puts on the index sets of
its coverings plays no role, since every étale covering has the same presieve as a chosen one.

## Main results

* `AlgebraicGeometry.Space.exists_chosen_etaleCovering`: every étale covering in the site of schemes
  is combinatorially equivalent to a chosen one.
* `AlgebraicGeometry.Space.SmallEtale.precoverage_eq_comap`: the small étale precoverage is the
  preimage of the étale precoverage of the site of schemes.
* `AlgebraicGeometry.Space.smallEtale_sieve_of_pointwise_covering`,
  `AlgebraicGeometry.Space.SmallEtale.exists_mem_range_of_mem_topology`: a sieve is a covering
  exactly when it is jointly surjective on points.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Étale coverings in the site of schemes -/

/-- An étale covering in the site of schemes is an fppf covering. -/
theorem isFppfCovering_schemeBelow_of_isEtaleCovering {B : BigFppfSite.{u}} {E : Covering B.Schemes}
    (hE : IsEtaleCovering E) : IsFppfCovering E := by
  rw [IsFppfCovering, Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map]
  exact Scheme.etalePrecoverage_le_fppfPrecoverage _ hE

/-- Every étale covering in the site of schemes of `B` is combinatorially equivalent to a chosen
étale covering. -/
theorem Space.exists_chosen_etaleCovering (B : BigFppfSite.{u}) (E : Covering B.Schemes)
    (hE : IsEtaleCovering E) :
    ∃ E' : Covering B.Schemes, B.etaleCovering E' ∧ Covering.CombEquiv E E' := by
  obtain ⟨E', hE', hEquiv⟩ :=
    B.fppf_has_representative E (isFppfCovering_schemeBelow_of_isEtaleCovering hE)
  refine ⟨E', ⟨hE', ?_⟩, hEquiv⟩
  obtain ⟨hbase, hComb⟩ := hEquiv
  obtain ⟨T, E₀⟩ := E
  obtain ⟨T', E₀'⟩ := E'
  obtain rfl : T = T' := hbase
  change IsEtaleCovering (⟨T, E₀'⟩ : Covering B.Schemes)
  change IsEtaleCovering (⟨T, E₀⟩ : Covering B.Schemes) at hE
  rw [IsEtaleCovering, PreZeroHypercover.presieve₀_map,
    ← PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hComb,
    ← PreZeroHypercover.presieve₀_map]
  exact hE

/-- Every étale covering of a scheme `T` in the site by schemes in the site is tautologically
equivalent to a chosen étale covering of `T`. -/
theorem Space.exists_etaleCovering_tautologicallyEquivalent
    (B : BigFppfSite.{u}) (T : B.Schemes)
    (U : PreZeroHypercover.{u + 1} (B.inclusion.obj T))
    (hU : U.presieve₀ ∈ Scheme.etalePrecoverage (B.inclusion.obj T))
    (hsize : ∀ i, B.Contains (U.X i)) :
    ∃ V : PreZeroHypercover.{u + 1} T,
      B.etaleCovering ⟨T, V⟩ ∧
        PreZeroHypercover.TautologicallyEquivalent U (V.map B.inclusion) := by
  let W : PreZeroHypercover.{u + 1} T :=
    { I₀ := U.I₀
      X i := B.obj (X := U.X i) (hsize i)
      f i := B.inclusion.preimage (show
        B.inclusion.obj (B.obj (X := U.X i) (hsize i)) ⟶ B.inclusion.obj T from U.f i) }
  have hmap : W.map B.inclusion = U :=
    PreZeroHypercover.ext (x := _) (y := _) rfl (by rfl)
      (heq_of_eq (funext fun i ↦ B.inclusion.map_preimage _))
  have hW : IsEtaleCovering (⟨T, W⟩ : Covering B.Schemes) := by
    change (W.map B.inclusion).presieve₀ ∈ Scheme.etalePrecoverage (B.inclusion.obj T)
    rwa [hmap]
  obtain ⟨⟨T', V⟩, hV, hbase, hcomb⟩ := Space.exists_chosen_etaleCovering B _ hW
  obtain rfl : T = T' := hbase
  refine ⟨V, hV, ?_⟩
  rw [← hmap]
  exact PreZeroHypercover.tautologicallyEquivalent_of_combinatoriallyEquivalent _ _
    (hcomb.map B.inclusion)

namespace BigFppfSite

variable (B : BigFppfSite.{u})

/-- The presieve of an étale covering in the site of schemes lies in the étale precoverage. -/
theorem presieve₀_mem_etalePrecoverage {X : B.Schemes} (E : PreZeroHypercover.{u + 1} X)
    (hE : IsEtaleCovering (⟨X, E⟩ : Covering B.Schemes)) :
    E.presieve₀ ∈ B.etalePrecoverage X := by
  obtain ⟨E', hE', hX, hcomb⟩ := Space.exists_chosen_etaleCovering B _ hE
  cases hX
  exact ⟨E'.2, PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hcomb, hE'⟩

/-- A surjective étale morphism in the site of schemes gives a presieve in the étale precoverage. -/
theorem singleton_mem_etalePrecoverage {X Y : B.Schemes} (g : Y ⟶ X)
    (hs : Surjective (B.inclusion.map g)) (he : Etale (B.inclusion.map g)) :
    Presieve.singleton g ∈ B.etalePrecoverage X := by
  rw [← PreZeroHypercover.presieve₀_singleton g]
  refine B.presieve₀_mem_etalePrecoverage _ ?_
  change ((PreZeroHypercover.singleton g).map B.inclusion).presieve₀ ∈
    Scheme.etalePrecoverage (B.inclusion.obj X)
  rw [PreZeroHypercover.presieve₀_map, PreZeroHypercover.presieve₀_singleton,
    Presieve.map_singleton]
  exact (Scheme.singleton_mem_precoverage_iff (@Etale.{u} : MorphismProperty Scheme.{u})
    (B.inclusion.map g)).2 ⟨hs.surj, he⟩

/-- The étale precoverage of the site of schemes is stable under base change. -/
instance etalePrecoverage_isStableUnderBaseChange :
    B.etalePrecoverage.IsStableUnderBaseChange := by
  constructor
  intro ι Z X f hR W g P p₁ p₂ h
  obtain ⟨E, hEq, hE⟩ := hR
  have hX : ((⟨ι, X, f⟩ : PreZeroHypercover.{u + 1} Z).map B.inclusion).presieve₀ ∈
      Scheme.etalePrecoverage (B.inclusion.obj Z) := by
    rw [PreZeroHypercover.presieve₀_map,
      show (⟨ι, X, f⟩ : PreZeroHypercover.{u + 1} Z).presieve₀ = E.presieve₀ from hEq,
      ← PreZeroHypercover.presieve₀_map]
    exact hE.2
  exact B.presieve₀_mem_etalePrecoverage ⟨ι, P, p₁⟩
    (Precoverage.mem_coverings_of_isPullback (fun i ↦ B.inclusion.map (f i)) hX
      (B.inclusion.map g) (P := fun i ↦ B.inclusion.obj (P i))
      (fun i ↦ B.inclusion.map (p₁ i)) (fun i ↦ B.inclusion.map (p₂ i))
      (fun i ↦ (h i).map B.inclusion))

end BigFppfSite

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### The small étale precoverage -/

/-- The morphism of schemes of a morphism of étale charts is étale. -/
theorem etale_toScheme_toOver_map {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    Etale ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f)) :=
  etale_of_comp_etale_chart B S hS V.property U.property (CostructuredArrow.w f.hom)

namespace SmallEtale

variable {B S hS F} in
/-- Two morphisms of étale charts with the same target and the same morphism of schemes have the
same source. -/
private theorem eq_of_toSchemes_map_eq {A V W : SmallEtale B S hS F} (a : W ⟶ A) (b : V ⟶ A)
    (hWV : (toSchemes B S hS F).obj W = (toSchemes B S hS F).obj V)
    (h : (toSchemes B S hS F).map a = eqToHom hWV ≫ (toSchemes B S hS F).map b) : W = V := by
  have hbase : a.hom.left.left = eqToHom hWV ≫ b.hom.left.left := h
  have hover : W.obj.left = V.obj.left := by
    refine CostructuredArrow.obj_ext W.obj.left V.obj.left hWV ?_
    change eqToHom hWV ≫ V.obj.left.hom = W.obj.left.hom
    rw [← Over.w b.hom.left, ← Over.w a.hom.left, hbase, Category.assoc]
  have hoverFac : a.hom.left = eqToHom hover ≫ b.hom.left :=
    CostructuredArrow.hom_ext _ _ (by simpa using hbase)
  refine ObjectProperty.FullSubcategory.ext (CostructuredArrow.obj_ext W.obj V.obj hover ?_)
  rw [← CostructuredArrow.w b.hom, ← CostructuredArrow.w a.hom, hoverFac, Functor.map_comp,
    Category.assoc]

/-- A presieve on an étale chart is determined by its image in the site of schemes. -/
theorem toSchemes_presieve_map_injective {A : SmallEtale B S hS F} {R Q : Presieve A}
    (h : R.map (toSchemes B S hS F) = Q.map (toSchemes B S hS F)) : R = Q := by
  have aux {R Q : Presieve A} (h : R.map (toSchemes B S hS F) = Q.map (toSchemes B S hS F))
      {V : SmallEtale B S hS F} (g : V ⟶ A) (hg : R g) : Q g := by
    have hm : R.map (toSchemes B S hS F) ((toSchemes B S hS F).map g) := Presieve.map_map hg
    rw [h, Presieve.map_iff] at hm
    obtain ⟨W, hW, a, ha, hfac⟩ := hm
    obtain rfl := eq_of_toSchemes_map_eq a g hW hfac
    obtain rfl : a = g := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (CostructuredArrow.hom_ext _ _ (by simpa using hfac)))
    exact ha
  funext V g
  exact propext ⟨aux h g, aux h.symm g⟩

/-- The small étale precoverage is the preimage of the étale precoverage of the site of schemes. -/
theorem precoverage_eq_comap :
    precoverage B S hS F = B.etalePrecoverage.comap (toSchemes B S hS F) := by
  ext A R
  rw [mem_precoverage_iff, Precoverage.mem_comap_iff]
  constructor
  · rintro ⟨E, rfl, hE⟩
    exact ⟨E.map (toSchemes B S hS F), (PreZeroHypercover.presieve₀_map _).symm, hE⟩
  · rintro ⟨G, hRG, hG⟩
    have hEtale (i : G.I₀) : Etale (B.inclusion.map (G.f i)) := by
      simpa [PreZeroHypercover.map, eqToHom_map] using
        ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale) (G.map B.inclusion)).mp hG.2).2 i
    let f (i : G.I₀) : Over.mk (G.f i ≫ A.obj.left.hom) ⟶ A.obj.left :=
      Over.homMk (G.f i) (by simp)
    let E : PreZeroHypercover.{u + 1} A :=
      { I₀ := G.I₀
        X i := ⟨CostructuredArrow.mk (yoneda.map (f i) ≫ A.obj.hom),
          etale_comp_of_scheme B S hS _ A.obj.hom (hEtale i) A.property⟩
        f i := ObjectProperty.homMk (CostructuredArrow.homMk (f i) rfl) }
    have hEmap : E.map (toSchemes B S hS F) = G := by
      obtain ⟨I₀, X, f⟩ := G
      rfl
    refine ⟨E, toSchemes_presieve_map_injective B S hS F ?_, ?_⟩
    · rw [hRG, ← hEmap, PreZeroHypercover.presieve₀_map]
    · change B.etaleCovering ⟨(toSchemes B S hS F).obj A, E.map (toSchemes B S hS F)⟩
      rw [hEmap]
      exact hG

/-- The small étale precoverage is stable under base change. -/
instance precoverage_isStableUnderBaseChange :
    (precoverage B S hS F).IsStableUnderBaseChange := by
  rw [precoverage_eq_comap]
  infer_instance

/-- The topology of a slice of the small étale site is generated by the preimage of the small étale
precoverage. -/
theorem over_topology_eq (X : SmallEtale B S hS F) :
    (topology B S hS F).over X = ((precoverage B S hS F).comap (Over.forget X)).toGrothendieck :=
  over_toGrothendieck_eq_toGrothendieck_comap_forget (precoverage B S hS F) X

end SmallEtale

/-! ### Coverings are the jointly surjective sieves -/

/-- A sieve on an étale chart is a covering if every point of the scheme of the chart is in the
image of one of its morphisms. -/
theorem smallEtale_sieve_of_pointwise_covering (U : SmallEtale B S hS F) (R : Sieve U)
    (hR : ∀ z : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U),
      ∃ (V : SmallEtale B S hS F) (g : V ⟶ U), R g ∧
        ∃ z' : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V),
          (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g) z' = z) :
    R ∈ SmallEtale.topology B S hS F U := by
  obtain ⟨E, hE⟩ := R.arrows.exists_eq_preZeroHypercover
  have h : R.arrows ∈ SmallEtale.precoverage B S hS F U := by
    rw [SmallEtale.precoverage_eq_comap, Precoverage.mem_comap_iff, hE,
      ← PreZeroHypercover.presieve₀_map]
    refine B.presieve₀_mem_etalePrecoverage _
      ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).2
        ⟨fun z ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS F (E.f i)⟩)
    obtain ⟨V, g, hg, hz⟩ := hR z
    obtain ⟨i⟩ := hE.le _ _ hg
    exact ⟨i, hz⟩
  simpa only [Sieve.generate_sieve] using Precoverage.generate_mem_toGrothendieck h

/-- Every point of the scheme of an étale chart is in the image of a morphism of a given covering
sieve. -/
theorem SmallEtale.exists_mem_range_of_mem_topology {U : SmallEtale B S hS F} {R : Sieve U}
    (hR : R ∈ SmallEtale.topology B S hS F U) :
    ∀ z : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U),
      ∃ (V : SmallEtale B S hS F) (g : V ⟶ U), R g ∧
        ∃ z' : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V),
          (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g) z' = z := by
  rw [SmallEtale.topology, Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of U P hP =>
      obtain ⟨E, rfl, hE⟩ := hP
      intro z
      obtain ⟨i, hz⟩ := ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).1 hE.2).1 z
      exact ⟨E.X i, E.f i, Sieve.le_generate _ _ _ ⟨i⟩, hz⟩
  | top U => exact fun z ↦ ⟨U, 𝟙 U, trivial, z, by simp⟩
  | pullback U R _ Y f ih =>
      intro z
      obtain ⟨V, g, hg, v, hv⟩ := ih ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map f) z)
      obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback
        (((IsPullback.of_hasPullback f g).map (SmallEtale.toSchemes B S hS F)).map B.inclusion)
        z v hv.symm
      refine ⟨pullback f g, pullback.fst f g, ?_, p, hp⟩
      rw [Sieve.pullback_apply, pullback.condition]
      exact R.downward_closed hg _
  | transitive U R T _ _ ihR ihT =>
      intro z
      obtain ⟨V, g, hg, v, rfl⟩ := ihR z
      obtain ⟨W, h, hh, w, rfl⟩ := ihT hg v
      exact ⟨W, h ≫ g, hh, w, by simp⟩

end Space

end AlgebraicGeometry

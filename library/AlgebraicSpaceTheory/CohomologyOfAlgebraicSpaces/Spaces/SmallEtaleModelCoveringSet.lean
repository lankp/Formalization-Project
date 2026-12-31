/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModelCoveringSet.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineHypercoverRefinement
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetFromCoversTop
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetTransport
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Homomorphisms from a module of finite presentation, and filtered colimits

Let `X` be a quasi-compact and quasi-separated algebraic space and `G` an `𝒪_X`-module of finite
presentation.  Then `Hom(G, −)` commutes with filtered colimits of `𝒪_X`-modules.  The proof
verifies, on a small model of the étale site, the conditions of [Stacks, Tag 0GMS] for the affine
charts: finitely many cover the space, coverings of an affine chart have finite affine refinements,
and the product of two affine charts is covered by an affine chart.

## Main definitions

* `SmallEtaleModel.affineObjects`: the affine charts in the model.

## Main results

* `SmallEtale.compactSpace_prod`: the product of two quasi-compact charts is quasi-compact.
* `SmallEtaleModel.exists_set_isLocallySurjective_and_isQuasiCompact_prod_self`: the condition on
  the model.
* `preservesColimitsOfShape_coyoneda_of_isFinitePresentation`: the statement on colimits.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H5, 03H6, 073B, 07U7, 0GMR, 0GMS, 0GN0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.GrothendieckTopology

universe a b v u

/-- A one-element family that covers the final object does so in every universe of indices. -/
theorem coversTop_punit {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U : C}
    (h : J.CoversTop fun _ : PUnit.{a + 1} ↦ U) :
    J.CoversTop fun _ : PUnit.{b + 1} ↦ U := by
  intro X
  refine J.superset_covering ?_ (h X)
  rintro V g hg
  obtain ⟨-, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg
  exact (Sieve.mem_ofObjects_iff _ g).2 ⟨PUnit.unit, ⟨b⟩⟩

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.PreZeroHypercover

universe u

/-- A finite family of morphisms to `U` whose sieve lies in that of `𝒰` is a pre-`0`-hypercover that
refines `𝒰`. -/
private theorem exists_hom_of_ofArrows_le {C : Type*}
    [Category* C] {U : C} (𝒰 : PreZeroHypercover.{u} U) {ι : Type} [Finite ι] (V : ι → C)
    (f : ∀ i, V i ⟶ U) (hle : Sieve.ofArrows V f ≤ 𝒰.sieve₀) :
    ∃ (𝒱 : PreZeroHypercover.{u} U) (_ : 𝒱.Hom 𝒰),
      𝒱.sieve₀ = Sieve.ofArrows V f ∧ Finite 𝒱.I₀ ∧ ∀ i, ∃ j, 𝒱.X i = V j := by
  have key : ∀ k : ι, ∃ (j : 𝒰.I₀) (h : V k ⟶ 𝒰.X j), h ≫ 𝒰.f j = f k := by
    intro k
    obtain ⟨_, g, _, ⟨j⟩, hfac⟩ := hle _ (Sieve.ofArrows_mk V f k)
    exact ⟨j, g, hfac⟩
  choose j h hw using key
  refine ⟨{ I₀ := ULift.{u} ι, X := fun i ↦ V i.down, f := fun i ↦ f i.down },
    { s₀ := fun i ↦ j i.down, h₀ := fun i ↦ h i.down, w₀ := fun i ↦ hw i.down },
    congrArg Sieve.generate (le_antisymm ?_ ?_), inferInstance, fun i ↦ ⟨i.down, rfl⟩⟩
  · rintro Y g ⟨i⟩
    exact ⟨i.down⟩
  · rintro Y g ⟨i⟩
    exact ⟨ULift.up i⟩

end CategoryTheory.PreZeroHypercover

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The objects of the model of the small étale site that correspond to charts with affine scheme.
-/
def SmallEtaleModel.affineObjects : Set (SmallEtaleModel B S hS F) :=
  {W | (smallEtaleModelEquivalence B S hS F).functor.obj W ∈ SmallEtale.affineObjects B S hS F}

/-- The equivalence of the small étale site with the model carries affine charts to affine objects.
-/
theorem SmallEtaleModel.mem_affineObjects_inverse_obj {U : SmallEtale B S hS F}
    (hU : U ∈ SmallEtale.affineObjects B S hS F) :
    (smallEtaleModelEquivalence B S hS F).inverse.obj U ∈
      SmallEtaleModel.affineObjects B S hS F :=
  have _ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj
    ((𝟭 (SmallEtale B S hS F)).obj U)) := hU
  IsAffine.of_isIso ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).mapIso
    ((smallEtaleModelEquivalence B S hS F).counitIso.app U)).hom

variable (hF : IsAlgebraicSpace B S hS F)

include hF

/-- A quasi-compact algebraic space is covered by one affine étale chart. -/
theorem SmallEtale.exists_affineObject_coversTop (hqc : IsQuasiCompactSpace B S hS F) :
    ∃ U : SmallEtale B S hS F, U ∈ SmallEtale.affineObjects B S hS F ∧
      (SmallEtale.topology B S hS F).CoversTop fun _ : PUnit.{u + 2} ↦ U := by
  obtain ⟨U, a, hUaff, hasurj, haet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS F hF).mp hqc
  refine ⟨⟨CostructuredArrow.mk a, presheaf_etale_of_isEtale B S hS haet⟩, hUaff, ?_⟩
  exact SmallEtale.coversTop_of_isSurjective B S hS F hF _
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).1 hasurj)

/-- For a quasi-compact algebraic space, finitely many affine objects of the model cover the final
object: condition (2)(a) of [Stacks, Tag 0GMS]. -/
theorem SmallEtaleModel.exists_finite_affineObjects_isLocallySurjective
    (hqc : IsQuasiCompactSpace B S hS F) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → SmallEtaleModel B S hS F),
      (∀ i, U i ∈ SmallEtaleModel.affineObjects B S hS F) ∧
        Sheaf.IsLocallySurjective (terminal.from
          (∐ fun i ↦ (Sheaf.sheafifiedYoneda (smallEtaleModelTopology B S hS F)).obj (U i))) := by
  obtain ⟨U, hUaff, hcov⟩ := SmallEtale.exists_affineObject_coversTop B S hS F hF hqc
  refine ⟨PUnit.{u + 1}, inferInstance,
    fun _ ↦ (smallEtaleModelEquivalence B S hS F).inverse.obj U, fun _ ↦ ?_, ?_⟩
  · exact SmallEtaleModel.mem_affineObjects_inverse_obj B S hS F hUaff
  · exact Sheaf.isLocallySurjective_terminal_from_sigma_sheafifiedYoneda _ _
      (GrothendieckTopology.coversTop_punit
        (GrothendieckTopology.coversTop_inverse_obj (smallEtaleModelEquivalence B S hS F) hcov))

omit hF in
/-- A covering of an affine object of the model has a finite affine refinement: condition (2)(b) of
[Stacks, Tag 0GMS]. -/
theorem SmallEtaleModel.exists_finite_affine_hypercover_hom
    (U : SmallEtaleModel B S hS F) (hU : U ∈ SmallEtaleModel.affineObjects B S hS F)
    (𝒰 : PreZeroHypercover.{u} U)
    (h𝒰 : 𝒰.sieve₀ ∈ smallEtaleModelTopology B S hS F U) :
    ∃ (𝒱 : PreZeroHypercover.{u} U) (_ : 𝒱.Hom 𝒰),
      𝒱.sieve₀ ∈ smallEtaleModelTopology B S hS F U ∧ Finite 𝒱.I₀ ∧
        ∀ i, 𝒱.X i ∈ SmallEtaleModel.affineObjects B S hS F := by
  let e := smallEtaleModelEquivalence B S hS F
  have hpush : (𝒰.sieve₀).functorPushforward e.functor ∈
      SmallEtale.topology B S hS F (e.functor.obj U) :=
    (e.functor.functorPushforward_mem_iff
      (smallEtaleModelTopology B S hS F) (SmallEtale.topology B S hS F)).2 h𝒰
  obtain ⟨ι, hfin, V, f, hVaff, hle, hcov⟩ :=
    SmallEtale.exists_finite_affine_refinement B S hS F (e.functor.obj U) hU _ hpush
  obtain ⟨𝒱, h, h𝒱, hι, hX⟩ := 𝒰.exists_hom_of_ofArrows_le (fun i ↦ e.inverse.obj (V i))
    (fun i ↦ e.inverse.map (f i) ≫ e.unitIso.inv.app U) (Sieve.ofArrows_inverse_le e f hle)
  refine ⟨𝒱, h, h𝒱 ▸ Sieve.ofArrows_inverse_mem e f hcov, hι, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hX i
  exact hj ▸ SmallEtaleModel.mem_affineObjects_inverse_obj B S hS F (hVaff j)

/-! ### Products of affine objects -/

omit hF in
/-- An étale chart with quasi-compact scheme is covered by one affine chart. -/
theorem SmallEtale.exists_affineObject_singleton_mem_precoverage (Q : SmallEtale B S hS F)
    (hQ : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj Q))) :
    ∃ (W : SmallEtale B S hS F) (p : W ⟶ Q),
      W ∈ SmallEtale.affineObjects B S hS F ∧
        Presieve.singleton p ∈ SmallEtale.precoverage B S hS F Q := by
  set T : BigFppfOver B S hS := (SmallEtale.toOver B S hS F).obj Q with hT
  obtain ⟨W₀, a, hW₀aff, hasurj, haet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T)).mp (isQuasiCompactSpace_yoneda_obj B S hS hQ)
  set p₀ : W₀ ⟶ T := yoneda.preimage a with hp₀def
  have hp₀ : yoneda.map p₀ = a := yoneda.map_preimage a
  have haet' := presheaf_etale_of_isEtale B S hS haet
  have hetale : Etale ((BigFppfOver.toScheme B S hS).map p₀) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@Etale.{u} : MorphismProperty Scheme.{u}) p₀).1 (by rw [hp₀]; exact haet')
  have hsurj : Surjective ((BigFppfOver.toScheme B S hS).map p₀) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@Surjective.{u} : MorphismProperty Scheme.{u}) p₀).1 (by rw [hp₀]; exact hasurj)
  refine ⟨⟨CostructuredArrow.mk (yoneda.map p₀ ≫ Q.obj.hom),
      etale_comp_of_scheme B S hS p₀ Q.obj.hom hetale Q.property⟩,
    ObjectProperty.homMk (CostructuredArrow.homMk p₀ rfl), hW₀aff, ?_⟩
  rw [SmallEtale.precoverage_eq_comap, Precoverage.mem_comap_iff, Presieve.map_singleton]
  exact B.singleton_mem_etalePrecoverage _ hsurj hetale


omit hF in
/-- The product of two quasi-compact étale charts of a quasi-separated algebraic space is
quasi-compact. -/
theorem SmallEtale.compactSpace_prod (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (U V : SmallEtale B S hS F)
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj U)))
    (hV : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj V))) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (U ⨯ V))) := by
  have hprod : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (SmallEtale.prodObj B S hS F U V))) :=
    compactSpace_of_isAbsolutelyQuasiSeparated B S hS hqs
      (U.property.rep.isPullback' V.obj.hom) hU hV
  refine DCAG.Spaces.compactSpace_of_iso ((SmallEtale.toOver B S hS F ⋙
    BigFppfOver.toScheme B S hS).mapIso
      (IsLimit.conePointUniqueUpToIso (SmallEtale.prodIsLimit B S hS F U V)
        (limit.isLimit (pair U V)))) hprod

/-- The model of the small étale site has binary products. -/
instance hasBinaryProducts_smallEtaleModel : HasBinaryProducts (SmallEtaleModel B S hS F) :=
  Adjunction.hasLimitsOfShape_of_equivalence
    (smallEtaleModelEquivalence B S hS F).functor

omit hF in
/-- The product of two affine objects of the model is covered by one affine object, for a
quasi-separated algebraic space: condition (2)(c) of [Stacks, Tag 0GMS]. -/
theorem SmallEtaleModel.exists_finite_affineObjects_isLocallySurjective_prod
    (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (U U' : SmallEtaleModel B S hS F)
    (hU : U ∈ SmallEtaleModel.affineObjects B S hS F)
    (hU' : U' ∈ SmallEtaleModel.affineObjects B S hS F) :
    ∃ (ι : Type u) (_ : Finite ι) (V : ι → SmallEtaleModel B S hS F)
      (a : ∀ i, V i ⟶ U) (b : ∀ i, V i ⟶ U'),
      (∀ i, V i ∈ SmallEtaleModel.affineObjects B S hS F) ∧
        Sheaf.IsLocallySurjective (Limits.Sigma.desc fun i ↦
          Limits.prod.lift
            ((Sheaf.sheafifiedYoneda (smallEtaleModelTopology B S hS F)).map (a i))
            ((Sheaf.sheafifiedYoneda (smallEtaleModelTopology B S hS F)).map (b i))) := by
  let e := smallEtaleModelEquivalence B S hS F
  have haff : ∀ V ∈ SmallEtaleModel.affineObjects B S hS F, CompactSpace
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (e.functor.obj V))) :=
    fun V hV ↦ have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (e.functor.obj V))) := hV
    inferInstance
  have hcomp : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (e.functor.obj (U ⨯ U')))) :=
    DCAG.Spaces.compactSpace_of_iso ((SmallEtale.toOver B S hS F ⋙
      BigFppfOver.toScheme B S hS).mapIso (PreservesLimitPair.iso e.functor U U').symm)
      (SmallEtale.compactSpace_prod B S hS F hqs _ _ (haff U hU) (haff U' hU'))
  obtain ⟨W, p, hWaff, hpre⟩ :=
    SmallEtale.exists_affineObject_singleton_mem_precoverage B S hS F
      (e.functor.obj (U ⨯ U')) hcomp
  have hcov : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ W) (fun _ ↦ p) ∈
      SmallEtale.topology B S hS F (e.functor.obj (U ⨯ U')) := by
    refine (SmallEtale.topology B S hS F).superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck hpre)
    rintro Z f ⟨T, h, k, hk, rfl⟩
    cases hk
    exact ⟨W, h, p, ⟨PUnit.unit⟩, rfl⟩
  let q : e.inverse.obj W ⟶ U ⨯ U' := e.inverse.map p ≫ e.unitIso.inv.app (U ⨯ U')
  exact ⟨PUnit.{u + 1}, inferInstance, fun _ ↦ e.inverse.obj W,
    fun _ ↦ q ≫ Limits.prod.fst, fun _ ↦ q ≫ Limits.prod.snd,
    fun _ ↦ SmallEtaleModel.mem_affineObjects_inverse_obj B S hS F hWaff,
    Sheaf.isLocallySurjective_sigmaDesc_prodLift_of_mem _ q
      (Sieve.ofArrows_inverse_mem e (fun _ : PUnit.{u + 1} ↦ p) hcov)⟩

/-! ### Filtered colimits -/

include hF in
/-- The condition of [Stacks, Tag 0GMR], part (4), for the model of the small étale site of a
quasi-compact and quasi-separated algebraic space. -/
theorem SmallEtaleModel.exists_set_isLocallySurjective_and_isQuasiCompact_prod_self
    (hqc : IsQuasiCompactSpace B S hS F) (hqs : IsAbsolutelyQuasiSeparated B S hS F) :
    ∃ T : Set (Sheaf (smallEtaleModelTopology B S hS F) (Type u)),
      (∀ H : Sheaf (smallEtaleModelTopology B S hS F) (Type u),
          Sheaf.IsLocallySurjective (terminal.from H) →
            ∃ L ∈ T, Nonempty (L ⟶ H) ∧ Sheaf.IsLocallySurjective (terminal.from L)) ∧
        ∀ L ∈ T, Sheaf.IsQuasiCompact (L ⨯ L) :=
  Sheaf.exists_set_isLocallySurjective_and_isQuasiCompact_prod_self
    (B := SmallEtaleModel.affineObjects B S hS F)
    (SmallEtaleModel.exists_finite_affineObjects_isLocallySurjective B S hS F hF hqc)
    (fun U hU 𝒰 h𝒰 ↦
      SmallEtaleModel.exists_finite_affine_hypercover_hom B S hS F U hU 𝒰 h𝒰)
    (fun U hU U' hU' ↦
      SmallEtaleModel.exists_finite_affineObjects_isLocallySurjective_prod
        B S hS F hqs U U' hU hU')

include hF in
/-- Let `X` be a quasi-compact and quasi-separated algebraic space and `G` an `𝒪_X`-module of finite
presentation.  Then `Hom(G, −)` commutes with filtered colimits of `𝒪_X`-modules. -/
@[stacks 07U7]
theorem preservesColimitsOfShape_coyoneda_of_isFinitePresentation
    (hqc : IsQuasiCompactSpace B S hS F) (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (G : Modules.{u, u} B S hS F hF) [G.IsFinitePresentation]
    (K : Type u) [Category.{u} K] [IsFiltered K] :
    PreservesColimitsOfShape K (coyoneda.obj (Opposite.op G)) :=
  preservesColimitsOfShape_coyoneda_of_isFinitePresentation_model B S hS F hF G
    (isFinitePresentation_modulesEquivModelModules B S hS F hF G) K
    (SmallEtaleModel.exists_set_isLocallySurjective_and_isQuasiCompact_prod_self
      B S hS F hF hqc hqs)

end AlgebraicGeometry.Space

end

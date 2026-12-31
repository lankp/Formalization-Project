/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClauseThree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveCoherentSupport.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.VanishingCriterion
public import SchemeTheory.CohomologyOfSchemes.SheafPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic

/-!
# Schemes with a finite surjective morphism from an affine scheme

Let `f : Y ⟶ X` be finite and surjective with `Y` affine and `X` Noetherian.  Then `X` is affine.

By Serre's criterion it suffices that `H¹(X, F) = 0` for coherent `F`.  By dévissage it suffices to
find, for every integral closed subscheme `Z` of `X`, a coherent `G` with support `Z`, whose stalk
at the generic point is annihilated by the maximal ideal, such that `H¹(X, 𝒥 G) = 0` for the ideals
`𝒥` that are not zero there. Direct images of modules on `Y` have this property.

## Main results

* `exists_coherent_generic_of_isFinite_surjective`: the modules `G`.
* `isAffine_of_isFinite_surjective`: `X` is affine.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XF, 01YE, 01YL, 01YM, 01YO, 01YQ

## Tags

affine scheme, finite morphism, Chevalley's theorem
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineFromFiniteSurjective

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local instance] HasDerivedCategory.standard

/-! ### Properties of the cohomology groups -/

section Cohomology

variable (X : Scheme.{u})

/-- Let `G` be a functor.  If `A` is a retract of `B` and `G(B) = 0`, then `G(A) = 0`. -/
theorem isZero_obj_of_isZero_obj_of_retraction {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms D] (G : C ⥤ D) {A B : C} (ι : A ⟶ B) (π : B ⟶ A)
    (hsplit : ι ≫ π = 𝟙 A) (hB : IsZero (G.obj B)) : IsZero (G.obj A) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  calc 𝟙 (G.obj A) = G.map (ι ≫ π) := by rw [hsplit, G.map_id]
    _ = G.map ι ≫ G.map π := G.map_comp _ _
    _ = 0 ≫ G.map π := by rw [hB.eq_of_tgt (G.map ι) 0]
    _ = 0 := zero_comp

/-- The functor `Hⁿ(U, -)` preserves zero morphisms. -/
instance preservesZeroMorphisms_hfunctor (U : X.Opens) (n : ℕ) :
    (Hfunctor X.ringCatSheaf U n).PreservesZeroMorphisms :=
  have : (Hfunctor X.ringCatSheaf U n).Additive :=
    CategoryTheory.DeltaFunctor.additive
      (DCAG.SerreAffinenessCriterion.cohomologyDeltaFunctor X U) n
  Functor.preservesZeroMorphisms_of_additive _

/-- The cohomology of the zero module is zero. -/
theorem isZero_hgroup_terminal (n : ℕ) :
    IsZero (Hgroup X.ringCatSheaf ⊤ n (⊤_ X.Modules)) :=
  Functor.map_isZero _ CoherentDevissage.isZero_terminal

/-- If `Hⁿ(X, F^{k+1}) = 0`, then `Hⁿ(X, F) = 0`. -/
theorem isZero_hgroup_of_isZero_hgroup_pi (n : ℕ) (F : X.Modules) (k : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ n (∏ᶜ fun _ : Fin (k + 1) ↦ F))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ n F) :=
  isZero_obj_of_isZero_obj_of_retraction (Hfunctor X.ringCatSheaf ⊤ n)
    (Pi.lift (fun _ : Fin (k + 1) ↦ 𝟙 F)) (Pi.π (fun _ : Fin (k + 1) ↦ F) 0)
    (Pi.lift_comp_π (fun _ : Fin (k + 1) ↦ 𝟙 F) 0) h

/-- If `H¹` vanishes on the coherent modules of a Noetherian scheme, then it vanishes on the
quasi-coherent ideals. -/
theorem isZero_hgroup_one_subobject_unit [IsNoetherian X]
    (h : ∀ F : X.Modules, F.IsCoherent → IsZero (Hgroup X.ringCatSheaf ⊤ 1 F))
    (I : Subobject (SheafOfModules.unit X.ringCatSheaf))
    (hI : (Subobject.underlying.obj I).IsQuasicoherent) :
    IsZero (Hgroup X.ringCatSheaf ⊤ 1 (Subobject.underlying.obj I)) :=
  h _ (@CoherentSubquotients.isCoherent_of_mono X _
    (SheafOfModules.unit X.ringCatSheaf) (Subobject.underlying.obj I) _ hI I.arrow
    (Subobject.arrow_mono I))

end Cohomology

variable {X Y : Scheme.{u}}

/-! ### Subsheaves equal to the module near a point -/

/-- Let `N ⊆ F` contain all sections of `F` over the opens in a neighborhood of `x`.  Then
`N_x ⟶ F_x` is surjective. -/
theorem surjective_stalkFunctor_map_ι_of_forall_mem
    {F : X.Modules} (N : F.Submodule) {x : X} {V : X.Opens} (hxV : x ∈ V)
    (hmem : ∀ W : X.Opens, W ≤ V → ∀ s : Γ(F, W), s ∈ N.toSubmodule.obj (op W)) :
    Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf N.ι)).hom) := by
  intro t
  obtain ⟨W, hWV, hxW, s, hs⟩ := (Scheme.Modules.presheaf F).exists_le_germ_eq t hxV
  exact ⟨(Scheme.Modules.presheaf N.toSheafOfModules).germ W x hxW ⟨s, hmem W hWV s⟩,
    (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW _ _).trans hs⟩

/-- If `x` is not in the support of an ideal `𝒥`, then `(𝒥ⁿ F)_x ⟶ F_x` is surjective, for
quasi-coherent `F`. -/
theorem surjective_stalk_idealPowSmul_of_notMem_support
    (J : X.IdealSheafData) (n : ℕ) (F : X.Modules) [F.IsQuasicoherent]
    {x : X} (hx : x ∉ J.support) :
    Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf (IdealPowerSmul.idealPowSmul J n F).ι)).hom) := by
  refine surjective_stalkFunctor_map_ι_of_forall_mem _
    (V := DCAG.LocalCohomology.idealComplement J) hx fun W hWV s ↦ ?_
  rw [← IdealPowerComparison.idealPowerMultiple_eq_idealPowSmul J n F]
  exact IdealPowerComparison.mem_idealPowerMultiple J n F hWV s

/-! ### The modules on closed subschemes -/

/-- Let `f : Y ⟶ X` be finite and surjective with `Y` affine and `X` locally Noetherian, and `Z` an
integral closed subscheme of `X` with generic point `ξ`.  Then there is a coherent `G` with support
`Z`, whose stalk at `ξ` is annihilated by the maximal ideal, such that every ideal `𝒥` with `ξ` not
in its support has a coherent `G' ⊆ 𝒥 G` with `G'_ξ = G_ξ` and `H¹(X, G') = 0`. -/
theorem exists_coherent_generic_of_isFinite_surjective (f : Y ⟶ X)
    [IsFinite f] [Surjective f] [IsAffine Y] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) [IsIntegral I.subscheme] :
    ∃ G : X.Modules, G.IsCoherent ∧
      (∀ x : X, x ∈ I.support ↔ Nontrivial (G.presheaf.stalk x)) ∧
      ClosedImmersion.StalkKilledByMaximalIdeal G
        (I.subschemeι (genericPoint I.subscheme)) ∧
      (∀ J : X.IdealSheafData,
        I.subschemeι (genericPoint I.subscheme) ∉ J.support →
        ∃ G' : G.Submodule,
          G'.toSheafOfModules.IsCoherent ∧
          (∀ (U : X.affineOpens) (s : Γ(G'.toSheafOfModules, U.1)),
            (Scheme.Modules.Hom.app G'.ι U.1 s : Γ(G, U.1)) ∈
              J.ideal U • (⊤ : Submodule Γ(X, U.1) Γ(G, U.1))) ∧
          Function.Surjective
            (((TopCat.Presheaf.stalkFunctor Ab
              (I.subschemeι (genericPoint I.subscheme))).map
                (Scheme.Modules.Hom.mapPresheaf G'.ι)).hom) ∧
          IsZero (Hgroup X.ringCatSheaf ⊤ 1 G'.toSheafOfModules)) := by
  obtain ⟨F, hFcoh, hsupp, hann⟩ :=
    FiniteSurjectiveCoherentSupport.exists_isCoherent_supp_pushforward_eq_range f I.subschemeι
  have _ : F.IsCoherent := hFcoh
  have _ : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  refine ⟨(Scheme.Modules.pushforward f).obj F,
    FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite f F, fun x ↦ ?_, hann,
    fun J hJ ↦ ?_⟩
  · have hmem : x ∈ SheafOfModules.supp ((Scheme.Modules.pushforward f).obj F) ↔
        x ∈ I.support := by
      rw [hsupp]
      simp
    exact hmem.symm.trans (SheafOfModules.mem_supp_iff_nontrivial_stalk _ x)
  · refine ⟨IdealPowerSmul.idealPowSmul J 1 ((Scheme.Modules.pushforward f).obj F),
      PushforwardIdealSubsheaf.isCoherent_idealPowSmul_pushforward f J F, fun U s ↦ ?_,
      surjective_stalk_idealPowSmul_of_notMem_support J 1 _ hJ,
      PushforwardIdealSubsheaf.isZero_hgroup_idealPowSmul_pushforward f J F 1 Nat.one_pos⟩
    have hobj := IdealPowerSmul.obj_idealPowSmul J 1 ((Scheme.Modules.pushforward f).obj F) U
    rw [pow_one] at hobj
    exact hobj.le s.2

/-! ### The theorem -/

/-- **Chevalley's theorem for finite morphisms.**  Let `f : Y ⟶ X` be finite and surjective with `Y`
affine and `X` Noetherian.  Then `X` is affine. -/
@[stacks 01YQ]
theorem isAffine_of_isFinite_surjective {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsFinite f] [Surjective f] [IsAffine Y] [IsNoetherian X] :
    IsAffine X :=
  DCAG.SerreCriterion.isAffine_of_forall_isZero_hgroup_one_ideal X
    (isZero_hgroup_one_subobject_unit X
      (HigherRankCriterion.property_higher_rank X
        (fun F ↦ IsZero (Hgroup X.ringCatSheaf ⊤ 1 F))
        (isZero_hgroup_terminal X 1)
        (fun _ hS _ _ _ h₁ h₃ ↦
          DCAG.SerreAffinenessCriterion.isZero_hgroup_of_shortExact X ⊤ hS 1 h₁ h₃)
        (fun F _ hF ↦ hF.elim fun k hk ↦ isZero_hgroup_of_isZero_hgroup_pi X 1 F k hk)
        fun I _ ↦
          have ⟨G, hG, hsupp, hann, h⟩ := exists_coherent_generic_of_isFinite_surjective f I
          ⟨G, hG, hsupp, hann, fun J hJ ↦
            have ⟨G', _, hJG⟩ := h J hJ
            ⟨G', SheafOfModules.isQuasicoherent_of_isCoherent _, hJG⟩⟩))

end DCAG.AlgebraicGeometry.AffineFromFiniteSurjective

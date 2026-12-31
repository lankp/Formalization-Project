/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleTwistAcyclicity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessCoproduct.RingBase
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.Induction
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.ProjTwistCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveTwistAcyclicity.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Locality
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.RingBase
public import SchemeTheory.CohomologyOfSchemes.RelativeSerreVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk

/-!
# Serre vanishing for proper morphisms

Let `f : X ⟶ S` be proper with `S` Noetherian, `ℱ` coherent on `X` and `ℒ` ample relative to `f`.
Then `Rᵖ f_* (ℱ ⊗ ℒ^{⊗ n}) = 0` for all `p > 0` and all `n` above one bound.

Over an affine base some power `ℒ^{⊗ d}` is the restriction of `𝒪(1)` to `X`, closed in a projective
space `P`. The cohomology of `ℒ^{⊗ (j + dq)}` is that of a coherent module on `P`, twisted by
`𝒪(q)`, for `j = 0, …, d - 1`.

## Main results

* `DCAG.AlgebraicGeometry.AmpleTwistAcyclicity.exists_isZero_hgroup_tensorPowModule`,
  `DCAG.AlgebraicGeometry.AmpleTwistAcyclicity.exists_isZero_hgroup_twist`: the vanishing over an
  affine base, for the powers of `ℒ` and for `ℱ`.
* `exists_isZero_rightDerivedPlus_pushforward_tensorPowModule`:
  **Serre vanishing**.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01VS, 01XJ, 02O1, 087T, 089W, 0B5T

## Tags

Serre vanishing, ample, higher direct image
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample DCAG.RelativeVeryAmple RingedSpaceModuleAdjunction
open DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.AlgebraicGeometry.AmpleTwistAcyclicity

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Twists along a closed immersion -/

/-- Let `i : T ⟶ Y` be a closed immersion.  If `Hᵖ(Y, i_* 𝒢 ⊗ ℰ) = 0`, then `Hᵖ(T, 𝒢 ⊗ i^* ℰ) = 0`.
-/
theorem isZero_Hgroup_tensorModules_pullback {T Y : Scheme.{u}} (i : T ⟶ Y)
    [IsClosedImmersion i] (G : T.Modules) (E : Y.Modules) (p : ℕ)
    [(tensorModules T G ((Scheme.Modules.pullback i).obj E)).IsQuasicoherent]
    (h : IsZero (Hgroup Y.ringCatSheaf ⊤ p
      (tensorModules Y ((Scheme.Modules.pushforward i).obj G) E))) :
    IsZero (Hgroup T.ringCatSheaf ⊤ p
      (tensorModules T G ((Scheme.Modules.pullback i).obj E))) :=
  h.of_iso
    (DCAG.AffineCohomologyPushforward.cohomologyPushforwardIsoApp i p
        (tensorModules T G ((Scheme.Modules.pullback i).obj E)) ≪≫
      (Hfunctor Y.ringCatSheaf ⊤ p).mapIso
        (DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso i G E).symm)

/-- If `M^{⊗ d} ≅ i^* L`, then `M^{⊗ (j + dq)} ≅ M^{⊗ j} ⊗ i^* (L^{⊗ q})`. -/
def tensorPowModuleSplitIso {T Y : Scheme.{u}} (i : T ⟶ Y) (M : T.Modules)
    [IsInvertibleModule T M] (L : Y.Modules) [IsInvertibleModule Y L] (d : ℕ)
    (eM : tensorPowModule T M (d : ℤ) ≅ (Scheme.Modules.pullback i).obj L) (j q : ℕ) :
    tensorPowModule T M ((j : ℤ) + (d : ℤ) * (q : ℤ)) ≅
      tensorModules T (tensorPowModule T M (j : ℤ))
        ((Scheme.Modules.pullback i).obj (tensorPowModule Y L (q : ℤ))) :=
  letI : IsInvertibleModule T ((Scheme.Modules.pullback i).obj L) :=
    DCAG.InvertiblePullback.isInvertibleModule_pullback i L
  (tensorPowModuleAddIso T M (j : ℤ) ((d : ℤ) * (q : ℤ))).symm ≪≫
    tensorModulesMapIso T (Iso.refl _)
      ((tensorPowModulePowIso T M (d : ℤ) q).symm ≪≫
        tensorPowModuleIsoOfIso T (tensorPowModule T M (d : ℤ))
          ((Scheme.Modules.pullback i).obj L) eM q ≪≫
        (pullbackTensorPowModuleIso i L q).symm)

/-! ### Closed subschemes of projective space -/

/-- For `G` quasi-coherent and `L` invertible the module `G ⊗ i^* L^{⊗ q}` is quasi-coherent. -/
theorem isQuasicoherent_tensorModules_pullback_tensorPowModule {T Y : Scheme.{u}} (i : T ⟶ Y)
    (G : T.Modules) [hG : G.IsQuasicoherent] (L : Y.Modules) [IsInvertibleModule Y L] (q : ℕ) :
    (tensorModules T G ((Scheme.Modules.pullback i).obj
      (tensorPowModule Y L (q : ℤ)))).IsQuasicoherent := by
  have : IsInvertibleModule T ((Scheme.Modules.pullback i).obj L) :=
    DCAG.InvertiblePullback.isInvertibleModule_pullback i L
  have : ((Scheme.Modules.pullback i).obj (tensorPowModule Y L (q : ℤ))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent T.ringCatSheaf).prop_of_iso
      (pullbackTensorPowModuleIso i L q).symm
      (DCAG.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule
        ((Scheme.Modules.pullback i).obj L) (q : ℤ))
  exact @AlgebraicGeometry.tensorSheaf_isQuasicoherent T.toRingedSpace _ _ hG this

/-- Let `T` be closed in `ℙⁿ_W` over an affine locally Noetherian scheme `W`, and `M` invertible on
`T` with `M^{⊗ d} ≅ 𝒪(1)|_T`.  For all `j` and `p > 0` one has `Hᵖ(T, M^{⊗ (j + dq)}) = 0` for large
`q`. -/
theorem exists_isZero_hgroup_tensorPowModule_residue {T W : Scheme.{u}} [IsAffine W]
    [IsLocallyNoetherian W] [IsLocallyNoetherian T] {n : ℕ} (i : T ⟶ projectiveSpaceOver n W)
    [IsClosedImmersion i] (M : T.Modules) [IsInvertibleModule T M] (d : ℕ)
    (eM : tensorPowModule T M (d : ℤ) ≅
      (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n W))
    (j : ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      IsZero (Hgroup T.ringCatSheaf ⊤ p (tensorPowModule T M ((j : ℤ) + (d : ℤ) * (q : ℤ)))) := by
  have : IsProper (projectiveSpaceOver n W ↘ W) := isProper_projectiveSpaceOver n W
  have : IsLocallyNoetherian (projectiveSpaceOver n W) :=
    projectiveSpaceOver_isLocallyNoetherian n W
  have hGc : (tensorPowModule T M (j : ℤ)).IsCoherent :=
    DCAG.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_tensorPowModule M (j : ℤ)
  have hiGc : ((Scheme.Modules.pushforward i).obj (tensorPowModule T M (j : ℤ))).IsCoherent :=
    AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion i (tensorPowModule T M (j : ℤ))
  obtain ⟨q₀, hq₀⟩ :=
    DCAG.AlgebraicGeometry.RelativeSerreVanishing.exists_isZero_hgroup_tensorPowTwist
      (projectiveSpaceOver n W ↘ W) (projectiveSpaceTwistingSheaf n W)
      (DCAG.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n W)
      (DCAG.AlgebraicGeometry.ProjectiveTwistAcyclicity.twistAcyclicity_projectiveSpace n W)
      ((Scheme.Modules.pushforward i).obj (tensorPowModule T M (j : ℤ))) hiGc p hp
  refine ⟨q₀, fun q hq ↦ ?_⟩
  have : (tensorPowModule T M (j : ℤ)).IsQuasicoherent :=
    _root_.SheafOfModules.isQuasicoherent_of_isCoherent (tensorPowModule T M (j : ℤ))
  have := isQuasicoherent_tensorModules_pullback_tensorPowModule i (tensorPowModule T M (j : ℤ))
    (projectiveSpaceTwistingSheaf n W) q
  refine (isZero_Hgroup_tensorModules_pullback i (tensorPowModule T M (j : ℤ))
    (tensorPowModule (projectiveSpaceOver n W) (projectiveSpaceTwistingSheaf n W) (q : ℤ)) p
    (hq₀ q hq)).of_iso ?_
  exact (Hfunctor T.ringCatSheaf ⊤ p).mapIso
    (tensorPowModuleSplitIso i M (projectiveSpaceTwistingSheaf n W) d eM j q)

/-! ### Serre vanishing over an affine base -/

/-- Let `T` be proper over an affine locally Noetherian scheme and `M` ample on `T`.  Then there is
an `m₀` with `Hᵖ(T, M^{⊗ m}) = 0` for all `m ≥ m₀` and `p > 0`. -/
theorem exists_isZero_hgroup_tensorPowModule {T W : Scheme.{u}} (g : T ⟶ W) [IsAffine W]
    [IsLocallyNoetherian W] [IsProper g] (M : T.Modules) [IsInvertibleModule T M]
    (hM : IsAmple T M) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ p : ℕ, 0 < p →
      IsZero (Hgroup T.ringCatSheaf ⊤ p (tensorPowModule T M (m : ℤ))) := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨e, he⟩ := RelativeSerreVanishing.exists_isZero_hgroup_of_isQuasicoherent g
  obtain ⟨d, hd, h⟩ :=
    RelativeSerreVanishing.exists_isClosedImmersion_projectiveSpaceOver_of_isAmple g M hM
  obtain ⟨n, i, hi, -, ⟨eM⟩⟩ := h d le_rfl
  choose k hk using fun x : Fin d × Fin e ↦
    exists_isZero_hgroup_tensorPowModule_residue i M d eM x.1 (x.2 + 1) (Nat.succ_pos _)
  obtain ⟨B, hB⟩ := Finite.exists_le k
  refine ⟨B * d, fun m hm p hp ↦ ?_⟩
  by_cases hpe : e < p
  · exact he p hpe _ (DCAG.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule M (m : ℤ))
  have h := hk (⟨m % d, Nat.mod_lt _ hd⟩, ⟨p - 1, by lia⟩) (m / d)
    ((hB _).trans ((Nat.le_div_iff_mul_le hd).mpr hm))
  simp only [Nat.sub_add_cancel hp] at h
  exact h.of_iso ((Hfunctor T.ringCatSheaf ⊤ p).mapIso
    (tensorPowModuleCongr T M (by exact_mod_cast (Nat.mod_add_div m d).symm)))

/-- Let `T` be proper over an affine locally Noetherian scheme, `M` ample on `T` and `G` coherent.
Then there is an `n₀` with `Hᵖ(T, G ⊗ M^{⊗ n}) = 0` for all `n ≥ n₀` and `p > 0`. -/
theorem exists_isZero_hgroup_twist {T W : Scheme.{u}} (g : T ⟶ W) [IsAffine W]
    [IsLocallyNoetherian W] [IsProper g] (M : T.Modules) [IsInvertibleModule T M]
    (hM : IsAmple T M) (G : T.Modules) [G.IsCoherent] :
    ∃ n₀ : ℕ, ∀ n p : ℕ, n₀ ≤ n → 0 < p →
      IsZero (Hgroup T.ringCatSheaf ⊤ p (tensorModules T G (tensorPowModule T M (n : ℤ)))) := by
  obtain ⟨e, he⟩ := RelativeSerreVanishing.exists_isZero_hgroup_of_isQuasicoherent g
  choose k hk using fun i : Fin e ↦ RelativeSerreVanishing.exists_isZero_hgroup_tensorPowTwist g M
    hM (exists_isZero_hgroup_tensorPowModule g M hM) G inferInstance (i + 1) (Nat.succ_pos _)
  obtain ⟨B, hB⟩ := Finite.exists_le k
  refine ⟨B, fun n p hn hp ↦ ?_⟩
  by_cases hpe : e < p
  · exact he p hpe _ (RelativeAmpleTwistVanishing.isQuasicoherent_tensorPowTwist G M (n : ℤ))
  have h := hk ⟨p - 1, by lia⟩ n ((hB _).trans hn)
  simpa only [Nat.sub_add_cancel hp] using h

/-! ### Serre vanishing for direct images -/

/-- Let `g : T ⟶ W` be proper over an affine scheme and `H` a quasi-coherent module on `T` with
`Hᵖ(T, H) = 0`.  Then `Rᵖ g_* H = 0`. -/
theorem isZero_rightDerivedPlus_pushforward_of_isZero_hgroup {T W : Scheme.{u}} (g : T ⟶ W)
    [IsAffine W] [IsProper g] (H : T.Modules) (hH : H.IsQuasicoherent) (p : ℕ)
    (h : IsZero (Hgroup T.ringCatSheaf ⊤ p H)) :
    IsZero (((Scheme.Modules.pushforward g).rightDerivedPlus (p : ℤ)).obj H) := by
  have hmod : IsZero (((DCAG.Cohomology.sectionsFunctor T ⊤).rightDerived p).obj
      H) :=
    (DCAG.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      T.ringCatSheaf ⊤ p _).mpr h
  have hplus : IsZero (((DCAG.Cohomology.sectionsFunctor T ⊤).rightDerivedPlus (p : ℤ)).obj
      H) :=
    (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff
      (DCAG.Cohomology.sectionsFunctor T ⊤) p _).mp hmod
  have hres : IsZero ((ModuleCat.restrictScalars
      (CommRingCat.Hom.hom (Scheme.Hom.appTop g))).obj
      (((DCAG.Cohomology.sectionsFunctor T ⊤).rightDerivedPlus (p : ℤ)).obj H)) :=
    Functor.map_isZero _ hplus
  have hiso := (DCAG.Cohomology.AffineBase.cohomologyIsoGlobalSectionsRightDerivedPushforward g
    (p : ℤ)).app
      (⟨H, hH⟩ : (SheafOfModules.isQuasicoherent T.ringCatSheaf).FullSubcategory)
  have hsec : IsZero ((DCAG.Cohomology.sectionsFunctor W ⊤).obj
      (((Scheme.Modules.pushforward g).rightDerivedPlus (p : ℤ)).obj H)) := hres.of_iso hiso.symm
  have : (((Scheme.Modules.pushforward g).rightDerivedPlus (p : ℤ)).obj H).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage g _
      (p : ℤ)
  exact DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine _ hsec

/-- **Serre vanishing.**  Let `f : X ⟶ S` be proper with `S` Noetherian, `ℱ` coherent on `X`, and
`ℒ` invertible and ample relative to `f`.  Then there is an `n₀` with `Rᵖ f_* (ℱ ⊗ ℒ^{⊗ n}) = 0` for
all `n ≥ n₀` and `p > 0`. -/
@[stacks 02O1]
theorem exists_isZero_rightDerivedPlus_pushforward_tensorPowModule {X S : Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.IsNoetherian S] [IsProper f] (F L : X.Modules) [F.IsCoherent]
    [IsInvertibleModule X L] (hL : DCAG.RelativeAmple.IsRelativelyAmple f L) :
    ∃ n₀ : ℕ, ∀ n p : ℕ, n₀ ≤ n → 0 < p →
      IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj
        (tensorModules X F (tensorPowModule X L (n : ℤ)))) := by
  obtain ⟨m, B, hB, hcov⟩ :=
    DCAG.AlgebraicGeometry.FlatBaseChangeDerived.exists_fin_affineOpen_cover S
  have : ∀ j, IsAffine (B j).toScheme := hB
  have : ∀ j, ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B j).ι).obj F).IsCoherent := fun j ↦
    Modules.isCoherent_restrict F (f ⁻¹ᵁ B j)
  choose k hk using fun j ↦ exists_isZero_hgroup_twist (f ∣_ B j)
    ((modulePullback (f ⁻¹ᵁ B j).ι.toLRSHom.toShHom).obj L) (hL.2 (B j) (hB j))
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B j).ι).obj F)
  obtain ⟨n₀, hn₀⟩ := Finite.exists_le k
  refine ⟨n₀, fun n p hn hp ↦
    DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_restrict_cover B hcov _ fun j ↦ ?_⟩
  have h := isZero_rightDerivedPlus_pushforward_of_isZero_hgroup (f ∣_ B j) _
    (RelativeAmpleTwistVanishing.isQuasicoherent_tensorPowTwist _ _ (n : ℤ)) p
    (hk j n p ((hn₀ j).trans hn) hp)
  exact (h.of_iso (((Scheme.Modules.pushforward (f ∣_ B j)).rightDerivedPlus (p : ℤ)).mapIso
    (RelativeAmpleTwistVanishing.restrictTensorPowTwistIso (f ⁻¹ᵁ B j) F L n))).of_iso
      ((Scheme.Modules.higherDirectImagePlusRestrictIso f (B j) p).app
        (tensorModules X F (tensorPowModule X L (n : ℤ)))).symm

end DCAG.AlgebraicGeometry.AmpleTwistAcyclicity

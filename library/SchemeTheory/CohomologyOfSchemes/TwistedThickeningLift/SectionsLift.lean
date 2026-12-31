/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/SectionsLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleThickeningDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistedThickeningLift.FirstOrder
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Lifting sections of powers along thickenings

Let `i : Z ⟶ X` be a thickening of a quasi-compact separated scheme and `L` an invertible module on
`X`.  If `i` has finite order, or if `X` is locally Noetherian, then every section of a positive
power of `i^* L` with affine nonvanishing locus has the locus of a section of a positive power of
`L`.  Hence `L` is ample if `i^* L` is.

## Main results

* `DCAG.TwistedThickeningLift.sectionsLiftAfterPower_of_isFiniteOrderThickening`,
  `DCAG.TwistedThickeningLift.sectionsLiftAfterPower_of_isLocallyNoetherian`: the lifting property.
* `DCAG.TwistedThickeningLift.isAmple_of_isAmple_modulePullback`: for a surjective closed immersion
  `i` into a locally Noetherian scheme, `L` is ample if `i^* L` is.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01PY, 01Y9, 09MQ, 09MS
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample (IsInvertibleModule tensorPowModule)
open DCAG.AmpleSurjectiveThickening (SectionsLiftAfterPower)
open DCAG.AmpleThickeningDevissage DCAG.Thickenings

universe u

namespace DCAG.TwistedThickeningLift

/-- The lifting property for a first-order thickening of a quasi-compact separated scheme. -/
theorem sectionsLiftAfterPower_of_isFirstOrderThickening {S S' : Scheme.{u}} (m : S ⟶ S')
    (hm : DCAG.Thickenings.IsFirstOrderThickening m) [CompactSpace S'] [S'.IsSeparated]
    (N : S'.Modules) [IsInvertibleModule S' N] : SectionsLiftAfterPower m N := by
  have : IsClosedImmersion m := hm.1
  intro n hn t haff
  let eX : ∀ k : ℤ, pow N k ≅ tensorPowModule S' N k := fun k ↦
    DCAG.PowerFamilyBridge.tensorPowerModuleIso S' N k
  let eZ : tensorPowModule S (DCAG.AmpleLocallyClosed.pullbackModule m N) (n : ℤ) ≅
      DCAG.AmpleLocallyClosed.pullbackModule m (pow N n) :=
    (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso m N n).symm ≪≫
      (modulePullback m.toLRSHom.toShHom).mapIso (eX n).symm
  have hs : DCAG.Ample.nonvanishingLocus _ (eZ.hom.app ⊤ t) =
      DCAG.Ample.nonvanishingLocus _ t :=
    DCAG.Ample.nonvanishingLocus_congr eZ t
  obtain ⟨k, hk, T, hT⟩ := exists_preimage_nonvanishingLocus_eq hm.2 n (eZ.hom.app ⊤ t)
    (DCAG.AmpleTheory.powNonvanishingOpen S _ n t)
    (by rw [DCAG.AmpleTheory.coe_powNonvanishingOpen, hs]) haff
  refine ⟨n * k, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia)),
    (eX _).hom.app ⊤ T, Opens.ext ?_⟩
  change m.base ⁻¹' DCAG.Ample.nonvanishingLocus _ ((eX _).hom.app ⊤ T) =
    DCAG.Ample.nonvanishingLocus _ t
  rw [DCAG.Ample.nonvanishingLocus_congr, hT, hs]

/-- Let `t : Z ⟶ X` be a closed immersion into a quasi-compact separated scheme.  Then `t` factors
through a thickening `c` of `Z` in the closed subscheme of `X` defined by the `(i + 1)`st power of
the ideal of `Z`, and `c` has the lifting property for the restriction of `L`. -/
private theorem exists_sectionsLiftAfterPower_baseLevel {Z X : Scheme.{u}} (t : Z ⟶ X)
    [IsClosedImmersion t] [CompactSpace X] [X.IsSeparated] (L : X.Modules)
    [IsInvertibleModule X L] (i : ℕ) :
    ∃ c : Z ⟶ PowerFiltration.baseLevel t i, IsThickening c ∧
      SectionsLiftAfterPower c (DCAG.AmpleLocallyClosed.pullbackModule
        (PowerFiltration.baseInclusion t i) L) ∧ c ≫ PowerFiltration.baseInclusion t i = t := by
  induction i with
  | zero =>
    have := PowerFiltration.baseInitialMap_isIso t inferInstance
    exact ⟨PowerFiltration.baseInitialMap t, isThickening_of_isIso _,
      sectionsLiftAfterPower_of_isIso _ _, PowerFiltration.baseInitialMap_comp_inclusion t⟩
  | succ i ih =>
    obtain ⟨c, hc, hL, hct⟩ := ih
    have hstep := PowerFiltration.baseStep_firstOrder t i
    have : CompactSpace (PowerFiltration.baseLevel t (i + 1)) :=
      QuasiCompact.compactSpace_of_compactSpace (PowerFiltration.baseInclusion t (i + 1))
    have : (PowerFiltration.baseLevel t (i + 1)).IsSeparated := by
      constructor
      rw [← Limits.terminal.comp_from (PowerFiltration.baseInclusion t (i + 1))]
      infer_instance
    refine ⟨c ≫ PowerFiltration.baseStep t i, isThickening_comp hc hstep.isThickening,
      sectionsLiftAfterPower_comp hc _ (sectionsLiftAfterPower_congr c ?_ hL)
        (sectionsLiftAfterPower_of_isFirstOrderThickening _ hstep _), ?_⟩
    · exact DCAG.RelativeAmpleBaseChange.pullbackModuleCongr
          (PowerFiltration.baseStep_comp_inclusion t i).symm L ≪≫
        DCAG.RelativeAmpleBaseChange.pullbackModuleCompIso (PowerFiltration.baseStep t i)
          (PowerFiltration.baseInclusion t (i + 1)) L
    · rw [Category.assoc, PowerFiltration.baseStep_comp_inclusion, hct]

/-- The lifting property for a thickening of finite order of a quasi-compact separated scheme. -/
theorem sectionsLiftAfterPower_of_isFiniteOrderThickening {Z X : Scheme.{u}} {t : Z ⟶ X}
    (ht : IsFiniteOrderThickening t) [CompactSpace X] [X.IsSeparated] (L : X.Modules)
    [IsInvertibleModule X L] : SectionsLiftAfterPower t L := by
  obtain ⟨_, n, hn⟩ := ht
  obtain ⟨c, hc, hL, hct⟩ := exists_sectionsLiftAfterPower_baseLevel t L n
  have := PowerFiltration.baseInclusion_isIso t hn
  have h := sectionsLiftAfterPower_comp (b := PowerFiltration.baseInclusion t n) hc L hL
    (sectionsLiftAfterPower_of_isIso _ _)
  rwa [hct] at h

/-- The lifting property for a surjective closed immersion of a quasi-compact scheme into a
separated locally Noetherian scheme. -/
theorem sectionsLiftAfterPower_of_isLocallyNoetherian {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [Surjective i] [IsLocallyNoetherian X] [CompactSpace Z]
    [X.IsSeparated] (L : X.Modules) [IsInvertibleModule X L] : SectionsLiftAfterPower i L :=
  have hi : IsThickening i := ⟨inferInstance, Surjective.surj⟩
  have : CompactSpace X := hi.homeomorph.compactSpace
  sectionsLiftAfterPower_of_isFiniteOrderThickening (isFiniteOrderThickening_of_isThickening hi) L

/-- A scheme with an ample invertible module is separated ([Stacks Project, Tag 01PY]). -/
theorem isSeparated_of_isAmple {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]
    (h : DCAG.Ample.IsAmple X L) : X.IsSeparated :=
  ((DCAG.AmpleBridge.isAmple_iff_isAmple X L).mp h).isSeparated

/-- Let `i : Z ⟶ X` be a surjective closed immersion into a locally Noetherian scheme.  If `i^* L`
is ample, then `L` is ample ([Stacks Project, Tag 09MS]). -/
theorem isAmple_of_isAmple_modulePullback {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [Surjective i] [IsLocallyNoetherian X] (L : X.Modules) [IsInvertibleModule X L]
    (h : DCAG.Ample.IsAmple Z ((modulePullback i.toLRSHom.toShHom).obj L)) :
    DCAG.Ample.IsAmple X L := by
  have : CompactSpace Z := h.compactSpace
  have : Z.IsSeparated := isSeparated_of_isAmple _ h
  have : X.IsSeparated := Scheme.isSeparated_of_surjective_universallyClosed i
  exact DCAG.AmpleSurjectiveThickening.isAmple_of_isAmple_modulePullback i L
    (sectionsLiftAfterPower_of_isLocallyNoetherian i L) h

end DCAG.TwistedThickeningLift

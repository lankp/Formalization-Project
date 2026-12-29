/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/SectionsLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TwistedThickeningLift.FirstOrder
public import SchemeTheory.CohomologyOfSchemes.AmpleThickeningDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.AmpleSurjectiveThickening.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent

/-!
# The cohomological lift of Stacks Tag 09MS, discharged

`DCAG.AmpleClosedImmersion.SectionsLiftAfterPower i L` asks that every global section `t` of a
positive tensor power of `i^* L` with affine nonvanishing locus have a power lifting to `X`, in
the sense that some global section `T` of a positive tensor power of `L` has
`i^{-1}(X_T) = Z_t`. It is the one input the converse of [Stacks Project, Tag 09MS] needed in this
repository.

* For a **first-order** thickening of a quasi-compact separated scheme this is
  `DCAG.TwistedThickeningLift.exists_preimage_nonvanishingLocus_eq`, transported to the tensor
  powers the property is stated with.
* For a thickening of a quasi-compact separated **locally Noetherian** scheme, the dévissage
  along the powers of the ideal sheaf
  (`DCAG.AmpleThickeningDevissage.sectionsLiftAfterPower_of_isThickening_of_isLocallyNoetherian`)
  reduces it to the first-order case.
* Hence the converse of [Stacks Project, Tag 09MS] holds with **no extra hypothesis**:
  `DCAG.TwistedThickeningLift.isAmple_of_isAmple_modulePullback`. Separatedness of `X` is not
  assumed: `Z` is separated because `i^* L` is ample ([Stacks Project, Tag 01PY]), and `X` then is
  by [Stacks Project, Tag 09MQ], `i` being surjective and universally closed.

No `stacks` attribute is attached here: [Stacks Project, Tag 09MS] is registered elsewhere, and the
converse below is consumed by the proof of [Stacks Project, Tag 09MW].

## Main results

* `DCAG.TwistedThickeningLift.sectionsLiftAfterPower_of_isFirstOrderThickening`.
* `DCAG.TwistedThickeningLift.sectionsLiftAfterPower_of_isLocallyNoetherian`.
* `DCAG.TwistedThickeningLift.isAmple_of_isAmple_modulePullback`: if `i : Z ⟶ X` is a surjective
  closed immersion onto a locally Noetherian scheme and `i^* L` is ample, then `L` is ample.

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
* [Stacks Project, Tag 09MQ](https://stacks.math.columbia.edu/tag/09MQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample (IsInvertibleModule tensorPowModule)
open DCAG.AmpleClosedImmersion (SectionsLiftAfterPower)

universe u

namespace DCAG.TwistedThickeningLift

/-- **The cohomological lift for a first-order thickening of a quasi-compact separated scheme.** -/
theorem sectionsLiftAfterPower_of_isFirstOrderThickening {S S' : Scheme.{u}} (m : S ⟶ S')
    (hm : DCAG.Thickenings.IsFirstOrderThickening m) [CompactSpace S'] [S'.IsSeparated]
    (N : S'.Modules) [IsInvertibleModule S' N] : SectionsLiftAfterPower m N := by
  have : IsClosedImmersion m := hm.1
  intro n hn t haff
  let eX : ∀ k : ℤ, pow N k ≅ tensorPowModule S' N k := fun k =>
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
  refine ⟨n * k, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    (eX _).hom.app ⊤ T, Opens.ext ?_⟩
  change m.base ⁻¹' DCAG.Ample.nonvanishingLocus _ ((eX _).hom.app ⊤ T) =
    DCAG.Ample.nonvanishingLocus _ t
  rw [DCAG.Ample.nonvanishingLocus_congr, hT, hs]

/-- **The cohomological lift for a thickening of a quasi-compact separated locally Noetherian
scheme.** The dévissage reduces it to the first-order case. -/
theorem sectionsLiftAfterPower_of_isLocallyNoetherian {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [Surjective i] [IsLocallyNoetherian X] [CompactSpace Z]
    [X.IsSeparated] (L : X.Modules) [IsInvertibleModule X L] : SectionsLiftAfterPower i L :=
  DCAG.AmpleThickeningDevissage.sectionsLiftAfterPower_of_isThickening_of_isLocallyNoetherian
    (fun _ _ m hm _ _ N _ => sectionsLiftAfterPower_of_isFirstOrderThickening m hm N)
    ⟨inferInstance, Surjective.surj⟩ L

/-- **A scheme carrying an ample invertible module is separated** ([Stacks Project, Tag 01PY]),
read at `DCAG.Ample.IsAmple`. -/
theorem isSeparated_of_isAmple {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]
    (h : DCAG.Ample.IsAmple X L) : X.IsSeparated :=
  ((DCAG.AmpleBridge.isAmple_iff_isAmple X L).mp h).isSeparated

/-- **The converse of [Stacks Project, Tag 09MS], with no extra hypothesis.** If `i : Z ⟶ X` is a
surjective closed immersion onto a locally Noetherian scheme and `i^* L` is ample, then `L` is
ample. The source assumes `X` Noetherian; local Noetherianness suffices, quasi-compactness of `X`
following from that of `Z`. -/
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

end

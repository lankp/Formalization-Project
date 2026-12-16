import FourierMukai.Scheme.NeemanSmallApproximationM3
import FourierMukai.Scheme.NeemanSmallAisleGenerationM3
import FourierMukai.Scheme.AffineCompactness
import FourierMukai.Scheme.AffineSpaltenstein
import FourierMukai.Scheme.NeemanPreferred
import FourierMukai.Scheme.PaperGeneratorM5
import FourierMukai.Scheme.PerfectCompactThick
import FourierMukai.WeakApproximability.ZeroDetectingGenerator

/-!
# The regular-generator affine Neeman endpoint

This module constructs weak approximation data with the paper's zero-detection
condition, using `PaperM2.PaperWeakApproximationData`.  It deliberately does
not construct `RelativeWeakApprox.WeakApproximationData`: its `IsGenerator` field is false
for the regular module over the integers.

Both the large-Hom and small-Hom affine data have the standard `t`-structure,
regular generator and bound one.  In the large-Hom model compactness remains
an explicit argument.  In the small-Hom model it is discharged by
`AffineCompactness`; the canonical Spaltenstein replacement yields both weak
approximability and preferred-class membership from a commutative ring alone.
Compact-to-perfect enters only the separate comparison `affine_regularGenerator_package`
(as `CompactToPerfectInput`, a proved interface).  The small-Hom comparisons
`small_compact_iff_smallPerf` and `small_affine_regularGenerator_package` are in
`Scheme/Neeman32Inputs.lean`, where they take Stacks 09SR.
-/

@[expose] public section

namespace RelativeFM.AffineNeemanEndpointM3

open RelativeFM RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u

noncomputable section

section LargeAffine

attribute [local instance] HasDerivedCategory.standard

/-- Standard regular-generator paper weak approximation data on `D(A-Mod)`.
Compactness of `A[0]` is the only argument; no compact-perfect comparison or
morphism-separation hypothesis is used. -/
noncomputable def regularModulePaperData (A : Type u) [CommRing A]
    (hAc : IsCompactAb (ringObject A)) :
    PaperM2.PaperWeakApproximationData (AffineD A) where
  G := ringObject A
  t := AffineD.standardTStructure A
  A := 1
  isWeakApproximationData.A_pos := by omega
  isWeakApproximationData.G_compact := hAc
  isWeakApproximationData.G_paperGenerates :=
    NeemanGeneratorM5.Paper.Modules.ringObject_isPaperGenerator A
  isWeakApproximationData.G_mem_le :=
    NeemanGeneratorM5.ringObject_mem_standard_le_of_nonneg A (by omega)
  isWeakApproximationData.hom_vanishing := by
    intro Y hY f
    exact NeemanGeneratorM5.ringObject_hom_zero_of_standard_le_neg_of_pos A
      (by omega) hY f
  isWeakApproximationData.exists_triangle := NeemanApproximation.M3.exists_approximation_triangle A

end LargeAffine

/-- The small-Hom version has exactly the same six mathematical fields.  The
replacement data construct the derived-category instance.  Compactness is
a theorem of `AffineCompactness`, so there is no compactness hypothesis. -/
noncomputable def smallRegularModulePaperData (A : Type u) [CommRing A]
    (H : AffineSpaltensteinInput A) :
    PaperM2.PaperWeakApproximationData (SmallAffineD A H) where
  G := smallRingObject A H
  t := NeemanGeneratorM5.smallStandardTStructure A H
  A := 1
  isWeakApproximationData.A_pos := by omega
  isWeakApproximationData.G_compact := NeemanM1.smallRingObject_isCompactAb A H
  isWeakApproximationData.G_paperGenerates :=
    NeemanGeneratorM5.Paper.smallRingObject_isPaperGenerator A H
  isWeakApproximationData.G_mem_le :=
    NeemanGeneratorM5.smallRingObject_mem_standard_le_of_nonneg A H (by omega)
  isWeakApproximationData.hom_vanishing := by
    intro Y hY f
    exact NeemanGeneratorM5.smallRingObject_hom_zero_of_standard_le_neg_of_pos A H
      (by omega) hY f
  isWeakApproximationData.exists_triangle :=
    NeemanApproximation.SmallM3.exists_approximation_triangle A H

/-- Unconditional small-Hom affine weak approximability with the standard
`t`-structure, regular zero-detecting generator and bound one. -/
theorem smallRegularModule_satisfiesPaperWA (A : Type u) [CommRing A]
    (H : AffineSpaltensteinInput A) :
    PaperM2.SatisfiesPaperWA (SmallAffineD A H) :=
  ⟨smallRegularModulePaperData A H⟩

/-- The standard small-Hom `t`-structure belongs to Neeman's preferred class,
unconditionally: its generator is compact, detects zero and generates the aisle. -/
theorem smallRegularModule_preferred (A : Type u) [CommRing A]
    (H : AffineSpaltensteinInput A) :
    NeemanPreferredM6.InPreferredClass (NeemanGeneratorM5.smallStandardTStructure A H) :=
  NeemanPreferredM6.inPreferredClass_of_compactlyGenerated _ _
    (NeemanM1.smallRingObject_isCompactAb A H)
    (NeemanGeneratorM5.Paper.smallRingObject_isPaperGenerator A H)
    (NeemanSmallAisleGenerationM3.smallStandard_le_zero_eq_coprod A H)

end

end RelativeFM.AffineNeemanEndpointM3

#print axioms RelativeFM.AffineNeemanEndpointM3.regularModulePaperData
#print axioms RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData
#print axioms RelativeFM.AffineNeemanEndpointM3.smallRegularModule_satisfiesPaperWA
#print axioms RelativeFM.AffineNeemanEndpointM3.smallRegularModule_preferred

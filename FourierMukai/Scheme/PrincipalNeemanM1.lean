import FourierMukai.Scheme.PrincipalH0CoverM1

/-!
# Principal affine supported Neeman weak approximability

No Stacks input is used.  The only remaining argument is compactness of the
ambient regular module in the large-Hom model.  Supported compactness, zero
detection, the unshifted interval bound and the supported `H⁰` cover are all
constructed.
-/

@[expose] public section

namespace RelativeFM.PrincipalNeemanM1

open Ideal (fg_span_singleton)
open Dualizing (derivedPowerTorsionProperty PowerTorsionDerivedCategory)

open RelativeFM RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeFM.SupportedAisleM6.Koszul

universe u

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Principal supported paper weak approximation data. -/
noncomputable def paperData (A : Type u) [CommRing A] (f : A)
    (hAc : IsCompactAb (ringObject A)) :
    PaperM2.PaperWeakApproximationData (PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f})
        (fg_span_singleton f)) :=
  AffineSupportedBaseM1.koszulSupportedPaperDataOfH0Cover' A f hAc
    (PrincipalH0CoverM1.principalSupportedH0Cover A f)

/-- Principal supported Neeman weak approximability, with regular-module
compactness as its sole argument. -/
theorem satisfiesPaperWA (A : Type u) [CommRing A] (f : A)
    (hAc : IsCompactAb (ringObject A)) :
    PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f})
        (fg_span_singleton f)) :=
  ⟨paperData A f hAc⟩

end

end RelativeFM.PrincipalNeemanM1

#print axioms RelativeFM.PrincipalNeemanM1.paperData
#print axioms RelativeFM.PrincipalNeemanM1.satisfiesPaperWA

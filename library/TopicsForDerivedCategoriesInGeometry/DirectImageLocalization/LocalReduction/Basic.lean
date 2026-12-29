/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.CompletionStrictHenselization
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
import Preliminaries.Tags.Attribute
import SchemeTheory.TopologiesOnSchemes.HenselizationSize
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AlgebraSpectra
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.CompletedHenselization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.RegularBase

/-!
# Reduction of property (FF) to complete local rings

Property (EQ) implies property (FF), and both depend only on the ring up to isomorphism.  A regular
local ring has property (EQ).  A
Noetherian local ring has property (FF) if the completion of the strict henselization of its
completion has it.

## Main results

* `HasFullyFaithfulDirectImages.of_ringEquiv`, `HasEquivalenceDirectImages.of_ringEquiv`: invariance
  under isomorphisms of rings.
* `hasEquivalenceDirectImages_of_isRegularLocalRing`: regular local rings.
* `HasFullyFaithfulDirectImages.of_completion_strictHenselization`: the reduction, in the namespace
  `DCAG.DirectImageLocalization`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 5.8 and
  Proposition 5.9.

## Tags

completion, strict henselization, derived direct image, fully faithful, local ring
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Property (EQ) implies property (FF). -/
theorem HasEquivalenceDirectImages.hasFullyFaithfulDirectImages {A : Type u} [CommRing A]
    (h : HasEquivalenceDirectImages B S hS A) : HasFullyFaithfulDirectImages B S hS A :=
  fun _ e _ g hT hg _ hx hY hu ↦ have := h e g hT hg hx hY hu; ⟨inferInstance, inferInstance⟩

/-- **Remark 5.8** (`rem:ff-supported-isomorphism`), property (FF): it passes to isomorphic rings.

Source statement: "Let $A$ be a Noetherian local ring. Properties $(\textrm{FF})$ and
$(\textrm{EQ})$ depend only on the isomorphism class of $A$." -/
@[paper Lan26m "rem:ff-supported-isomorphism" "(FF)"]
theorem HasFullyFaithfulDirectImages.of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasFullyFaithfulDirectImages B S hS A) :
    HasFullyFaithfulDirectImages B S hS A' :=
  fun _ e ↦ h (e ≪≫ Scheme.Spec.mapIso E.toCommRingCatIso.op)

/-- **Remark 5.8** (`rem:ff-supported-isomorphism`), property (EQ): it passes to isomorphic rings.

Source statement: "Let $A$ be a Noetherian local ring. Properties $(\textrm{FF})$ and
$(\textrm{EQ})$ depend only on the isomorphism class of $A$." -/
@[paper Lan26m "rem:ff-supported-isomorphism" "(EQ)"]
theorem HasEquivalenceDirectImages.of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasEquivalenceDirectImages B S hS A) :
    HasEquivalenceDirectImages B S hS A' :=
  fun _ e ↦ h (e ≪≫ Scheme.Spec.mapIso E.toCommRingCatIso.op)

/-- **Proposition 5.9 (1)** (`prop:local-reduction-regular`): a regular local ring has property
(EQ).

Source statement: "Let $A$ be a Noetherian local ring. Then [...] if $A$ is regular, then $A$ has
property $(\textrm{EQ})$."

This is Lemma 4.6 for the closed subset consisting of the closed point. -/
@[paper Lan26m "prop:local-reduction-regular"]
theorem hasEquivalenceDirectImages_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] : HasEquivalenceDirectImages B S hS A := by
  intro T e Y g hT hg x hx _ hu
  have : IsAffine ((toScheme B S hS).obj T) := .of_isIso e.hom
  have : IsRegularLocalRing Γ((toScheme B S hS).obj T, ⊤) :=
    .of_ringEquiv (functionsEquiv e)
  exact isEquivalence_quotientPush_of_isRegularLocalRing hT hg hu hx

/-- **Proposition 5.9 (2)** (`prop:local-reduction-complete`): a Noetherian local ring `R` has
property (FF) if the completion of the strict henselization `A` of its completion has it.

Source statement: "Let $A$ be a Noetherian local ring. Then [...] if
$\widehat{(\widehat{A})^{\textrm{sh}}}$ has property $(\textrm{FF})$, then so does $A$."

The hypothesis is not empty: if the site contains `Spec R`, it contains the spectrum of the
completed strict henselization, by
`AlgebraicGeometry.BigFppfSite.contains_spec_adicCompletion_of_isHenselization`. -/
@[paper Lan26m "prop:local-reduction-complete"]
theorem HasFullyFaithfulDirectImages.of_completion_strictHenselization {R A : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    (h : HasFullyFaithfulDirectImages B S hS (AdicCompletion (maximalIdeal A) A)) :
    HasFullyFaithfulDirectImages B S hS R := by
  intro T e Y g hT hg x hx hY hu
  let Rc := AdicCompletion (maximalIdeal R) R
  have : Algebra.IsAlgebraic (ResidueField Rc) K :=
    have := IsSepClosure.separable (k := ResidueField Rc) (K := K); inferInstance
  have hR : B.Contains (Spec (.of R)) := (Scheme.size_congr e).symm.trans_lt T.left.property
  have hA := B.contains_spec_adicCompletion_of_isHenselization hR K A
  have : IsNoetherianRing A := isNoetherianRing_of_isHenselization (A := Rc) K
  let := ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
    ((algebraMap Rc A).comp (algebraMap R Rc))).toAlgebra
  have hc := toScheme_map_specAlgHom e hA
  obtain ⟨x', hx'⟩ := exists_isClosedPt (specAlgIso e hA)
  obtain ⟨hT', -, hp, hu', hY'⟩ :=
    isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization K hc hg hu
  exact full_and_faithful_quotientPush_of_completion_strictHenselization K hc hg hu hT hT' hp hx hx'
    (h (specAlgIso e hA) _ hT' hp hx' (hY' hY) hu')

end DCAG.DirectImageLocalization

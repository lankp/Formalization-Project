/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Defs
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme
public import StacksFrontier.RingTheory.Regular.RegularRingHom
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Regular
import FourierMukai.ForStacks.RingTheory.Dualizing.RegularBaseChange
import StacksFrontier.AlgebraicGeometry.Duality.DualizingComplexModelTransport
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexSyntomicDescent
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.ProperOverLocalBase
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularMorphism.Characterization
import StacksFrontier.Homology.DerivedCategory.Bridge.Pullback

/-!
# The pullback of a dualizing complex along a regular local homomorphism

Let $S \to S'$ be a regular local homomorphism of Noetherian local rings and
$p \colon \operatorname{Spec}(S') \to \operatorname{Spec}(S)$ the corresponding morphism.  If
$\omega$ is a dualizing complex on $\operatorname{Spec}(S)$, then $\mathbf{L}p^*\omega$ is a
dualizing complex on $\operatorname{Spec}(S')$: this is the statement about rings, read on the
associated sheaves.

## Main results

* `Stacks.Duality.isDualizingComplex_pullbackQCoh_specMap_of_isRegularRingHom`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.33.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01I9, 0A86, 0A87.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Stacks.Duality

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The case of affine schemes with local rings of global sections, in the standard model of the
derived category. -/
private theorem isDualizingComplex_derivedPullback_of_isRegularRingHom {X Y : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocalRing Γ(X, ⊤)]
    [IsLocalRing Γ(Y, ⊤)] (f : X ⟶ Y) [Flat f] (h : ⊤ ≤ f ⁻¹ᵁ ⊤) [IsLocalHom (f.appLE ⊤ ⊤ h).hom]
    (hf : IsRegularRingHom (f.appLE ⊤ ⊤ h).hom) {K : DerivedCategory Y.Modules}
    (hK : IsDualizingComplex K) : IsDualizingComplex
      ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        f.toLRSHom.toShHom).obj K) := by
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := hK ⊤ (isAffineOpen_top Y)
  exact isDualizingComplex_of_isTildeModelOn_top (hM.derivedExtensionScalars_of_isRegularRingHom hf)
    ⟨Scheme.Modules.restrictedDerivedPullbackModelIso f (isAffineOpen_top Y) (isAffineOpen_top X) h
      K M e⟩

end Standard

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- Let $S \to S'$ be a regular local homomorphism of Noetherian local rings.  The derived pullback
to $\operatorname{Spec}(S')$ of a dualizing complex on $\operatorname{Spec}(S)$ is a dualizing
complex.  This is the first step in the proof of [Lan26m, Lemma 9.33 (2)]. -/
theorem isDualizingComplex_pullbackQCoh_specMap_of_isRegularRingHom {S S' : CommRingCat.{u}}
    [IsNoetherianRing S] [IsNoetherianRing S'] [IsLocalRing S] [IsLocalRing S'] (φ : S ⟶ S')
    [IsLocalHom φ.hom] (hφ : IsRegularRingHom φ.hom) {ω : quasiCoherentDerivedCategory (Spec S)}
    (hω : IsDualizingComplex ω.obj) :
    IsDualizingComplex ((pullbackQCoh (Spec.map φ)).obj ω).obj := by
  let p := Spec.map φ
  let e := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  let e' := (Scheme.ΓSpecIso S').commRingCatIsoToRingEquiv
  have : IsLocalRing Γ(Spec S, ⊤) := e.symm.isLocalRing
  have : IsLocalRing Γ(Spec S', ⊤) := e'.symm.isLocalRing
  have h : (⊤ : (Spec S').Opens) ≤ p ⁻¹ᵁ ⊤ := (Scheme.Hom.preimage_top _).ge
  have hp : p.IsRegular := (isRegular_specMap_iff φ).2 hφ
  have hreg : IsRegularRingHom (p.appLE ⊤ ⊤ h).hom :=
    ((p.regular_tfae fun y ↦ isLocallyNoetherian_fiber _ y).out 1 3 rfl rfl).1 hp ⊤
      (isAffineOpen_top _) ⊤ (isAffineOpen_top _) h
  have : Flat p := Flat.SpecMap_iff.2 hφ.1
  have : IsLocalHom (p.appLE ⊤ ⊤ h).hom := by
    have hc : p.appLE ⊤ ⊤ h = (Scheme.ΓSpecIso S).hom ≫ φ ≫ (Scheme.ΓSpecIso S').inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← Scheme.ΓSpecIso_naturality]
      exact congrArg (· ≫ _) p.app_eq_appLE.symm
    rw [hc]
    infer_instance
  let E := Scheme.Modules.derivedModelEquiv (Spec S)
  let K := E.inverse.obj ω.obj
  let i : E.functor.obj K ≅ ω.obj := E.counitIso.app ω.obj
  have hK := IsDualizingComplex.standard_of_locallySmall (isDualizingComplex_of_iso i.symm hω)
  exact isDualizingComplex_of_iso
    ((StacksDraft.DerivedModel.schemeDerivedPullbackStandardModelEquivIso p).app K ≪≫
      (derivedPullback p).mapIso i)
    (isDualizingComplex_derivedPullback_of_isRegularRingHom p h hreg hK).locallySmall_of_standard

end Stacks.Duality

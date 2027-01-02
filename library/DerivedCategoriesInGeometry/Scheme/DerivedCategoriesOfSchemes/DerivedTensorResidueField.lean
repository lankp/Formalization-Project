/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapMate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.CohomologyOfSheaves.StalkAdicHomologyBridge
public import Preliminaries.DerivedCategories.Modules.FreeOfFibre
public import Preliminaries.DerivedCategories.Modules.KunnethField
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorBaseChange

/-!
# Derived tensor products at the residue field of a point

Let $p \colon W \to Y$ be a morphism of schemes, $v$ a point of $W$, $E$ a complex on $W$ and
$\omega$ a complex on $Y$.  The derived fibre of
$E \otimes^{\mathbf{L}} \mathbf{L}p^*\omega$ at $v$ is the derived tensor product over $\kappa(v)$
of the derived fibre of $E$ at $v$ and the derived base change of $\omega_{p(v)}$ to $\kappa(v)$.
The Künneth formula over $\kappa(v)$ then allows to compare the stalks of two complexes $\omega_1$
and $\omega_2$ whose twists of $E$ are isomorphic.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_residueField_twist_iso`: the derived fibre of a twist.
* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedStalk_iso_shift_of_twist_iso`: if the twists of
  $E$ by $\omega_1$ and $\omega_2$ are isomorphic, $v \in \operatorname{Supp}(E)$ and
  $(\omega_1)_{p_1(v)}$ is free of rank one in a single degree, then so is $(\omega_2)_{p_2(v)}$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars
  (derivedExtensionScalarsRegularIso totalDerivedExtensionScalars)
open RingTheory.TorIndependence (totalDerivedExtensionScalarsCompOfEq)
open DCAG.PseudoCoherence (IsPseudoCoherent)
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DerivedCategory

/-- Derived extension of scalars along $R \to S$ carries $R[n]$ to $S[n]$. -/
theorem nonempty_extendScalars_self_shift_iso {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℤ) :
    Nonempty ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj
        (((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦n⟧) ≅
      ((singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S))⟦n⟧) := by
  let := (totalDerivedExtensionScalars.{u, u, u} f).commShift
  exact ⟨((totalDerivedExtensionScalars.{u, u, u} f).functor.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (derivedExtensionScalarsRegularIso f)⟩

/-- For $P$ in $D(R)$, the derived tensor product of $P$ with $R[n]$ is $P[n]$. -/
theorem nonempty_derivedTensor_self_shift_iso {R : Type u} [CommRing R] (P : DerivedCat R) (n : ℤ) :
    Nonempty (((canonicalDerivedTensorProductFunctor R).obj P).obj
        (((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦n⟧) ≅ P⟦n⟧) :=
  ⟨(((canonicalDerivedTensorProduct R).tensor.obj P).commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (derivedTensorProductRightUnitorIso P)⟩

/-- A pseudo-coherent complex of vector spaces is bounded above with cohomology of finite
dimension. -/
theorem exists_isLE_and_finite_homology_of_isPseudoCoherent {K : Type u} [Field K]
    {P : DerivedCat K}
    (hP : IsPseudoCoherent P) : ∃ a : ℤ, P.IsLE a ∧
      ∀ i, Module.Finite K ((homologyFunctor (ModuleCat.{u} K) i).obj P) := by
  obtain ⟨⟨a, ha⟩, h⟩ :=
    (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology P 0 K).2.1.1 hP
  exact ⟨a, (isLE_iff P a).2 ha, h⟩

end DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {W Y : Scheme.{u}}

/-- The derived fibre of $E \otimes^{\mathbf{L}} \mathbf{L}p^*\omega$ at $v$ is
$(E_v \otimes^{\mathbf{L}} \kappa(v)) \otimes^{\mathbf{L}}_{\kappa(v)}
(\omega_{p(v)} \otimes^{\mathbf{L}} \kappa(v))$. -/
theorem nonempty_residueField_twist_iso (p : W ⟶ Y) (v : W) (E : DerivedCategory W.Modules)
    (ω : DerivedCategory Y.Modules) :
    Nonempty ((totalDerivedExtensionScalars.{u, u, u}
        (IsLocalRing.residue (W.presheaf.stalk v))).functor.obj
          ((derivedStalkFunctor v).obj
            (((derivedTensor W).flip.obj ((derivedPullback p).obj ω)).obj E)) ≅
      ((canonicalDerivedTensorProductFunctor _).obj ((totalDerivedExtensionScalars.{u, u, u}
        (IsLocalRing.residue (W.presheaf.stalk v))).functor.obj
          ((derivedStalkFunctor v).obj E))).obj
          ((totalDerivedExtensionScalars.{u, u, u} ((IsLocalRing.residue
            (W.presheaf.stalk v)).comp (p.stalkMap v).hom)).functor.obj
              ((derivedStalkFunctor (p v)).obj ω))) := by
  let D := totalDerivedExtensionScalars.{u, u, u} (IsLocalRing.residue (W.presheaf.stalk v))
  let T := (canonicalDerivedTensorProductFunctor (IsLocalRing.ResidueField (W.presheaf.stalk v)))
  exact ⟨D.functor.mapIso (derivedStalkTensorIso W v E ((derivedPullback p).obj ω)) ≪≫
    (RingTheory.TorProducts.derivedTensorBaseChangeIso _ D _ _).symm ≪≫
    (T.obj _).mapIso (D.functor.mapIso ((derivedPullbackStalkIso p v).app ω) ≪≫
      (totalDerivedExtensionScalarsCompOfEq (p.stalkMap v).hom
        (IsLocalRing.residue (W.presheaf.stalk v)) _ rfl).app _)⟩

/-- The stalk of a pseudo-coherent complex on a Noetherian scheme is pseudo-coherent. -/
theorem isPseudoCoherent_derivedStalk [IsNoetherian Y] {ω : DerivedCategory Y.Modules}
    (hω : RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) ω) (y : Y) :
    IsPseudoCoherent ((derivedStalkFunctor y).obj ω) := by
  have h := (isPseudoCoherent_iff_boundedAbove_coherent_homology Y
      ⟨ω, isQuasicoherentDerived_of_isPseudoCoherent Y ω hω⟩).1 hω
  obtain ⟨b, hb⟩ := h.1
  refine isPseudoCoherent_derivedStalk_of_finite_stalk_homology y ω ⟨b, hb⟩ fun j ↦ ?_
  have := (h.2 j).isFiniteType
  exact DCAG.StalkFiniteType.finite_stalk ((DerivedCategory.homologyFunctor Y.Modules j).obj ω) y

/-- **Cancellation at a point of the support.**  Let $p_1 \colon W \to Y_1$ and
$p_2 \colon W \to Y_2$ be morphisms of Noetherian schemes, $E$, $\omega_1$ and $\omega_2$
pseudo-coherent complexes on $W$, $Y_1$ and $Y_2$ with
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\omega_1 \cong
E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\omega_2$, and $v$ a point of $\operatorname{Supp}(E)$.  If
$(\omega_1)_{p_1(v)} \cong \mathcal{O}_{Y_1, p_1(v)}[n]$, then
$(\omega_2)_{p_2(v)} \cong \mathcal{O}_{Y_2, p_2(v)}[n]$. -/
theorem nonempty_derivedStalk_iso_shift_of_twist_iso {Y₁ Y₂ : Scheme.{u}} [IsNoetherian W]
    [IsNoetherian Y₂] (p₁ : W ⟶ Y₁) (p₂ : W ⟶ Y₂) {E : DerivedCategory W.Modules}
    {ω₁ : DerivedCategory Y₁.Modules} {ω₂ : DerivedCategory Y₂.Modules}
    (hE : RingedSpace.IsPseudoCoherent (X := W.toRingedSpace) E)
    (hω₂ : RingedSpace.IsPseudoCoherent (X := Y₂.toRingedSpace) ω₂)
    (t : ((derivedTensor W).flip.obj ((derivedPullback p₁).obj ω₁)).obj E ≅
      ((derivedTensor W).flip.obj ((derivedPullback p₂).obj ω₂)).obj E)
    {v : W} (hv : v ∈ derivedSupp E) (n : ℤ)
    (e : (derivedStalkFunctor (p₁ v)).obj ω₁ ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (Y₁.presheaf.stalk (p₁ v)) (Y₁.presheaf.stalk (p₁ v))))⟦n⟧) :
    Nonempty ((derivedStalkFunctor (p₂ v)).obj ω₂ ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (Y₂.presheaf.stalk (p₂ v)) (Y₂.presheaf.stalk (p₂ v))))⟦n⟧) := by
  let r := IsLocalRing.residue (W.presheaf.stalk v)
  let D := totalDerivedExtensionScalars.{u, u, u} r
  let D₁ := totalDerivedExtensionScalars.{u, u, u} (r.comp (p₁.stalkMap v).hom)
  let D₂ := totalDerivedExtensionScalars.{u, u, u} (r.comp (p₂.stalkMap v).hom)
  let P := D.functor.obj ((derivedStalkFunctor v).obj E)
  let Q := D₂.functor.obj ((derivedStalkFunctor (p₂ v)).obj ω₂)
  let T := (canonicalDerivedTensorProductFunctor (IsLocalRing.ResidueField (W.presheaf.stalk v)))
  obtain ⟨i₁⟩ := nonempty_residueField_twist_iso p₁ v E ω₁
  obtain ⟨i₂⟩ := nonempty_residueField_twist_iso p₂ v E ω₂
  obtain ⟨s⟩ := DerivedCategory.nonempty_extendScalars_self_shift_iso
    (r.comp (p₁.stalkMap v).hom) n
  obtain ⟨c⟩ := DerivedCategory.nonempty_derivedTensor_self_shift_iso P n
  have hEv := isPseudoCoherent_derivedStalk hE v
  have hωv := isPseudoCoherent_derivedStalk hω₂ (p₂ v)
  obtain ⟨a, ha, hPf⟩ := DerivedCategory.exists_isLE_and_finite_homology_of_isPseudoCoherent
    (DCAG.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj D hEv)
  obtain ⟨b, hb, hQf⟩ := DerivedCategory.exists_isLE_and_finite_homology_of_isPseudoCoherent
    (DCAG.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj D₂ hωv)
  have hEf := ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    ((derivedStalkFunctor v).obj E) 0 (W.presheaf.stalk v)).2.1.1 hEv).2
  have hP0 : ¬ IsZero P := fun h ↦ (mem_derivedSupp_iff_not_isZero_derivedStalk E v).1 hv
    (DerivedCategory.isZero_of_isZero_extendScalars_field r hEf h)
  obtain ⟨q⟩ := DerivedCategory.nonempty_iso_single_of_derivedTensor_iso_shift P Q a b n ha hb hPf
    hQf hP0 (i₂.symm ≪≫ (D.functor.mapIso ((derivedStalkFunctor v).mapIso t)).symm ≪≫ i₁ ≪≫
      (T.obj P).mapIso (D₁.functor.mapIso e ≪≫ s) ≪≫ c)
  obtain ⟨g⟩ := DerivedCategory.nonempty_iso_single_of_extendScalars_field _ hωv (-n) q
  exact ⟨g ≪≫ (((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by lia)).app _).symm⟩

end AlgebraicGeometry.Scheme.Modules

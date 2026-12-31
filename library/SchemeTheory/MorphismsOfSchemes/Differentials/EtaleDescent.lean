/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/EtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.RingTheory.Etale.Kaehler
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Vanishing of relative differentials descends along étale surjections

## Main results

* `AlgebraicGeometry.isZero_relativeDifferentials_of_surjective_etale`: if `f : X' ⟶ X` is étale and
  surjective and `Ω_{X'/Y} = 0`, then `Ω_{X/Y} = 0`.

## References

* [Stacks Project, Tag 02HM](https://stacks.math.columbia.edu/tag/02HM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Formally étale and formally unramified ring maps -/

/-- Let `B` be formally étale and faithfully flat over `A`. If `B` is formally unramified over `R`,
then `A` is formally unramified over `R`. -/
@[ega "IV 17.7.7" "special case"]
theorem Algebra.formallyUnramified_of_faithfullyFlat_formallyEtale {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] [Module.FaithfullyFlat A B]
    (h : Algebra.FormallyUnramified R B) : Algebra.FormallyUnramified R A :=
  have : Subsingleton (Ω[B⁄R]) := h.subsingleton_kaehlerDifferential
  have : Subsingleton (B ⊗[A] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).injective.subsingleton
  ⟨Module.FaithfullyFlat.lTensor_reflects_triviality A B (Ω[A⁄R])⟩

/-- A composite of formally étale ring maps is formally étale. -/
theorem formallyEtale_stableUnderComposition :
    RingHom.StableUnderComposition RingHom.FormallyEtale :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ RingHom.FormallyEtale.comp hf hg

/-- Formally étale ring maps are stable under composition with isomorphisms. -/
theorem formallyEtale_respectsIso : RingHom.RespectsIso RingHom.FormallyEtale := by
  apply formallyEtale_stableUnderComposition.respectsIso
  intro R S _ _ e
  let : Algebra R S := e.toRingHom.toAlgebra
  change Algebra.FormallyEtale R S
  exact Algebra.FormallyEtale.of_equiv (A := R) (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

/-- A localization is formally étale. -/
theorem formallyEtale_holdsForLocalization :
    RingHom.HoldsForLocalization RingHom.FormallyEtale := by
  intro R S _ _ _ M _
  rw [RingHom.formallyEtale_algebraMap]
  exact Algebra.FormallyEtale.of_isLocalization M

/-- A localization of a formally étale ring map is formally étale. -/
theorem formallyEtale_localizationPreserves :
    RingHom.LocalizationPreserves RingHom.FormallyEtale := by
  intro R S _ _ φ M R' S' _ _ _ _ _ _ hφ
  let ψ : R' →+* S' := IsLocalization.map S' φ (Submonoid.le_comap_map M)
  algebraize [φ, ψ]
  let : Algebra R S' := Algebra.compHom S' (algebraMap R S)
  have : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq' (by
    calc algebraMap R S' = (algebraMap S S').comp φ := rfl
      _ = ψ.comp (algebraMap R R') :=
        (IsLocalization.map_comp (Submonoid.le_comap_map M)).symm
      _ = (algebraMap R' S').comp (algebraMap R R') := rfl)
  have : Algebra.FormallyEtale R S := by
    rw [← RingHom.formallyEtale_algebraMap]
    exact hφ
  change Algebra.FormallyEtale R' S'
  exact Algebra.FormallyEtale.localization_map (R := R) (S := S) (Rₘ := R') (Sₘ := S') M

/-- The maps of local rings of an étale ring map are formally étale. -/
theorem formallyEtale_of_etale_localRingHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : RingHom.Etale φ) (J : Ideal S) (hJ : J.IsPrime) :
    RingHom.FormallyEtale (Localization.localRingHom (J.comap φ) J φ rfl) :=
  have hφ' : RingHom.FormallyEtale φ := by
    algebraize [φ]
    change (algebraMap R S).Etale at hφ
    exact ((RingHom.etale_algebraMap).mp hφ).formallyEtale
  RingHom.HoldsForLocalization.localRingHom formallyEtale_stableUnderComposition
    formallyEtale_localizationPreserves formallyEtale_holdsForLocalization rfl hφ'

/-- Let `ψ : A ⟶ B` be a formally étale and flat local homomorphism. If `ψ ∘ φ` is formally
unramified, then so is `φ`. -/
private theorem formallyUnramified_of_comp_of_formallyEtale {R A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (φ : R →+* A) (ψ : A →+* B)
    [IsLocalHom ψ] (hψ : ψ.FormallyEtale) (hflat : ψ.Flat)
    (h : (ψ.comp φ).FormallyUnramified) : φ.FormallyUnramified := by
  algebraize [φ, ψ, ψ.comp φ]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom ψ›
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Algebra.formallyUnramified_of_faithfullyFlat_formallyEtale (B := B) h

/-! ### Descent -/

/-- Let `f : X' ⟶ X` be étale and surjective and `g : X ⟶ Y`. If `Ω_{X'/Y} = 0`, then `Ω_{X/Y} = 0`.
-/
theorem isZero_relativeDifferentials_of_surjective_etale {X' X Y : Scheme.{u}} (g : X ⟶ Y)
    (f : X' ⟶ X) [Surjective f] [Etale f]
    (h : IsZero (Scheme.Hom.relativeDifferentials (f ≫ g))) :
    IsZero (Scheme.Hom.relativeDifferentials g) := by
  have : FormallyUnramified (f ≫ g) :=
    Scheme.Hom.formallyUnramified_of_isZero_relativeDifferentials (f ≫ g) h
  have : FormallyUnramified g := by
    apply HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
    intro x
    obtain ⟨x', rfl⟩ := f.surjective x
    have hf : RingHom.FormallyEtale (f.stalkMap x').hom :=
      HasRingHomProperty.stalkMap_of_respectsIso formallyEtale_respectsIso
        formallyEtale_of_etale_localRingHom ‹Etale f› x'
    refine formallyUnramified_of_comp_of_formallyEtale _ _ hf (Flat.stalkMap f x') ?_
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    exact FormallyUnramified.stalkMap (f ≫ g) x'
  exact Scheme.Hom.isZero_relativeDifferentials_of_formallyUnramified g

end AlgebraicGeometry

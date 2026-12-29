/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Unramified.Finite
public import Preliminaries.CommutativeAlgebra.Artinian.FiniteType
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.MoreOnAlgebra.GRingDescent
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.Tags.Attribute
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.Criterion
public import SchemeTheory.Descent.EtaleLocal.Noetherian
public import SchemeTheory.Descent.LocalProperties.Criterion
public import SchemeTheory.Descent.LocalProperties.RegularGerm
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs

/-!
# Quasi-excellence is local in the étale topology

A scheme locally of finite type over a quasi-excellent scheme is quasi-excellent (Stacks, Tag 0HAC).
Conversely, a scheme that receives a surjective étale morphism from a quasi-excellent scheme is
quasi-excellent: G-rings descend along faithfully flat étale homomorphisms, and the regular locus of
a scheme is the image of the regular locus of an étale covering.

## Main results

* `AlgebraicGeometry.Scheme.IsJ2.of_etale_of_surjective`: descent of the condition J-2.
* `AlgebraicGeometry.IsQuasiExcellentScheme.of_etale_of_surjective`: descent of quasi-excellence
  for affine schemes.
* `AlgebraicGeometry.isLocal_isQuasiExcellentScheme_etale`: quasi-excellence is local in the étale
  topology.
* `AlgebraicGeometry.IsQuasiExcellentScheme.isQuasiExcellent_stalk`: the local rings of a
  quasi-excellent scheme are quasi-excellent.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 3.11.
* [Stacks] The Stacks Project, Tags 0349, 07QU, 0HA7, 0HAC and 0AH9.

## Tags

quasi-excellent scheme, G-ring, J-2, étale descent
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The regular locus of the source of an étale morphism is the preimage of the regular locus of the
target (Stacks, Tag 0AH9). -/
theorem preimage_regularLocus_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    f ⁻¹' regularLocus Y = regularLocus X :=
  Set.ext fun _ ↦ (isRegularLocalRing_stalk_iff_of_etale f _).symm

/-- **Descent of the condition J-2 along surjective étale morphisms.** -/
theorem Scheme.IsJ2.of_etale_of_surjective {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] [Surjective f]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (h : Scheme.IsJ2 Y) : Scheme.IsJ2 X := by
  intro X' g _
  -- the base change `t : Y' ⟶ X'` is étale and surjective, and the regular locus of `Y'` is open
  let t := pullback.fst g f
  have ht := h (pullback g f) (pullback.snd g f)
  have h' : t '' regularLocus (pullback g f) = regularLocus X' := by
    rw [← preimage_regularLocus_of_etale t, Set.image_preimage_eq _ t.surjective]
  rw [← h']
  exact t.isOpenMap _ ht

/-- **Descent of quasi-excellence along surjective étale morphisms of affine schemes.** -/
theorem IsQuasiExcellentScheme.of_etale_of_surjective {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : Y ⟶ X) [Etale f] [Surjective f] (h : IsQuasiExcellentScheme Y) :
    IsQuasiExcellentScheme X := by
  have := h.isLocallyNoetherian
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_etale_jointlySurjective
    (fun _ : PUnit.{1} ↦ f) fun x ↦ ⟨⟨⟩, f.surjective x⟩
  have hG : IsGRing Γ(X, ⊤) := by
    have hY := (isQuasiExcellentScheme_tfae Y).out 1 2
    have hY : IsQuasiExcellent Γ(Y, ⊤) := hY.1 h ⟨⊤, isAffineOpen_top _⟩
    have hff := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).1
      ⟨inferInstance, inferInstance⟩
    have het : f.appTop.hom.Etale := HasRingHomProperty.appTop @Etale f inferInstance
    algebraize [f.appTop.hom]
    exact .of_faithfullyFlat_of_etale (B := Γ(Y, ⊤)) hY.2.1
  exact isQuasiExcellentScheme_iff_isGScheme_and_isJ2.2
    ⟨fun x ↦ ⟨⟨⊤, isAffineOpen_top _⟩, trivial, hG⟩, .of_etale_of_surjective f h.isJ2⟩

/-- The property of being quasi-excellent is local in the Zariski topology. -/
instance isLocal_isQuasiExcellentScheme_zariski :
    ObjectProperty.IsLocal IsQuasiExcellentScheme.{u} Scheme.zariskiPrecoverage :=
  have : ObjectProperty.IsClosedUnderIsomorphisms IsQuasiExcellentScheme.{u} :=
    ⟨fun e h ↦ (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType e.inv).1 h⟩
  isLocal_zariskiPrecoverage_of_openCover _ (fun U h ↦ h.restrict U) fun {X} U hU h ↦ by
    have hX := (isQuasiExcellentScheme_tfae X).out 1 4
    exact hX.2 ⟨X, U, hU.iSup_eq_top, h⟩

/-- **Lemma 3.11** (`lem:quasi_excellent_etale_local`): the property of being quasi-excellent is
local in the étale topology.  For an étale covering `{U_i ⟶ X}` of a scheme `X`, `X` is
quasi-excellent if and only if every `U_i` is (Stacks, Tag 0349).

Source statement: "The property of being quasi-excellent is local in the \'{e}tale topology for
schemes." -/
@[paper Lan26g "lem:quasi_excellent_etale_local"]
instance isLocal_isQuasiExcellentScheme_etale :
    ObjectProperty.IsLocal IsQuasiExcellentScheme.{u} Scheme.etalePrecoverage :=
  isLocal_etalePrecoverage_of_affine _
    (fun f _ h ↦ (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType f).1 h)
    fun f _ _ h ↦ h.of_etale_of_surjective f

/-- The local rings of a quasi-excellent scheme are quasi-excellent (Stacks, Tag 07QU). -/
theorem IsQuasiExcellentScheme.isQuasiExcellent_stalk {X : Scheme.{u}}
    (h : IsQuasiExcellentScheme X) (x : X) : IsQuasiExcellent (X.presheaf.stalk x) := by
  obtain ⟨U, hx, hU⟩ := h x
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  have : Algebra.EssFiniteType Γ(X, U.1) (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.of_isLocalization _ (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  exact isQuasiExcellent_and_isExcellent_of_essFiniteType.1 hU

end AlgebraicGeometry

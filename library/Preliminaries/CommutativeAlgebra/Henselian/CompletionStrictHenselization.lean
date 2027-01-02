/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsTensorProduct
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.Tags.Attribute
import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
import Preliminaries.MoreOnAlgebra.Variety.DeltaInvariant.Henselization
import SchemeTheory.ProEtaleCohomology.Morphisms.WeaklyEtale.IndEtale

/-!
# The completion of a strict henselization

Let `R` be a Noetherian local ring and `K` a separable closure of its residue field.  AxiomMath's
predicate `IsLocalRing.IsHenselization R K A` says that `A` is a strict henselization of `R` with
residue field `K`.  The ring `A` is a Noetherian local ring of the dimension of `R`, and its
completion is the completion of the strict henselization of the completion of `R`.  If `R` is
henselian, then `A` is the filtered colimit of the finite étale local `R`-algebras with residue
fields the finite extensions of the residue field of `R` in `K`.

## Main results

* `IsLocalRing.IsHenselization.existsUnique_ringHom`: the canonical homomorphism of henselizations.
* `IsLocalRing.IsHenselization.bijective_adicCompletionMap`: a local homomorphism of strict
  henselizations is an isomorphism on the completions if the homomorphism of the rings below is flat
  and induces isomorphisms modulo the maximal ideals.
* `IsLocalRing.IsHenselization.isNoetherianRing_and_ringKrullDim`: the properties of `A`.
* `IsLocalRing.IsHenselization.exists_iUnion_finiteEtale_of_henselianLocalRing`: the filtered
  colimit.
* `IsLocalRing.IsHenselization.exists_adicCompletion_ringEquiv_adicCompletion`: the isomorphism of
  the completions.
* `IsLocalRing.IsHenselization.isNoetherianRing_and_isAdicComplete_adicCompletion`: the properties
  of the completion of `A`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.17.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04GU, 06LJ, 06LK, 07NV, 08HT and 0BSL.

## Tags

strict henselization, completion, Noetherian local ring, finite étale algebra
-/

public section

open IsLocalRing

universe u v

namespace IsLocalRing.IsHenselization

/-- Let `A` be a henselization of `R` and `B` an `A`-algebra which is flat over `R`.  Then `B` is
flat over `A`. -/
theorem flat_of_flat {R A B : Type*} [CommRing R] [IsLocalRing R] (L : Type*) [Field L]
    [Algebra (ResidueField R) L] [CommRing A] [IsLocalRing A] [Algebra R A] [IsHenselization R L A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Module.Flat R B] :
    Module.Flat A B :=
  Module.Flat.of_flat_of_mulFlat R A (Algebra.weaklyEtale_of_ind_etale
    (DCAG.indEtale_of_isHenselization (R := R) (Rh := A) L)).flat_lmul' B inferInstance

section

variable {R R' A A' : Type*} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  [CommRing A] [IsLocalRing A] [Algebra R A] [CommRing A'] [IsLocalRing A'] [Algebra R' A']
  (K K' : Type*) [Field K] [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
  [IsHenselization R K A] [Field K'] [Algebra (ResidueField R') K']
  [IsSepClosure (ResidueField R') K'] [IsHenselization R' K' A']

include K K'

/-- A homomorphism of strict henselizations over a homomorphism of local rings which is an
isomorphism of the residue fields is an isomorphism of the residue fields. -/
theorem bijective_residueFieldMap (f : R →+* R') [IsLocalHom f]
    (hf : Function.Bijective (ResidueField.map f)) (ψ : A →+* A') [IsLocalHom ψ]
    (h : ψ.comp (algebraMap R A) = (algebraMap R' A').comp f) :
    Function.Bijective (ResidueField.map ψ) := by
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  obtain ⟨e', he'⟩ := exists_residueFieldEquiv (R := R') (L := K') (Rh := A')
  let φ : K →+* K' := (e'.symm : _ →+* K').comp ((ResidueField.map ψ).comp (e : K →+* _))
  have : IsSepClosed K := IsSepClosure.sep_closed (ResidueField R)
  let := φ.toAlgebra
  let := ((algebraMap (ResidueField R') K').comp (ResidueField.map f)).toAlgebra
  have : IsScalarTower (ResidueField R) K K' := .of_algebraMap_eq fun x ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective x
    change algebraMap (ResidueField R') K' (residue R' (f r)) = e'.symm (ResidueField.map ψ (e _))
    rw [he, ResidueField.map_residue, ← RingHom.comp_apply ψ, h, RingHom.comp_apply, ← he',
      e'.symm_apply_apply]
  have : Algebra.IsSeparable (ResidueField R') K' := IsSepClosure.separable
  have : Algebra.IsSeparable (ResidueField R) K' :=
    .of_equiv_equiv (RingEquiv.ofBijective _ hf).symm (RingEquiv.refl K') (by
      ext x
      obtain ⟨y, rfl⟩ := hf.2 x
      exact congrArg (algebraMap (ResidueField R) K')
        ((RingEquiv.ofBijective _ hf).symm_apply_apply y))
  have : Algebra.IsSeparable K K' :=
    Algebra.isSeparable_tower_top_of_isSeparable (ResidueField R) K K'
  have hφ : Function.Bijective φ := IsSepClosed.algebraMap_bijective K K'
  have : (ResidueField.map ψ : ResidueField A → ResidueField A') = e' ∘ φ ∘ e.symm := by
    ext x
    simp [φ]
  rw [this]
  exact e'.bijective.comp (hφ.comp e.symm.bijective)

/-- Let `f : R ⟶ R'` be a flat homomorphism of local rings such that the maximal ideal of `R`
generates that of `R'` and the residue fields agree.  Then every local homomorphism over `f` from a
strict henselization of `R` to one of `R'` is an isomorphism on the completions. -/
theorem bijective_adicCompletionMap (f : R →+* R') [IsLocalHom f] (hflat : f.Flat)
    (hm : (maximalIdeal R).map f = maximalIdeal R')
    (hf : Function.Bijective (ResidueField.map f)) (ψ : A →+* A') [IsLocalHom ψ]
    (h : ψ.comp (algebraMap R A) = (algebraMap R' A').comp f) :
    Function.Bijective (adicCompletionMap ψ (maximalIdeal A) (maximalIdeal A')
      (map_maximalIdeal_le ψ)) := by
  have hψ : (maximalIdeal A).map ψ = maximalIdeal A' := by
    rw [← map_maximalIdeal (R := R) (L := K) (Rh := A), Ideal.map_map, h, ← Ideal.map_map, hm,
      map_maximalIdeal (R := R') (L := K') (Rh := A')]
  let := ψ.toAlgebra
  let := (ψ.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A A' := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat R A' := by
    have : ((algebraMap R' A').comp f).Flat :=
      hflat.comp (RingHom.flat_algebraMap_iff.2 (flat (R := R') (L := K') (Rh := A')))
    rwa [← h] at this
  have : Module.Flat A A' := flat_of_flat (R := R) K
  have hb := bijective_residueFieldMap K K' f hf ψ h
  have hq : Function.Bijective (Ideal.quotientMap ((maximalIdeal A).map ψ) ψ
      Ideal.le_comap_map) := by
    let e := Ideal.quotEquivOfEq hψ
    have he : e.toRingHom.comp (Ideal.quotientMap ((maximalIdeal A).map ψ) ψ
        Ideal.le_comap_map) = ResidueField.map ψ := by
      ext r
      rfl
    have hh : Function.Bijective (e.toRingHom.comp (Ideal.quotientMap ((maximalIdeal A).map ψ) ψ
      Ideal.le_comap_map)) := he.symm ▸ hb
    rw [RingHom.coe_comp] at hh
    exact (e.bijective.of_comp_iff' _).1 hh
  have := DCAG.AdicCompletion.adicCompletionMap_bijective_of_quotientMap_bijective ψ
    (maximalIdeal A) (quotientMap_pow_bijective_of_flat (maximalIdeal A) hq)
  have key (J : Ideal A') (hJ : (maximalIdeal A).map ψ = J) (hle : (maximalIdeal A).map ψ ≤ J) :
      Function.Bijective (adicCompletionMap ψ (maximalIdeal A) J hle) := by
    subst hJ
    exact this
  exact key _ hψ _

end

/-- Let `f : R ⟶ R'` be a local homomorphism, `K` an extension of the residue field of `R'`, `A` a
henselization of `R` and `A'` one of `R'`, both with residue field `K`.  There is exactly one local
homomorphism `A ⟶ A'` over `f` which is the identity of `K` on the residue fields: the canonical
one. -/
theorem existsUnique_ringHom {R R' A A' : Type*} [CommRing R] [IsLocalRing R] [CommRing R']
    [IsLocalRing R'] [CommRing A] [IsLocalRing A] [Algebra R A] [CommRing A'] [IsLocalRing A']
    [Algebra R' A'] (K : Type*) [Field K] [Algebra (ResidueField R) K]
    [Algebra (ResidueField R') K] [IsHenselization R K A] [IsHenselization R' K A']
    (f : R →+* R') [IsLocalHom f]
    (hK : ∀ x, algebraMap (ResidueField R') K (ResidueField.map f x) =
      algebraMap (ResidueField R) K x)
    (e : K ≃+* ResidueField A) (he : ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
      residue A (algebraMap R A r))
    (e' : K ≃+* ResidueField A') (he' : ∀ r, e' (algebraMap (ResidueField R') K (residue R' r)) =
      residue A' (algebraMap R' A' r)) :
    ∃! ψ : A →+* A', IsLocalHom ψ ∧ ψ.comp (algebraMap R A) = (algebraMap R' A').comp f ∧
      ∀ a, residue A' (ψ a) = e' (e.symm (residue A a)) := by
  let := ((algebraMap R' A').comp f).toAlgebra
  have : HenselianLocalRing A' := henselian (R := R') (L := K)
  let φ : ResidueField A →+* ResidueField A' := (e' : K →+* _).comp (e.symm : _ →+* K)
  have hφ : φ.comp ((residue A).comp (algebraMap R A)) = (residue A').comp (algebraMap R A') := by
    ext r
    change e' (e.symm (residue A (algebraMap R A r))) = residue A' (algebraMap R' A' (f r))
    rw [← he, e.symm_apply_apply, ← he', ← hK, ResidueField.map_residue]
  have hind := ind_etale (R := R) (L := K) (Rh := A)
  refine ⟨(HenselianLocalRing.indEtaleAlgHomOfResidue hind φ hφ).toRingHom,
    ⟨⟨(HenselianLocalRing.isLocalHom_indEtaleAlgHomOfResidue hind φ hφ).map_nonunit⟩,
      (HenselianLocalRing.indEtaleAlgHomOfResidue hind φ hφ).comp_algebraMap,
      RingHom.congr_fun (HenselianLocalRing.comp_residue_indEtaleAlgHomOfResidue hind φ hφ)⟩, ?_⟩
  rintro ψ ⟨hψ, h, hr⟩
  exact congrArg AlgHom.toRingHom (HenselianLocalRing.indEtaleAlgHomOfResidue_unique hind φ hφ
    { ψ with commutes' := RingHom.congr_fun h } ⟨hψ.map_nonunit⟩ (RingHom.ext hr))

section Noetherian

variable {R A : Type*} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A]
  (K : Type*) [Field K] [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K]
  [IsHenselization R K A]

include K

/-- Every strict henselization is isomorphic to the one AxiomMath constructs. -/
theorem nonempty_algEquiv_strictHenselization :
    Nonempty ((henselizationTower R K).strictHenselization ≃ₐ[R] A) := by
  let T := henselizationTower R K
  have : HenselianLocalRing A := henselian (R := R) (L := K)
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  obtain ⟨e', -⟩ := exists_algEquiv_of_residueFieldEquiv
    (ind_etale (R := R) (L := K) (Rh := T.strictHenselization))
    (ind_etale (R := R) (L := K) (Rh := A)) T.strictHenselizationResidueEquiv e fun r ↦ by
      rw [← he, ← T.strictHenselizationResidueEquiv_residue, RingEquiv.symm_apply_apply,
        RingEquiv.symm_apply_apply]
  exact ⟨e'⟩

/-- The completions of two strict henselizations of a local ring are isomorphic. -/
theorem nonempty_adicCompletion_ringEquiv (A' : Type*) [CommRing A'] [IsLocalRing A']
    [Algebra R A'] [IsHenselization R K A'] :
    Nonempty (AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A') := by
  obtain ⟨e⟩ := nonempty_algEquiv_strictHenselization (R := R) (A := A) K
  obtain ⟨e'⟩ := nonempty_algEquiv_strictHenselization (R := R) (A := A') K
  let ψ := (e.symm.trans e').toRingEquiv
  have : IsLocalHom (ψ : A →+* A') := isLocalHom_toRingHom ψ
  exact ⟨RingEquiv.ofBijective _ (bijective_adicCompletionMap K K (RingHom.id R) (.id R)
    (Ideal.map_id _) (by rw [ResidueField.map_id]; exact Function.bijective_id) (ψ : A →+* A')
    (RingHom.ext (e.symm.trans e').commutes))⟩

end Noetherian

section Completion

variable {R A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
  [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
  [IsSepClosure (ResidueField R) K] [IsHenselization R K A]

omit [IsSepClosure (ResidueField R) K] in
/-- **Lemma 2.17** (`lem:sh-completion`), (1), the first two assertions, for a henselization `A`
of a Noetherian local ring `R` with respect to an extension `K` of its residue field. It is a strict
henselization if `K` is a separable closure.

Source statement: "The ring $R^{\textrm{sh}}$ is a Noetherian local ring with maximal ideal
$\mathfrak{m}R^{\textrm{sh}}$ and residue field $k^s$. Moreover, $R \to R^{\textrm{sh}}$ is
faithfully flat and $\dim R^{\textrm{sh}} = \dim R$." -/
@[paper Lan26m "lem:sh-completion-basic"]
theorem isNoetherianRing_and_ringKrullDim :
    IsNoetherianRing A ∧ (maximalIdeal R).map (algebraMap R A) = maximalIdeal A ∧
      (∃ e : K ≃+* ResidueField A, ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
        residue A (algebraMap R A r)) ∧
      (algebraMap R A).FaithfullyFlat ∧ ringKrullDim A = ringKrullDim R :=
  ⟨isNoetherianRing_of_isHenselization (A := R) K, map_maximalIdeal (L := K),
    exists_residueFieldEquiv, RingHom.faithfullyFlat_algebraMap_iff.2 (faithfullyFlat (L := K)),
    strictHenselization_ringKrullDim K⟩

/-- **Lemma 2.17** (`lem:sh-completion`), (2), the isomorphism: let `A` be a strict henselization of
`R` and `A'` one of the completion of `R`, with respect to the same extension `K` of the residue
field, and let identifications `e` and `e'` of `K` with their residue fields be given. The canonical
homomorphism `ψ : A ⟶ A'`, that is, the only local homomorphism over `R` which is the identity of
`K` on the residue fields, induces an isomorphism of the completions.

Source statement: "The canonical maps induce an isomorphism
$\widehat{R^{\textrm{sh}}} \cong \widehat{(\widehat{R})^{\textrm{sh}}}$. Here the strict
Henselization of $\widehat{R}$ is taken with respect to the same $k \subseteq k^s$."

This is [Stacks, Tag 06LJ].  AxiomMath's
`isNoetherianRing_iff_henselizations_and_completion_properties`, with the same tag, compares the
completion of `R^{sh}` with that of a tensor product; here the isomorphism is the one induced by the
canonical homomorphism, by flatness and the bijection on residue fields. -/
@[paper Lan26m "lem:sh-completion-iso"]
theorem exists_adicCompletion_ringEquiv_adicCompletion {A' : Type*} [CommRing A'] [IsLocalRing A']
    [Algebra (AdicCompletion (maximalIdeal R) R) A']
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A']
    (hK : ∀ x, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K
      (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) x) =
        algebraMap (ResidueField R) K x)
    (e : K ≃+* ResidueField A) (he : ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
      residue A (algebraMap R A r))
    (e' : K ≃+* ResidueField A')
    (he' : ∀ r, e' (algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K (residue _ r)) =
      residue A' (algebraMap _ A' r)) :
    ∃! ψ : A →+* A', IsLocalHom ψ ∧
      ψ.comp (algebraMap R A) = (algebraMap _ A').comp
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) ∧
      (∀ a, residue A' (ψ a) = e' (e.symm (residue A a))) ∧
      ∃ E : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
        ∀ a, E (algebraMap A _ a) = algebraMap A' _ (ψ a) := by
  let c := algebraMap R (AdicCompletion (maximalIdeal R) R)
  have hc : Function.Bijective (ResidueField.map c) := AdicCompletion.residueField_map_bijective R
  have : IsSepClosed K := IsSepClosure.sep_closed (ResidueField R)
  have : Algebra.IsSeparable (ResidueField R) K := IsSepClosure.separable
  have : IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K :=
    ⟨inferInstance, .of_equiv_equiv (RingEquiv.ofBijective _ hc) (RingEquiv.refl K)
      (RingHom.ext hK)⟩
  obtain ⟨ψ, ⟨h₁, h₂, h₃⟩, hψ⟩ := existsUnique_ringHom K c hK e he e' he'
  have hb := bijective_adicCompletionMap K K c (RingHom.flat_algebraMap_iff.2 inferInstance)
    (AdicCompletion.maximalIdeal_eq_map).symm hc ψ h₂
  exact ⟨ψ, ⟨h₁, h₂, h₃, RingEquiv.ofBijective _ hb,
    RingHom.congr_fun (adicCompletionMap_comp_algebraMap ψ _ _ (map_maximalIdeal_le ψ))⟩,
    fun ψ' h ↦ hψ ψ' ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- The completions of a strict henselization `A` of `R` and of a strict henselization `A'` of the
completion of `R`, with respect to the same `K`, are isomorphic over `R`. -/
theorem exists_adicCompletion_ringEquiv_over_adicCompletion {A' : Type*} [CommRing A']
    [IsLocalRing A'] [Algebra (AdicCompletion (maximalIdeal R) R) A']
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A']
    (hK : ∀ x, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K
      (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) x) =
        algebraMap (ResidueField R) K x) :
    ∃ E : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
      ∀ r, E (algebraMap A _ (algebraMap R A r)) =
        algebraMap A' _ (algebraMap _ A' (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) := by
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  obtain ⟨e', he'⟩ := exists_residueFieldEquiv (R := AdicCompletion (maximalIdeal R) R) (L := K)
    (Rh := A')
  obtain ⟨ψ, ⟨-, h, -, E, hE⟩, -⟩ := exists_adicCompletion_ringEquiv_adicCompletion hK e he e' he'
  exact ⟨E, fun r ↦ (hE _).trans (congrArg _ (RingHom.congr_fun h r))⟩

omit [IsSepClosure (ResidueField R) K] in
variable (R A K) in
/-- **Lemma 2.17** (`lem:sh-completion`), (2), the properties of the completion of a
henselization `A` of `R` with respect to an extension `K` of its residue field; `A` is a strict
henselization if `K` is a separable closure.

Source statement: "This ring is a complete Noetherian local ring of dimension $\dim R$ with maximal
ideal $\mathfrak{m}\widehat{R^{\textrm{sh}}}$ and residue field $k^s$. Moreover, it is flat over
$R$." -/
@[paper Lan26m "lem:sh-completion-iso" "(properties)"]
theorem isNoetherianRing_and_isAdicComplete_adicCompletion :
    ∃ _ : IsLocalRing (AdicCompletion (maximalIdeal A) A),
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (maximalIdeal R).map ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        (algebraMap R A)) = maximalIdeal (AdicCompletion (maximalIdeal A) A) ∧
      (∃ e : K ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
          residue _ (algebraMap A _ (algebraMap R A r))) ∧
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap R A)).Flat := by
  have : IsNoetherianRing A := isNoetherianRing_of_isHenselization (A := R) K
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := K) (Rh := A)
  refine ⟨inferInstance, AdicCompletion.isNoetherianRing _, inferInstance,
    ringKrullDim_adicCompletion_maximalIdeal.symm.trans (strictHenselization_ringKrullDim K), ?_,
    ⟨e.trans (RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective A)), fun r ↦ ?_⟩,
    (RingHom.flat_algebraMap_iff.2 (flat (L := K))).comp
      (RingHom.flat_algebraMap_iff.2 inferInstance)⟩
  · rw [← Ideal.map_map, map_maximalIdeal (L := K), AdicCompletion.maximalIdeal_eq_map]
  · exact (congrArg (ResidueField.map _) (he r)).trans (ResidueField.map_residue _ _)

end Completion

/-- **Lemma 2.17** (`lem:sh-completion`), (1), the third assertion: let `A` be a strict
henselization of a henselian local ring `R` with residue field `K`. For every finite extension `L`
of the residue field of `R` in `K`, which is separable since `K` is, there is a finite étale local
`R`-algebra `F L` with residue field `L`; for `L ⊆ L'` there is an étale homomorphism `F L ⟶ F L'`
over `R` which induces the inclusion `L ⊆ L'` on the residue fields, functorially; and `A` is the
union of the images of injective homomorphisms `F L ⟶ A` compatible with these. The finite
extensions `L` are a directed set, so that `A` is the filtered colimit of the algebras `F L`. The
ring `R` need not be Noetherian.

Source statement: "If $R$ is henselian, then $R^{\textrm{sh}}$ is the filtered colimit of finite
\'{e}tale local $R$-algebras $R(k^\prime)$ with residue field $k^\prime$ and \'{e}tale transition
maps. This colimit is indexed by the finite separable extensions
$k \subseteq k^\prime \subseteq k^s$." -/
@[paper Lan26m "lem:sh-completion-basic" "(colimit)"]
theorem exists_iUnion_finiteEtale_of_henselianLocalRing {R K : Type u} {A : Type v} [CommRing R]
    [HenselianLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ (F : ∀ L, FiniteEtaleLocalResidueLift.{u, u, u} R R K (RingEquiv.refl _) L)
      (map : ∀ {L L'}, L ≤ L' → F L →ₐ[R] F L') (ι : ∀ L, F L →ₐ[R] A),
      (∀ L L' (h : L ≤ L'), (map h).toRingHom.Etale) ∧
      (∀ L L' (h : L ≤ L') a, residue _ (map h a) = FiniteEtaleLocalResidueLift.residueMap
        (F L) (F L') (IntermediateField.inclusion h) (residue _ a)) ∧
      (∀ L, map (le_refl L) = AlgHom.id R (F L)) ∧
      (∀ L₁ L₂ L₃ (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃),
        (map h₂₃).comp (map h₁₂) = map (h₁₂.trans h₂₃)) ∧
      (∀ L L' (h : L ≤ L') a, ι L' (map h a) = ι L a) ∧
      (∀ L, Function.Injective (ι L)) ∧ ∀ x, ∃ L a, ι L a = x := by
  have : IsHenselization R (ResidueField R) R := isHenselization_self R
  obtain ⟨e, he, -, A₀, _, _, alg, alg', tower, F, map, ι, h₀, h₁, h₂, -, h₃, h₄, h₅, -, -, -,
    h₆⟩ := exists_strictHenselization_iUnion_finiteEtale.{u, u} R R K
  obtain rfl : e = RingEquiv.refl _ := RingEquiv.ext fun x ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective x
    exact he r
  obtain rfl : alg = alg' := Algebra.algebra_ext _ _ fun r ↦
    @IsScalarTower.algebraMap_apply R R A₀ _ _ _ _ alg' alg tower r
  obtain ⟨g⟩ := nonempty_algEquiv_strictHenselization (R := R) (A := A) K
  obtain ⟨g₀⟩ := nonempty_algEquiv_strictHenselization (R := R) (A := A₀) K
  let q : A₀ ≃ₐ[R] A := g₀.symm.trans g
  refine ⟨F, map, fun L ↦ (q : A₀ →ₐ[R] A).comp (ι L), ?_,
    fun L L' h ↦ (h₀ L L' h (map h)).1 rfl, h₁, h₂,
    fun L L' h a ↦ congrArg q (h₃ L L' h a), fun L ↦ q.injective.comp (h₄ L), fun x ↦ ?_⟩
  · intro L L' h
    have hc : (map h).toRingHom.comp (algebraMap R (F L)) = algebraMap R (F L') :=
      (map h).comp_algebraMap
    exact .of_comp (f := algebraMap R (F L)) (RingHom.formallyUnramified_algebraMap.2 inferInstance)
      (RingHom.finiteType_algebraMap.2 inferInstance)
      (hc ▸ RingHom.etale_algebraMap.2 inferInstance)
  · obtain ⟨L, a, ha⟩ := h₅ (q.symm x)
    exact ⟨L, a, (congrArg q ha).trans (q.apply_symm_apply x)⟩

end IsLocalRing.IsHenselization

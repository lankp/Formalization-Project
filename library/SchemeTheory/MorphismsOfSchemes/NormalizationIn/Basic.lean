/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
public import SchemeTheory.MorphismsOfSchemes.Properties.Excellent
import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeNormal
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.GenericFibre
import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria
import SchemeTheory.PropertiesOfSchemes.NormalComponents

/-!
# Properties of the normalization in a finite algebra over the function field

Let `W` be an integral excellent Noetherian scheme with function field `K` and `L` be a finite
product of finite field extensions $L_1, \ldots, L_e$ of `K`, i.e. a reduced finite `K`-algebra. The
normalization `V` of `W` in `L` is finite and surjective over `W`; it is normal, excellent and
Noetherian.  Its connected components are integral, one for each field $L_i$, and each of them maps
onto `W`.

## Main results

* `AlgebraicGeometry.Scheme.isFinite_and_surjective_fromNormalizationIn`,
  `AlgebraicGeometry.Scheme.isNormal_and_isExcellentScheme_and_isNoetherian_normalizationIn`,
  `AlgebraicGeometry.Scheme.isIntegral_connectedComponent_normalizationIn`: these statements.

## Implementation notes

The statements do not assume that `W` is normal, which the setup of the source does.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 035L, 0AVK, 0HAC.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] {L : CommRingCat.{u}}
  (φ : W.functionField ⟶ L)

section Finite

variable [_root_.IsReduced L] (hφ : φ.hom.Finite)

include hφ

omit hφ in
/-- The local rings of the spectrum of a reduced Artinian ring are fields. -/
theorem isField_stalk_spec_of_isArtinianRing [IsArtinianRing L] (p : Spec L) :
    IsField ((Spec L).presheaf.stalk p) := by
  have : p.asIdeal.IsPrime := p.isPrime
  let : Algebra L ((Spec L).presheaf.stalk p) := StructureSheaf.stalkAlgebra L p
  have : IsLocalization p.asIdeal.primeCompl ((Spec L).presheaf.stalk p) :=
    StructureSheaf.IsLocalization.to_stalk L p
  have : IsArtinianRing ((Spec L).presheaf.stalk p) :=
    IsArtinianRing.localization_artinian p.asIdeal.primeCompl _
  exact IsArtinianRing.isField_of_isReduced_of_isLocalRing _

omit hφ in
/-- The spectrum of a reduced Artinian ring is normal. -/
theorem isNormal_spec_of_isArtinianRing [IsArtinianRing L] : IsNormal (Spec L) := by
  refine (isNormal_iff_stalk_normal _).2 fun p ↦ ?_
  let := (isField_stalk_spec_of_isArtinianRing (L := L) p).toField
  exact ⟨inferInstance, inferInstance⟩

omit hφ [_root_.IsReduced L] in
/-- The open subsets of the spectrum of an Artinian ring have finitely many irreducible components.
-/
theorem finite_irreducibleComponents_spec [IsArtinianRing L] (U : (Spec L).Opens) :
    (irreducibleComponents U).Finite := by
  have : Finite (Spec L) := inferInstanceAs (Finite (PrimeSpectrum L))
  have : Finite U := Finite.of_injective _ Subtype.val_injective
  exact Set.toFinite _

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), `g` is finite.  This is AxiomMath's
`AlgebraicGeometry.isFinite_fromNormalization` ([Stacks, Tag 0AVK]), because a quasi-excellent
scheme is Nagata. -/
theorem isFinite_fromNormalizationIn (hW : IsQuasiExcellentScheme W) :
    IsFinite (fromNormalizationIn φ) := by
  have := isArtinianRing_of_finite φ hφ
  refine isFinite_fromNormalization _ hW.isNagataScheme
    (fun U _ ↦ finite_irreducibleComponents_spec U) fun x ↦ ?_
  let := ((specOfFunctionField φ).residueFieldMap x.1).hom.toAlgebra
  suffices ((specOfFunctionField φ).residueFieldMap x.1).hom.EssFiniteType by
    have : Algebra.EssFiniteType (W.residueField (specOfFunctionField φ x.1))
        ((Spec L).residueField x.1) := by
      rwa [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact IntermediateField.fg_top _ _
  have : LocallyOfFiniteType (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hφ.finiteType
  rw [specOfFunctionField_eq, Scheme.residueFieldMap_comp]
  refine RingHom.EssFiniteType.comp ?_ (RingHom.EssFiniteType.residueFieldMap
    (LocallyOfFiniteType.stalkMap (Spec.map φ) x.1))
  exact (RingHom.FiniteType.of_surjective _
    (surjective_residueFieldMap_of_surjectiveOnStalks _ _)).essFiniteType

omit hφ [_root_.IsReduced L] in
/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), `g` is surjective, if `L` is not zero. -/
theorem surjective_fromNormalizationIn [Nontrivial L] : Surjective (fromNormalizationIn φ) := by
  have hc : IsClosed (Set.range (fromNormalizationIn φ)) :=
    (fromNormalizationIn φ).isClosedMap.isClosed_range
  obtain ⟨p⟩ : Nonempty (Spec L) := inferInstanceAs (Nonempty (PrimeSpectrum L))
  have hη : genericPoint W ∈ Set.range (fromNormalizationIn φ) :=
    ⟨_, fromNormalizationIn_toNormalizationIn_apply φ p⟩
  refine ⟨fun x ↦ ?_⟩
  exact hc.closure_subset_iff.2 (Set.singleton_subset_iff.2 hη)
    ((genericPoint_spec W).symm ▸ Set.mem_univ x)

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), `V` is normal.  This is AxiomMath's
`AlgebraicGeometry.isNormal_normalization` ([Stacks, Tag 035L]). -/
theorem isNormal_normalizationIn : IsNormal (normalizationIn φ) := by
  have := isArtinianRing_of_finite φ hφ
  have := isNormal_spec_of_isArtinianRing (L := L)
  exact isNormal_normalization _ fun U _ ↦ finite_irreducibleComponents_spec U

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), `V` is excellent, because it is of finite type
over `W` ([Stacks, Tag 0HAC]). -/
theorem isExcellentScheme_normalizationIn (hW : IsExcellentScheme W) :
    IsExcellentScheme (normalizationIn φ) :=
  have := isFinite_fromNormalizationIn φ hφ hW.isQuasiExcellentScheme
  (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType (fromNormalizationIn φ)).2 hW

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), `V` is Noetherian. -/
theorem isNoetherian_normalizationIn [IsNoetherian W] (hW : IsQuasiExcellentScheme W) :
    IsNoetherian (normalizationIn φ) :=
  have := isFinite_fromNormalizationIn φ hφ hW
  have := LocallyOfFiniteType.isLocallyNoetherian (fromNormalizationIn φ)
  have : CompactSpace (normalizationIn φ) :=
    QuasiCompact.compactSpace_of_compactSpace (fromNormalizationIn φ)
  ⟨⟩

omit [_root_.IsReduced L] in
/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), every irreducible component of `V` maps onto
`W`. -/
theorem image_closure_fromNormalizationIn {η : normalizationIn φ}
    (hη : η ∈ genericPoints (normalizationIn φ)) :
    fromNormalizationIn φ '' closure {η} = Set.univ := by
  obtain ⟨p, -, rfl⟩ := (bijOn_toNormalizationIn φ hφ).surjOn hη
  rw [← (fromNormalizationIn φ).isClosedMap.closure_image_eq_of_continuous
    (fromNormalizationIn φ).continuous, Set.image_singleton, ← Hom.comp_apply,
    Hom.toNormalization_fromNormalization, specOfFunctionField_apply]
  exact genericPoint_spec W

/-- Every connected component of the normalization of `W` in `L` is an integral open subscheme, it
maps onto `W`, and there is exactly one for each point of $\operatorname{Spec}(L)$. -/
theorem isIntegral_connectedComponent_normalizationIn [IsNoetherian W]
    (hW : IsQuasiExcellentScheme W) :
    Function.Bijective (fun p : Spec L ↦ (ConnectedComponents.mk (toNormalizationIn φ p) :
      _root_.ConnectedComponents (normalizationIn φ))) ∧
      ∀ p : Spec L, ∃ U : (normalizationIn φ).Opens,
        (U : Set (normalizationIn φ)) = _root_.connectedComponent (toNormalizationIn φ p) ∧
          AlgebraicGeometry.IsIntegral U ∧ fromNormalizationIn φ '' U = Set.univ := by
  have := isNoetherian_normalizationIn φ hφ hW
  have := isNormal_normalizationIn φ hφ
  have hb := bijOn_toNormalizationIn φ hφ
  refine ⟨Set.bijOn_univ.1 (bijOn_connectedComponents_genericPoints.comp hb), fun p ↦ ?_⟩
  refine ⟨⟨_, isOpen_connectedComponent (toNormalizationIn φ p)⟩, rfl,
    isIntegral_of_eq_connectedComponent rfl, ?_⟩
  have hp := hb.mapsTo (Set.mem_univ p)
  exact (congrArg _ (closure_eq_connectedComponent hp)).symm.trans
    (image_closure_fromNormalizationIn φ hφ hp)

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the morphism `g` is finite and surjective.

Source statement: "The morphism $g$ is finite and surjective."

The ring `L` is not zero, since it is the product of $e \ge 1$ fields in the print. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, finite and surjective)"]
theorem isFinite_and_surjective_fromNormalizationIn [Nontrivial L]
    (hW : IsQuasiExcellentScheme W) :
    IsFinite (fromNormalizationIn φ) ∧ Surjective (fromNormalizationIn φ) :=
  ⟨isFinite_fromNormalizationIn φ hφ hW, surjective_fromNormalizationIn φ⟩

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the source of `g`.

Source statement: "Its source $V$ is normal, excellent, and Noetherian." -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, normal, excellent, Noetherian)"]
theorem isNormal_and_isExcellentScheme_and_isNoetherian_normalizationIn [IsNoetherian W]
    (hW : IsExcellentScheme W) :
    IsNormal (normalizationIn φ) ∧ IsExcellentScheme (normalizationIn φ) ∧
      IsNoetherian (normalizationIn φ) :=
  ⟨isNormal_normalizationIn φ hφ, isExcellentScheme_normalizationIn φ hφ hW,
    isNoetherian_normalizationIn φ hφ hW.isQuasiExcellentScheme⟩

end Finite

end AlgebraicGeometry.Scheme

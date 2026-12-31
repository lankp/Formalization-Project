/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPoints
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Normalization of a scheme

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components. The
*normalization* of `X` is the relative normalization of `X` in the disjoint union of the spectra of
the residue fields at its generic points.

## Main definitions

* `AlgebraicGeometry.Scheme.normalizationScheme`: the normalization as a scheme.
* `AlgebraicGeometry.Scheme.normalization`: its morphism to `X`.

## Main results

* `AlgebraicGeometry.Scheme.quasiCompactFromGenericPointResidueFields`,
  `AlgebraicGeometry.Scheme.quasiSeparatedFromGenericPointResidueFields`: the morphism to `X` from
  the disjoint union of spectra is quasi-compact and quasi-separated.
* `AlgebraicGeometry.Scheme.isIntegral_normalizationScheme`: the normalization of an integral scheme
  is integral.

## References

* [Stacks Project, Tag 035N](https://stacks.math.columbia.edu/tag/035N)
* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- If every quasi-compact open of `X` has finitely many irreducible components, it contains
finitely many generic points of `X`. -/
theorem finite_genericPoints_mem (X : Scheme.{u}) (U : X.Opens)
    (hU : IsCompact (U : Set X))
    (hX : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite) :
    { η : genericPoints X | η.1 ∈ U }.Finite := by
  have : Finite (genericPoints (U : Set X)) := (genericPoints.finite (hX U hU)).to_subtype
  have : Finite { η : genericPoints X // η.1 ∈ U } :=
    Finite.of_injective (genericPointsInOpenEquiv X U)
      (genericPointsInOpenEquiv X U).injective
  exact Set.finite_coe_iff.mp this

/-- If every quasi-compact open of `X` has finitely many irreducible components, the morphism
`fromGenericPointResidueFields X` is quasi-compact. -/
@[stacks 035E "the morphism (035M) is quasi-compact"]
theorem quasiCompactFromGenericPointResidueFields (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    QuasiCompact (fromGenericPointResidueFields X) := by
  refine ⟨fun U hU hUc ↦ ?_⟩
  unfold fromGenericPointResidueFields genericPointResidueSpectrum
  let e := sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))
  apply e.isCompact_preimage.mp
  convert Set.isCompact_sigma
    (finite_genericPoints_mem X ⟨U, hU⟩ hUc hX)
    (fun _ _ ↦ isCompact_univ) using 1
  · ext z
    obtain ⟨η, z⟩ := z
    simp only [Set.mem_preimage, Set.mem_sigma_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    rw [show e ⟨η, z⟩ =
      Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) η z by simp [e],
      ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, X.fromSpecResidueField_apply]
    rfl
  · intro η _
    infer_instance

/-- The morphism `fromGenericPointResidueFields X` is quasi-separated. -/
@[stacks 035E "the morphism (035M) is quasi-separated"]
theorem quasiSeparatedFromGenericPointResidueFields (X : Scheme.{u}) :
    QuasiSeparated (fromGenericPointResidueFields X) := by
  have hs : QuasiSeparatedSpace (genericPointResidueSpectrum X) := by
    unfold genericPointResidueSpectrum
    apply quasiSeparatedSpace_of_isOpenCover
      (fun η ↦ (Sigma.ι (fun η : genericPoints X ↦
        Spec (.of (X.residueField η.1))) η).opensRange)
    · exact (sigmaOpenCover (fun η : genericPoints X ↦
        Spec (.of (X.residueField η.1)))).iSup_opensRange
    · exact fun _ ↦ isAffineOpen_opensRange _
    · intro η ξ
      rcases eq_or_ne η ξ with rfl | h
      · simpa using (isAffineOpen_opensRange
          (Sigma.ι (fun η : genericPoints X ↦
            Spec (.of (X.residueField η.1))) η)).isCompact
      · rw [← Opens.coe_inf, disjoint_iff.mp (disjoint_opensRange_sigmaι
          (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) η ξ h)]
        exact isCompact_empty
  infer_instance

/-- The normalization of `X` as a scheme: the relative normalization of `X` in the disjoint union of
the spectra of the residue fields at its generic points. It is an abbreviation, so that instances
for relative normalizations apply. -/
noncomputable abbrev normalizationScheme (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    Scheme.{u} :=
  letI := quasiCompactFromGenericPointResidueFields X hX
  letI := quasiSeparatedFromGenericPointResidueFields X
  (fromGenericPointResidueFields X).normalization

/-- **Stacks 035N.** The normalization morphism of a scheme whose quasi-compact opens have finitely
many irreducible components. -/
@[stacks 035N, ega "II 7.4.6" "special case"]
noncomputable abbrev normalization (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    normalizationScheme X hX ⟶ X :=
  letI := quasiCompactFromGenericPointResidueFields X hX
  letI := quasiSeparatedFromGenericPointResidueFields X
  (fromGenericPointResidueFields X).fromNormalization

/-! ### The normalization of an integral scheme -/

/-- For an integral scheme `X`, the scheme `genericPointResidueSpectrum X` is integral. -/
instance isIntegral_genericPointResidueSpectrum (X : Scheme.{u}) [IsIntegral X] :
    IsIntegral (genericPointResidueSpectrum X) := by
  have : Unique (genericPoints X) := by
    rw [genericPoints_eq_singleton]
    exact Set.uniqueSingleton _
  unfold genericPointResidueSpectrum
  exact IsIntegral.of_isIso (coproductUniqueIso
    (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).inv

/-- The normalization of an integral scheme is integral (part of Stacks 035Q). -/
instance isIntegral_normalizationScheme (X : Scheme.{u}) [IsIntegral X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsIntegral (X.normalizationScheme hX) :=
  inferInstance

end AlgebraicGeometry.Scheme

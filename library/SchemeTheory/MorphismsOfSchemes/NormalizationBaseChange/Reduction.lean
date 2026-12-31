/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/Reduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Schemes.FibreResidueField
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Tags.StacksAttribute

/-!
# Reduction of a scheme and normalization

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components.

## Main definitions

* `AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme`: the reduction of `X` is homeomorphic to
  `X`.

## Main results

* `AlgebraicGeometry.Scheme.finite_irreducibleComponents_reduction`: the quasi-compact opens of the
  reduction have finitely many irreducible components.
* `AlgebraicGeometry.Scheme.isReduced_normalizationScheme`: the normalization of `X` is reduced.

## References

* [Stacks Project, Tag 035O](https://stacks.math.columbia.edu/tag/035O)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme

/-! ### Transfer of finiteness of irreducible components along a homeomorphism -/

/-- A homeomorphism sends irreducible components to irreducible components. -/
private theorem image_mem_irreducibleComponents_of_homeomorph {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) {s : Set S}
    (hs : s ∈ irreducibleComponents S) : e '' s ∈ irreducibleComponents T := by
  have h := preimage_mem_irreducibleComponents hs e.symm.isOpenEmbedding
    (by rcases hs.1.nonempty with ⟨x, hx⟩; exact ⟨x, hx, e.symm.surjective x⟩)
  convert h using 1
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · exact fun hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩

/-- A space homeomorphic to one with finitely many irreducible components has finitely many
irreducible components. -/
private theorem finite_irreducibleComponents_of_homeomorph {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T)
    (hT : (irreducibleComponents T).Finite) : (irreducibleComponents S).Finite := by
  have : Finite (irreducibleComponents T) := hT
  exact Finite.of_injective (fun Z : irreducibleComponents S =>
    (⟨e '' Z.1, image_mem_irreducibleComponents_of_homeomorph e Z.2⟩ :
      irreducibleComponents T))
    fun _ _ h ↦ Subtype.ext (Set.image_injective.mpr e.injective (congrArg Subtype.val h))

/-! ### The reduction can be normalized -/

/-- The reduction of `X` is homeomorphic to `X`. -/
noncomputable def homeomorphNilradicalSubscheme (X : Scheme.{u}) :
    X.nilradical.subscheme ≃ₜ X :=
  X.nilradical.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective
    (fun x ↦ Set.mem_range.mp
      (by rw [X.nilradical.range_subschemeι, Scheme.support_nilradical]; trivial))

/-- If the quasi-compact opens of `X` have finitely many irreducible components, so have those of
its reduction. -/
theorem finite_irreducibleComponents_reduction (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    ∀ U : X.nilradical.subscheme.Opens,
      IsCompact (U : Set X.nilradical.subscheme) → (irreducibleComponents U).Finite := by
  intro U hU
  let eX := X.homeomorphNilradicalSubscheme
  let V : X.Opens := ⟨eX '' (U : Set X.nilradical.subscheme), eX.isOpen_image.mpr U.2⟩
  exact finite_irreducibleComponents_of_homeomorph
    ((eX.image (U : Set X.nilradical.subscheme)).trans (Homeomorph.setCongr rfl))
    (hX V (hU.image eX.continuous))

/-! ### The normalization is reduced -/

/-- The disjoint union of the spectra of the residue fields at the generic points is reduced. -/
private theorem isReduced_genericPointResidueSpectrum (X : Scheme.{u}) :
    IsReduced (genericPointResidueSpectrum X) := by
  unfold genericPointResidueSpectrum
  have : ∀ i, IsReduced ((sigmaOpenCover
      (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))).X i) := by
    change ∀ η : genericPoints X, IsReduced (Spec (.of (X.residueField η.1)))
    intro η
    infer_instance
  exact IsReduced.of_openCover _ (sigmaOpenCover _)

/-- The normalization of `X` is reduced. -/
theorem isReduced_normalizationScheme (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsReduced (X.normalizationScheme hX) := by
  have := quasiCompactFromGenericPointResidueFields X hX
  have := quasiSeparatedFromGenericPointResidueFields X
  have := isReduced_genericPointResidueSpectrum X
  change IsReduced (fromGenericPointResidueFields X).normalization
  infer_instance

end AlgebraicGeometry.Scheme

end

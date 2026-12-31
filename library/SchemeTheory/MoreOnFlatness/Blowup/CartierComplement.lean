/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/DominatedByBlowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafOfOpen
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal

/-!
# Blowups that make a closed set a Cartier divisor

## Main results

* `AlgebraicGeometry.dense_compl_support_of_isEffectiveCartierDivisor`: the complement of an
  effective Cartier divisor is dense.
* `AlgebraicGeometry.exists_exceptionalIdeal_support_eq_compl`: a quasi-compact open `U` of a
  quasi-compact and quasi-separated scheme becomes the complement of an effective Cartier divisor
  after some `U`-admissible blowup.

## References

* [Stacks Project, Tag 07ZU](https://stacks.math.columbia.edu/tag/07ZU)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The complement of an effective Cartier divisor is dense. -/
theorem dense_compl_support_of_isEffectiveCartierDivisor {Y : Scheme.{u}}
    (D : Y.IdealSheafData) (hD : DCAG.Divisors.IsEffectiveCartierDivisor D) :
    Dense (D.support.compl : Set Y) := by
  have := DCAG.Divisors.isAffineHom_compl_of_isEffectiveCartierDivisor D hD
  have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι D.support.compl) :=
    (Scheme.Opens.isSchemeTheoreticallyDense_iff_isSchemeTheoreticallyDominant _).mp
      (DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor D hD)
  have h := (Scheme.Opens.ι D.support.compl).denseRange
  rwa [DenseRange, Scheme.Opens.range_ι] at h

/-- Let `g` be a `U`-admissible blowup.  If `U` is the complement of an effective Cartier divisor,
then the inverse image of `U` is dense. -/
theorem dense_preimage_of_isAdmissibleBlowup {Y Y' : Scheme.{u}} (U : Y.Opens)
    (g : Y' ⟶ Y) (hg : DCAG.Blowup.IsAdmissibleBlowup U g) (D : Y.IdealSheafData)
    (hD : DCAG.Divisors.IsEffectiveCartierDivisor D) (hU : D.support.compl = U) :
    Dense ((g ⁻¹ᵁ U : Y'.Opens) : Set Y') := by
  subst hU
  obtain ⟨K, -, -, e, rfl⟩ := (DCAG.Blowup.isAdmissibleBlowup_iff _ g).mp hg
  have h := (dense_compl_support_of_isEffectiveCartierDivisor _
    (isPullbackDefined_blowUpToBase K D hD)).preimage e.hom.isOpenEmbedding.isOpenMap
  refine h.mono fun y hy ↦ ?_
  change e.hom y ∉ (D.comap (blowUpToBase K)).support at hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact fun h ↦ hy (by rwa [Scheme.Hom.comp_apply] at h)

/-- Let `S` be quasi-compact and quasi-separated and `U` a quasi-compact open of `S`.  For some
ideal of finite type with support outside `U`, the inverse image of `U` in the blowup is the
complement of the exceptional divisor. -/
@[stacks 080Y]
theorem exists_exceptionalIdeal_support_eq_compl {S : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] (U : S.Opens) (hU : IsCompact (U : Set S)) :
    ∃ I : S.IdealSheafData, FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
        ((exceptionalIdeal I).support : Set (blowUp I)) =
          ((blowUpToBase I ⁻¹ᵁ U : (blowUp I).Opens) : Set (blowUp I))ᶜ := by
  obtain ⟨I, hI, hIU⟩ := exists_isFiniteType_support_eq_compl S U hU
  refine ⟨I, (finitePresentation_subschemeι_iff_isFiniteType I).mpr hI,
    hIU ▸ disjoint_compl_right, ?_⟩
  change ((I.comap (blowUpToBase I)).support : Set (blowUp I)) = _
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, hIU,
    Set.preimage_compl, Scheme.Hom.coe_preimage]

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafChartFromDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafAlgebraic
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous

/-!
# The chart of a quotient sheaf with representable diagonal

Let `j` be an étale equivalence relation on an object `U` of the big fppf site of `S`.  If
the diagonal of the quotient sheaf `U/R` is representable, then `h_U ⟶ U/R` is representable,
surjective and étale, so `U/R` is an algebraic space over `S`.

## Main results

* `AlgebraicGeometry.Space.presheaf_quotientChart_of_relativelyRepresentable_diag`: the chart has
  every property of the target map of `j` that is local for the fppf topology.
* `AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_of_relativelyRepresentable_diag`

## References

* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (U : BigFppfOver B S hS)
  {R : Over S}
  (j : PreRelation R ((Over.post B.inclusion).obj U))
  [IsEtaleEquivalenceRelation j]

/-- Let `P` be a property of morphisms of schemes that is stable under base change, Zariski local on
the target and satisfies fppf descent.  If the target map of `j` has `P` and the diagonal of `U/R`
is representable, then `h_U ⟶ U/R` is representable with `P`. -/
@[sga "3 IV 4.6.5" "Converse direction", sga "3 VIB 9.2" "(vii)"]
theorem presheaf_quotientChart_of_relativelyRepresentable_diag
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hdiag : yoneda.relativelyRepresentable
      (diag (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj))
    (hP : P j.target.left) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j) := by
  have : (P.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  let c := quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j
  have : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) c :=
    isLocallySurjective_quotientChart _ _ _ _
  refine (MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ _).2 fun a h ↦ ?_
  refine presheaf_of_coveringSieve_of_descendsAlong h
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ h)
      (hdiag.of_diag _)) (T := Presheaf.imageSieve c (yonedaEquiv h))
    (Presheaf.imageSieve_mem _ _ _) ?_
  rintro b q ⟨x, hx⟩
  have hfac : yoneda.map q ≫ h = yoneda.map x ≫ c := yonedaEquiv.injective <| by
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hx.symm
  obtain ⟨d, p₁, p₂, sq, ⟨t, sqs⟩, -, -, -, -⟩ := exists_isPullback_quotientChart B S hS U j b x
  exact presheaf_pullback_snd_of_isPullback (hfac ▸ sq) (MorphismProperty.of_isPullback sqs hP)

/-- If the diagonal of `U/R` is representable, then `h_U ⟶ U/R` is representable and surjective. -/
theorem presheaf_surjective_quotientChart_of_relativelyRepresentable_diag
    (hdiag : yoneda.relativelyRepresentable
      (diag (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j) :=
  have := surjective_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  presheaf_quotientChart_of_relativelyRepresentable_diag B S hS U j _ hdiag (surjective_target j)

/-- If the diagonal of `U/R` is representable, then `h_U ⟶ U/R` is representable and étale. -/
theorem presheaf_etale_quotientChart_of_relativelyRepresentable_diag
    (hdiag : yoneda.relativelyRepresentable
      (diag (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
      (quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j) :=
  have := etale_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have : IsZariskiLocalAtTarget (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Etale)
  presheaf_quotientChart_of_relativelyRepresentable_diag B S hS U j _ hdiag inferInstance

/-- If the diagonal of `U/R` is representable, then `U/R` is an algebraic space over `S`. -/
theorem isAlgebraicSpace_quotientSheaf_of_relativelyRepresentable_diag
    (hdiag : yoneda.relativelyRepresentable
      (diag (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj)) :
    IsAlgebraicSpace B S hS
      (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj :=
  isAlgebraicSpace_quotientSheaf_of_chart B S hS U j hdiag
    (presheaf_surjective_quotientChart_of_relativelyRepresentable_diag B S hS U j hdiag)
    (presheaf_etale_quotientChart_of_relativelyRepresentable_diag B S hS U j hdiag)

end AlgebraicGeometry.Space

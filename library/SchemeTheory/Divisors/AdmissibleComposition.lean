/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; reduced to the
declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.SuccessiveCentre
import Preliminaries.Tags.StacksAttribute

/-!
# Composites of admissible blowups

Let `X` be a quasi-compact and quasi-separated scheme and `U` an open. The composite of a
`U`-admissible blowup `b` and a `b⁻¹ U`-admissible blowup is a `U`-admissible blowup.

## Main results

* `DCAG.Blowup.IsAdmissibleBlowup.comp`

## References

* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 0803](https://stacks.math.columbia.edu/tag/0803)
* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Blowup

variable {X X' X'' : Scheme.{u}}

/-- On a quasi-compact and quasi-separated scheme, the composite of a `U`-admissible blowup `b` and
a `b⁻¹ U`-admissible blowup is a `U`-admissible blowup. -/
@[stacks 080L]
theorem IsAdmissibleBlowup.comp [CompactSpace X] [QuasiSeparatedSpace X]
    (U : X.Opens) (b : X' ⟶ X) (b' : X'' ⟶ X')
    (hb : IsAdmissibleBlowup U b) (hb' : IsAdmissibleBlowup (b ⁻¹ᵁ U) b') :
    IsAdmissibleBlowup U (b' ≫ b) := by
  rw [isAdmissibleBlowup_iff] at hb hb' ⊢
  obtain ⟨I, hI, hIU, e, he⟩ := hb
  obtain ⟨K, hK, hKU, e', he'⟩ := hb'
  have hU : Disjoint ((AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ U :
      (AlgebraicGeometry.blowUp I).Opens) : Set (AlgebraicGeometry.blowUp I))
        ((K.comap e.inv).support : Set (AlgebraicGeometry.blowUp I)) := by
    rw [Scheme.IdealSheafData.support_comap]
    refine Set.disjoint_left.mpr fun z hz hzK ↦ Set.disjoint_left.mp hKU ?_ hzK
    have h := congrArg (fun k : AlgebraicGeometry.blowUp I ⟶ X ↦ k z)
      ((congrArg (e.inv ≫ ·) he).symm.trans (e.inv_hom_id_assoc _))
    exact (h.symm ▸ hz : (e.inv ≫ b) z ∈ (U : Set X))
  obtain ⟨L, hL, hUL, -, ⟨i⟩⟩ := exists_centre_of_successive U I hI hIU (K.comap e.inv)
    (finitePresentation_comap_subschemeι K e.inv hK) hU
  obtain ⟨g, hg⟩ := exists_iso_blowUp_of_comap_eq e (K.comap e.inv) K (by
    rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id])
  have hi : i.hom.left ≫ AlgebraicGeometry.blowUpToBase L =
      AlgebraicGeometry.blowUpToBase (K.comap e.inv) ≫ AlgebraicGeometry.blowUpToBase I := i.hom.w
  refine ⟨L, hL, hUL, e' ≪≫ g ≪≫ (Over.forget X).mapIso i, ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]
  rw [hi, ← Category.assoc g.hom, hg, Category.assoc, he, ← Category.assoc, he']

end DCAG.Blowup

end

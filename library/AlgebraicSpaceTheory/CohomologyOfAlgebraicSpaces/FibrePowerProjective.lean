/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/FibrePowerProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FibrePowerSite
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective

/-!
# Projectivity of finite fibre products

## Main results

* `AlgebraicGeometry.isProjectiveMorphism_overProd_hom`: a fibre product over `S` of finitely many
  H-projective schemes, at least one, is H-projective.
* `AlgebraicGeometry.isHQuasiProjective_of_compactSpace_comp_toSpec`: a quasi-compact subscheme of
  an H-projective scheme over `Spec R` is H-quasi-projective.

## References

* [Stacks Project, Tag 01WE](https://stacks.math.columbia.edu/tag/01WE)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Chow

variable {S : Scheme.{u}}

/-! ### A product with a single factor -/

/-- The fibre product over `S` of one scheme is that scheme. -/
def overProdOneIso {Y : Fin 1 → Scheme.{u}} (g : ∀ i, Y i ⟶ S) : Y 0 ≅ (overProd g).left where
  hom := overProdLift g (g 0) (fun i ↦ Fin.cases (𝟙 (Y 0)) (fun k ↦ k.elim0) i)
    fun i ↦ Fin.cases (Category.id_comp (g 0)) (fun k ↦ k.elim0) i
  inv := overProdπ g 0
  hom_inv_id := by
    simp only [overProdLift_comp_π]
    exact Fin.cases_zero
  inv_hom_id := by
    refine overProd_hom_ext g _ _ ?_ ?_
    · rw [Category.assoc, overProdLift_comp_hom, overProdπ_comp, Category.id_comp]
    · intro i
      refine Fin.cases ?_ (fun k ↦ k.elim0) i
      rw [Category.assoc, overProdLift_comp_π]
      simp

/-- The isomorphism is an isomorphism over `S`. -/
theorem overProdOneIso_hom_comp_hom {Y : Fin 1 → Scheme.{u}} (g : ∀ i, Y i ⟶ S) :
    (overProdOneIso g).hom ≫ (overProd g).hom = g 0 :=
  overProdLift_comp_hom _ _ _ _

/-! ### The first factor -/

/-- The isomorphism of the product of `n + 1` schemes over `S` with the fibre product of the first
and the product of the others is an isomorphism over `S`. -/
theorem overProdFinSuccIso_hom_comp {n : ℕ} {Y : Fin (n + 1) → Scheme.{u}} (g : ∀ i, Y i ⟶ S) :
    (overProdFinSuccIso g).hom ≫
        pullback.fst (g 0) (overProd fun i : Fin n ↦ g i.succ).hom ≫ g 0 = (overProd g).hom := by
  have h := (Over.prodLeftIsoPullback_hom_fst_assoc (Over.mk (g 0))
    (overProd fun i : Fin n ↦ g i.succ) (g 0)).trans (Over.w prod.fst)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Over.w _))

end DCAG.Chow

namespace AlgebraicGeometry

/-- A fibre product over `S` of `n + 1` schemes that are H-projective over `S` is H-projective over
`S`. -/
theorem isProjectiveMorphism_overProd_hom {S : Scheme.{u}} :
    ∀ (n : ℕ) {Y : Fin (n + 1) → Scheme.{u}} (g : ∀ i, Y i ⟶ S),
      (∀ i, IsProjectiveMorphism (g i)) → IsProjectiveMorphism (DCAG.Chow.overProd g).hom
  | 0, _, g, hg =>
      IsProjectiveMorphism.of_iso (DCAG.Chow.overProdOneIso g) (Iso.refl S)
        (by rw [DCAG.Chow.overProdOneIso_hom_comp_hom, Iso.refl_hom, Category.comp_id]) (hg 0)
  | m + 1, _, g, hg => by
      refine IsProjectiveMorphism.of_iso (DCAG.Chow.overProdFinSuccIso g).symm (Iso.refl S)
        (by rw [Iso.symm_hom, Iso.inv_comp_eq, Iso.refl_hom, Category.comp_id,
          DCAG.Chow.overProdFinSuccIso_hom_comp]) ?_
      rw [pullback.condition]
      exact ((hg 0).baseChange _).comp
        (isProjectiveMorphism_overProd_hom m (fun i : Fin (m + 1) ↦ g i.succ) fun i ↦ hg i.succ)

variable {X Z S : Scheme.{u}}

/-- A closed subscheme of an H-projective scheme over `S` is H-projective over `S`. -/
theorem isProjectiveMorphism_isClosedImmersion_comp (i : X ⟶ Z) (q : Z ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion i] (hq : IsProjectiveMorphism q) :
    IsProjectiveMorphism (i ≫ q) := by
  obtain ⟨m, k, hk, hkq⟩ := hq
  have := hk
  exact ⟨m, i ≫ k, inferInstance, by rw [Category.assoc, hkq]⟩

/-- A quasi-compact subscheme of an H-projective scheme over `Spec R` is H-quasi-projective over
`Spec R`. -/
theorem isHQuasiProjective_of_compactSpace_comp_toSpec {R : CommRingCat.{u}} (i : X ⟶ Z)
    (q : Z ⟶ Spec R) [AlgebraicGeometry.IsImmersion i] [CompactSpace X]
    (hq : IsProjectiveMorphism q) : IsHQuasiProjective (i ≫ q) := by
  obtain ⟨m, k, hk, hkq⟩ := hq
  have := hk
  have hqs : QuasiSeparatedSpace (projectiveSpaceOver m (Spec R)) :=
    DCAG.ProjectiveCohomology.quasiSeparatedSpace_projectiveSpaceOverRing m R
  exact ⟨m, i ≫ k, inferInstance, quasiCompact_of_compactSpace _, by rw [Category.assoc, hkq]⟩

end AlgebraicGeometry

end

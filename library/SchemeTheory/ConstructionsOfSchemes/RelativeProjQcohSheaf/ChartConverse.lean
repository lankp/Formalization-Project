/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineOpenCharts
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartAgreement
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ZariskiSeparated

/-!
# Elements of `F_d` with the same morphism to the relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `d ≥ 1` and `X` its relative `Proj`. Let
elements of `F_d(T)` for the restrictions of `𝒜` to two affine opens of `S` have the same morphism
to `S` and give the same morphism to `X`. Then they come from one element of `F_d(T)` for `𝒜`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_injective`: the statement for one affine
  open.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv_injective`: an element for `𝒜|_V`
  is determined by its image for `𝒜`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartClassInv_eq_of_chartHom_eq`: the statement
  for two affine opens.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### One affine open -/

/-- An element of `F_d(T)` for `𝒜|_U`, `U` an affine open, is determined by its morphism to `X`. -/
theorem Fd.chartHom_injective (U : S.Opens) (P : RelativeProjData A) (hU : IsAffineOpen U)
    {k : ℕ} (hk : 0 < k) (T : Scheme.{u}) :
    Function.Injective (Fd.chartHom A U P hU hk T) := by
  have hmono : Mono (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen k).ι :=
    AlgebraicGeometry.IsOpenImmersion.mono _
  intro ξ η h
  exact (Fd.chartRelativeEquiv A U P hU hk T).injective
    ((cancel_mono (P.toBase ⁻¹ᵁ U ⊓ P.degreeOpen k).ι).mp h)

/-- An element of `F_d(T)` for `𝒜|_V` is determined by its image in `F_d(T)` for `𝒜`. -/
theorem Fd.chartClassInv_injective (V : S.Opens) {k : ℤ} {T : Scheme.{u}} :
    Function.Injective (Fd.chartClassInv A V (k := k) (T := T)) := by
  intro η η' h
  obtain ⟨g, q⟩ := η
  obtain ⟨g', q'⟩ := η'
  have hfst : g = g' := (cancel_mono V.ι).mp (congrArg Sigma.fst h)
  subst hfst
  refine (Fd.chartClass_chartClassInv A V
    (⟨g, q⟩ : Fd (situationAlgebra (A.restrict V.ι)) k T)).symm.trans ?_
  refine Eq.trans (congrArg (Fd.chartClass A V g) (eq_of_heq (Fd.heq_snd h))) ?_
  exact Fd.chartClass_chartClassInv A V (⟨g, q'⟩ : Fd (situationAlgebra (A.restrict V.ι)) k T)

/-- Let `Z ⊆ U` be affine opens and let the morphism to `S` of an element of `F_d(T)` for `𝒜|_U`
factor through `Z`. There is an element for `𝒜|_Z` with the same image in `F_d(T)` for `𝒜` and the
same morphism to `X`. -/
private theorem Fd.exists_chartClassInv_eq_chartHom_eq {Z : S.Opens} (U : S.Opens)
    (P : RelativeProjData A) (hZU : Z ≤ U) (hZ : IsAffineOpen Z) (hU : IsAffineOpen U)
    {k : ℕ} (hk : 0 < k) {T : Scheme.{u}} (η : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)
    (g : T ⟶ Z.toScheme) (hg : g ≫ Z.ι = η.1 ≫ U.ι) :
    ∃ ηZ : Fd (situationAlgebra (A.restrict Z.ι)) (k : ℤ) T,
      Fd.chartClassInv A Z ηZ = Fd.chartClassInv A U η ∧
        Fd.chartHom A Z P hZ hk T ηZ = Fd.chartHom A U P hU hk T η := by
  obtain ⟨ηZ, hηZ⟩ := Fd.exists_chartClassInv_eq A Z (Fd.chartClassInv A U η) g
    (hg.trans (Fd.chartClassInv_fst A U η).symm)
  exact ⟨ηZ, hηZ, Fd.chartHom_eq_of_le A U P hZU hZ hU hk ηZ η hηZ⟩

/-! ### Two affine opens -/

/-- Let `U` and `V` be affine opens. If elements of `F_d(T)` for `𝒜|_U` and `𝒜|_V` have the same
morphism to `S` and the same morphism to `X`, then they have the same image in `F_d(T)` for `𝒜`. -/
theorem Fd.chartClassInv_eq_of_chartHom_eq (U V : S.Opens) (P : RelativeProjData A)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) {k : ℕ} (hk : 0 < k) {T : Scheme.{u}}
    (ηU : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T)
    (ηV : Fd (situationAlgebra (A.restrict V.ι)) (k : ℤ) T)
    (hbase : ηU.1 ≫ U.ι = ηV.1 ≫ V.ι)
    (h : Fd.chartHom A U P hU hk T ηU = Fd.chartHom A V P hV hk T ηV) :
    Fd.chartClassInv A U ηU = Fd.chartClassInv A V ηV := by
  classical
  refine Fd.eq_of_pullback_eq_of_cover
    (fun a : {Z : S.Opens // IsAffineOpen Z ∧ Z ≤ U ⊓ V} ↦ (ηU.1 ≫ U.ι) ⁻¹ᵁ a.1)
    (fun x ↦ ?_) _ _ (fun a ↦ ?_)
  · have hmem : (ηU.1 ≫ U.ι).base x ∈ (U ⊓ V : S.Opens) := by
      refine ⟨?_, ?_⟩
      · rw [← Scheme.Opens.range_ι U]
        exact ⟨ηU.1.base x, by simp⟩
      · rw [show (ηU.1 ≫ U.ι).base x = (ηV.1 ≫ V.ι).base x from congrArg (fun z : T ⟶ S ↦
          z.base x) hbase, ← Scheme.Opens.range_ι V]
        exact ⟨ηV.1.base x, by simp⟩
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZUV⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open hmem (U ⊓ V : S.Opens).isOpen
    exact ⟨⟨Z, hZ, hZUV⟩, hxZ⟩
  · obtain ⟨Z, hZ, hZUV⟩ := a
    have hZU : Z ≤ U := fun y hy ↦ (hZUV hy).1
    have hZV : Z ≤ V := fun y hy ↦ (hZUV hy).2
    set j := ((ηU.1 ≫ U.ι) ⁻¹ᵁ Z).ι with hj
    obtain ⟨ηZ, hcU, hhU⟩ := Fd.exists_chartClassInv_eq_chartHom_eq A U P hZU hZ hU hk
      (Fd.pullback j ηU) ((ηU.1 ≫ U.ι) ∣_ Z) (by rw [Fd.pullback_fst]; exact morphismRestrict_ι _ Z)
    obtain ⟨ηZ', hcV, hhV⟩ := Fd.exists_chartClassInv_eq_chartHom_eq A V P hZV hZ hV hk
      (Fd.pullback j ηV) ((ηU.1 ≫ U.ι) ∣_ Z)
      (by rw [Fd.pullback_fst, Category.assoc, ← hbase]; exact morphismRestrict_ι _ Z)
    have hstep : ηZ = ηZ' := Fd.chartHom_injective A Z P hZ hk _ <| by
      rw [hhU, hhV, Fd.chartHom_pullback A U P hU hk j ηU, Fd.chartHom_pullback A V P hV hk j ηV, h]
    rw [← Fd.chartClassInv_pullback, ← Fd.chartClassInv_pullback, ← hcU, ← hcV, hstep]

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/KerChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# An equality of kernel ideal sheaves is local on an open cover of the target

Let `g₁ : Y₁ ⟶ X` and `g₂ : Y₂ ⟶ X` be quasi-compact morphisms of schemes, and let `X` be covered by
the ranges of a family of open immersions `V k ⟶ X`. If the base changes of the two morphisms to
each `V k` have the same kernel, then `g₁` and `g₂` have the same kernel. Two closed immersions into
`X` with the same kernel are isomorphic over `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.KerChart.isoOfKerEq`: the isomorphism over `X` of two closed subschemes
  with the same kernel ideal sheaf

## Main results

* `DCAG.AlgebraicGeometry.KerChart.ideal_ker_eq_of_isPullback`
* `DCAG.AlgebraicGeometry.KerChart.ker_eq_of_forall_chart`
* `DCAG.AlgebraicGeometry.KerChart.isoOfKerEq_hom_comp`: the identification of two closed immersions
  with the same kernel is one over their common target

## References

* [Stacks Project, Tag 01QQ](https://stacks.math.columbia.edu/tag/01QQ)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.AlgebraicGeometry.KerChart

universe u

/-! ### The comparison on one open of the cover -/

/-- Let `V ⟶ X` be an open immersion along which two quasi-compact morphisms to `X` pull back to
morphisms with the same kernel. Then the kernels of the two morphisms agree on the affine opens in
the image of `V`. -/
public theorem ideal_ker_eq_of_isPullback {X Y₁ Y₂ V W₁ W₂ : Scheme.{u}}
    (g₁ : Y₁ ⟶ X) (g₂ : Y₂ ⟶ X) [QuasiCompact g₁] [QuasiCompact g₂]
    (iV : V ⟶ X) [IsOpenImmersion iV]
    (f₁ : W₁ ⟶ V) (iW₁ : W₁ ⟶ Y₁) (H₁ : IsPullback f₁ iW₁ iV g₁)
    (f₂ : W₂ ⟶ V) (iW₂ : W₂ ⟶ Y₂) (H₂ : IsPullback f₂ iW₂ iV g₂)
    (hker : f₁.ker = f₂.ker) (T : V.affineOpens) :
    g₁.ker.ideal ⟨iV ''ᵁ T.1, T.2.image_of_isOpenImmersion iV⟩ =
      g₂.ker.ideal ⟨iV ''ᵁ T.1, T.2.image_of_isOpenImmersion iV⟩ := by
  have e₁ := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion g₁ f₁ iW₁ iV H₁ T
  have e₂ := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion g₂ f₂ iW₂ iV H₂ T
  exact Ideal.comap_injective_of_surjective _
    (ConcreteCategory.bijective_of_isIso (iV.appIso T.1).inv).2 (by rw [← e₁, ← e₂, hker])

/-! ### The reduction to an open cover -/

/-- If `X` is covered by the ranges of a family of open immersions and the two morphisms pulled back
to each member of the family have the same kernel, then the two morphisms have the same kernel. -/
public theorem ker_eq_of_forall_chart {X Y₁ Y₂ : Scheme.{u}} (g₁ : Y₁ ⟶ X) (g₂ : Y₂ ⟶ X)
    [QuasiCompact g₁] [QuasiCompact g₂] {ι : Type*} {V W₁ W₂ : ι → Scheme.{u}}
    (iV : (k : ι) → V k ⟶ X) [∀ k, IsOpenImmersion (iV k)]
    (f₁ : (k : ι) → W₁ k ⟶ V k) (iW₁ : (k : ι) → W₁ k ⟶ Y₁)
    (H₁ : ∀ k, IsPullback (f₁ k) (iW₁ k) (iV k) g₁)
    (f₂ : (k : ι) → W₂ k ⟶ V k) (iW₂ : (k : ι) → W₂ k ⟶ Y₂)
    (H₂ : ∀ k, IsPullback (f₂ k) (iW₂ k) (iV k) g₂)
    (hcov : (⨆ k, (iV k).opensRange) = ⊤)
    (hker : ∀ k, (f₁ k).ker = (f₂ k).ker) :
    g₁.ker = g₂.ker := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun p : (k : ι) × (V k).affineOpens =>
      ⟨iV p.1 ''ᵁ p.2.1, p.2.2.image_of_isOpenImmersion (iV p.1)⟩) ?_ ?_
  · refine top_le_iff.1 ?_
    rw [← hcov]
    refine iSup_le fun k => ?_
    rw [← Scheme.Hom.image_top_eq_opensRange, ← AlgebraicGeometry.iSup_affineOpens_eq_top (V k),
      Scheme.Hom.image_iSup]
    exact iSup_le fun T => le_iSup_of_le ⟨k, T⟩ le_rfl
  · rintro ⟨k, T⟩
    exact ideal_ker_eq_of_isPullback g₁ g₂ (iV k) (f₁ k) (iW₁ k) (H₁ k) (f₂ k) (iW₂ k) (H₂ k)
      (hker k) T

/-! ### Closed immersions with the same kernel -/

/-- The isomorphism over `X` of two closed subschemes with the same kernel ideal sheaf. -/
public def isoOfKerEq {X Z₁ Z₂ : Scheme.{u}} (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] (h : i₁.ker = i₂.ker) : Z₂ ≅ Z₁ :=
  @asIso _ _ _ _ _ (IsClosedImmersion.isIso_lift i₁ i₂ h)

/-- The identification of two closed immersions with the same kernel is one over their common
target. -/
@[reassoc]
public theorem isoOfKerEq_hom_comp {X Z₁ Z₂ : Scheme.{u}} (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] (h : i₁.ker = i₂.ker) :
    (isoOfKerEq i₁ i₂ h).hom ≫ i₁ = i₂ :=
  IsClosedImmersion.lift_fac i₁ i₂ h.le

end DCAG.AlgebraicGeometry.KerChart

end

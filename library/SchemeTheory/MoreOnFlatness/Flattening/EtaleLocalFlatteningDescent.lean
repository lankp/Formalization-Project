/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/EtaleLocalFlatteningDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.EtaleLocalCentreDivisibility
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessTransport
import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FlatCover

/-!
# Descent of flattening blowups along étale coverings

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf`: let `X` be a scheme
  over a quasi-compact and quasi-separated scheme `S`, `F` a quasi-coherent module on `X` and `U` a
  quasi-compact open of `S`. If admissible blowups make the strict transforms of `F` flat étale
  locally on `S` and `X`, then some `U`-admissible blowup of `S` makes the strict transform of `F`
  flat.

## References

* [Stacks Project, Tag 0814](https://stacks.math.columbia.edu/tag/0814)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Consider an étale morphism `e : S' ⟶ S`, a scheme `X'` étale over `X` with a compatible morphism
`f'` to `S'`, and ideals `I` and `J` on `S` and `S'` such that `J` divides the inverse image of `I`
near the image of `y`.  If the strict transform of the inverse image of `F` with respect to `J` is
flat, then the strict transform of `F` with respect to `I` is flat at every point over the image of
`y`. -/
private theorem isFlatOverAt_strictTransformSheaf_of_dvdNear {S X S' X' : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] (e : S' ⟶ S) [Etale e] (j : X' ⟶ X) [Etale j]
    (f' : X' ⟶ S') (hf : j ≫ f = f' ≫ e) (I : S.IdealSheafData) (J : S'.IdealSheafData) (y : X')
    (hJ : DCAG.EtaleCentre.DvdNear J (I.comap e) (f' y))
    (hflat : IsFlatOver (pullback.snd f' (blowUpToBase J)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f' (blowUpToBase J) (exceptionalIdeal J)
        ((Scheme.Modules.pullback j).obj F)))
    (x : ↥(pullback f (blowUpToBase I))) (hx : pullback.fst f (blowUpToBase I) x = j y) :
    IsFlatOverAt (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) x := by
  obtain ⟨W, hyW, K, hK⟩ := hJ
  let a := (f' ⁻¹ᵁ W).ι
  have hw : (a ≫ j) ≫ f = (f' ∣_ W) ≫ W.ι ≫ e := by
    rw [Category.assoc, hf, morphismRestrict_ι_assoc]
  have h := isFlatOver_strictTransformSheaf_mul (f' ∣_ W) (J.comap W.ι) K
    ((Scheme.Modules.pullback (a ≫ j)).obj F)
    (isFlatOver_strictTransformSheaf_of_iso (f' ∣_ W) (J.comap W.ι)
      ((Scheme.Modules.pullbackComp a j).app F)
      (isFlatOver_strictTransformSheaf_restrict f' J ((Scheme.Modules.pullback j).obj F) W hflat))
  rw [← hK, ← Scheme.IdealSheafData.comap_comp] at h
  obtain ⟨k, hk, hiff⟩ :=
    exists_isFlatOverAt_strictTransformSheaf_iff_of_etale f (f' ∣_ W) (W.ι ≫ e) (a ≫ j) hw I F
  obtain ⟨z, rfl⟩ := AlgebraicGeometry.Scheme.exists_fst_eq_of_isPullback hk.flip x ⟨y, hyW⟩ hx
  exact (hiff z).mpr (h z)

/-- Let `X` be a scheme over a quasi-compact and quasi-separated scheme `S`, `F` a quasi-coherent
module on `X` and `U` a quasi-compact open of `S`.  Let `Sᵢ` be finitely many quasi-compact étale
schemes over `S`, `Xᵢ` étale schemes over `X` that cover `X`, with compatible morphisms to `Sᵢ`, and
`Iᵢ` ideals of finite presentation on `Sᵢ` with support outside the inverse image of `U`.  If the
strict transforms of the inverse images of `F` with respect to `Iᵢ` are flat, then for some ideal of
finite presentation on `S` with support outside `U` the strict transform of `F` is flat. -/
@[stacks 0814 "the surjectivity half of condition (1) is not assumed; it is unused"]
theorem exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf {S X : Scheme.{u}}
    [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    (U : S.Opens) (hU : IsCompact (U : Set S)) {ι : Type*} [Finite ι]
    (Sᵢ Xᵢ : ι → Scheme.{u}) (e : ∀ i, Sᵢ i ⟶ S) (j : ∀ i, Xᵢ i ⟶ X)
    (fᵢ : ∀ i, Xᵢ i ⟶ Sᵢ i) (Iᵢ : ∀ i, (Sᵢ i).IdealSheafData)
    (he : ∀ i, Etale (e i) ∧ QuasiCompact (e i)) (hj : ∀ i, Etale (j i))
    (hcoverX : ∀ x : X, ∃ i : ι, ∃ y : Xᵢ i, (j i).base y = x)
    (hcomm : ∀ i, j i ≫ f = fᵢ i ≫ e i)
    (hadm : ∀ i, FinitePresentation (Iᵢ i).subschemeι ∧
      Disjoint (e i ⁻¹ᵁ U : Set (Sᵢ i)) ((Iᵢ i).support : Set (Sᵢ i)))
    (hflat : ∀ i, IsFlatOver
      (pullback.snd (fᵢ i) (blowUpToBase (Iᵢ i))).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf (fᵢ i) (blowUpToBase (Iᵢ i)) (exceptionalIdeal (Iᵢ i))
        ((Scheme.Modules.pullback (j i)).obj F))) :
    ∃ I : S.IdealSheafData,
      FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
      DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
      IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) := by
  obtain ⟨I, hI, hIU, hdvd⟩ :=
    DCAG.EtaleCentre.exists_forall_dvdNear_comap U hU Sᵢ e Iᵢ he hadm
  refine ⟨I, hI, hIU, (DCAG.Blowup.isAdmissibleBlowup_iff U (blowUpToBase I)).mpr
    ⟨I, hI, hIU, Iso.refl _, Category.id_comp _⟩, fun x ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hcoverX (pullback.fst f (blowUpToBase I) x)
  have := (he i).1
  have := hj i
  exact isFlatOverAt_strictTransformSheaf_of_dvdNear f F (e i) (j i) (fᵢ i) (hcomm i) I (Iᵢ i) y
    (hdvd i _) (hflat i) x hy.symm

end AlgebraicGeometry

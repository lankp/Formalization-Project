/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FlatteningNeighborhoodDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.EtaleLocalFlatteningDescent
public import SchemeTheory.MoreOnFlatness.Flattening.FlatteningNeighborhood
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover

/-!
# Descent of flattening blowups

Let `X` be a quasi-compact scheme over a quasi-compact and quasi-separated scheme `S`, `F` a
quasi-coherent module on `X` and `U` a quasi-compact open of `S`.

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_baseOpens`: if
  admissible blowups make the strict transform of `F` flat locally on `S`, then so does some
  `U`-admissible blowup of `S`.
* `exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_flatteningNeighborhoods`:
  the same holds if every point of `X` has a flattening neighbourhood.

## References

* [Stacks Project, Tag 0814](https://stacks.math.columbia.edu/tag/0814)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The descent of flattening blowups along étale coverings, for a family of any size. -/
private theorem exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_etaleCover
    {S X : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace X] (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] (U : S.Opens) (hU : IsCompact (U : Set S)) {ι : Type*}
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
  have hjinst (i : ι) : Etale (j i) := hj i
  obtain ⟨c, hc⟩ := isCompact_univ.elim_finite_subcover
    (fun i : ι ↦ Set.range (j i).base) (fun i ↦ (j i).isOpenMap.isOpen_range)
    fun x _ ↦ by
      obtain ⟨i, y, hy⟩ := hcoverX x
      exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
  refine exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf f F U hU
    (ι := {i : ι // i ∈ c}) (fun i ↦ Sᵢ i.1) (fun i ↦ Xᵢ i.1) (fun i ↦ e i.1) (fun i ↦ j i.1)
    (fun i ↦ fᵢ i.1) (fun i ↦ Iᵢ i.1) (fun i ↦ he i.1) (fun i ↦ hj i.1) ?_
    (fun i ↦ hcomm i.1) (fun i ↦ hadm i.1) fun i ↦ hflat i.1
  intro x
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, y, hy⟩

/-- If every point of `S` has a quasi-compact open neighbourhood `W` with a blowup in a centre of
finite presentation with support outside `U` that makes the strict transform of `F` over `W` flat,
then some such blowup of `S` makes the strict transform of `F` flat. -/
theorem exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_baseOpens
    {S X : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace X] (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] (U : S.Opens) (hU : IsCompact (U : Set S))
    (hlocal : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧ IsCompact (W : Set S) ∧
      ∃ I : W.toScheme.IdealSheafData,
        FinitePresentation I.subschemeι ∧
        Disjoint (W.ι ⁻¹ᵁ U : Set W.toScheme) (I.support : Set W.toScheme) ∧
        IsFlatOver (pullback.snd (f ∣_ W) (blowUpToBase I)).toLRSHom.toShHom
          (DCAG.StrictTransform.sheaf (f ∣_ W) (blowUpToBase I) (exceptionalIdeal I)
            ((Scheme.Modules.pullback (f ⁻¹ᵁ W).ι).obj F))) :
    ∃ I : S.IdealSheafData,
      FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
      DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
      IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) := by
  choose W hsW hWc I hIfp hIdisj hIflat using hlocal
  exact exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_etaleCover f F U hU
    (fun s : S ↦ (W s).toScheme) (fun s : S ↦ (f ⁻¹ᵁ W s).toScheme) (fun s ↦ (W s).ι)
    (fun s ↦ (f ⁻¹ᵁ W s).ι) (fun s ↦ f ∣_ W s) I
    (fun s ↦ ⟨inferInstance, quasiCompact_opens_ι (hWc s)⟩)
    (fun _ ↦ inferInstance) (fun x ↦ ⟨f.base x, ⟨x, hsW (f.base x)⟩, rfl⟩)
    (fun s ↦ (morphismRestrict_ι f (W s)).symm) (fun s ↦ ⟨hIfp s, hIdisj s⟩) hIflat

/-- If every point of `X` has a flattening neighbourhood, then some blowup of `S` in an ideal of
finite presentation with support outside `U` makes the strict transform of `F` flat. -/
theorem exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_flatteningNeighborhoods
    {S X : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace X] (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] (U : S.Opens) (hU : IsCompact (U : Set S))
    (hlocal : ∀ x : X, Nonempty (FlatteningNeighborhood f F U x)) :
    ∃ I : S.IdealSheafData,
      FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
      DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase I) ∧
      IsFlatOver (pullback.snd f (blowUpToBase I)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F) := by
  let D (x : X) := (hlocal x).some
  exact exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_etaleCover f F U hU
    (fun x : X ↦ (D x).base) (fun x : X ↦ (D x).source) (fun x ↦ (D x).toBase)
    (fun x ↦ (D x).toSource) (fun x ↦ (D x).map) (fun x ↦ (D x).center)
    (fun x ↦ ⟨(D x).etale_base, (D x).quasiCompact_base⟩) (fun x ↦ (D x).etale_source)
    (fun x ↦ ⟨x, (D x).point, (D x).point_eq⟩) (fun x ↦ (D x).commutes)
    (fun x ↦ (D x).admissible) fun x ↦ (D x).flat

end AlgebraicGeometry

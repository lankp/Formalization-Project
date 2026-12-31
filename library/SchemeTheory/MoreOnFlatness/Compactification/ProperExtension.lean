/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/ProperExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Compactification.CommonAdmissibleBlowups
public import SchemeTheory.MoreOnFlatness.Compactification.NagataInputs
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications

/-!
# Proper extensions of an open immersion

## Main results

* `AlgebraicGeometry.exists_isAdmissibleBlowup_properExtension`: let `U` be separated and of finite
  type over `S`, `V` a quasi-compact open of `U` and `Y` a compactification of `V` over `S`. Then
  some `V`-admissible blowup of `Y` has an open subscheme that contains `V` and is proper over `U`,
  extending the inclusion of `V`.

## References

* [Stacks Project, Tag 081S](https://stacks.math.columbia.edu/tag/081S)
* [Stacks Project, Tag 0F3Z](https://stacks.math.columbia.edu/tag/0F3Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `u : V ⟶ X` and `v : V ⟶ U` be open immersions over `S`, with `v` quasi-compact.  Then `V`
is an open subscheme of its scheme-theoretic image in `X ×_S U`. -/
private theorem isOpenImmersion_toImage_lift {S X U V : Scheme.{u}} {g : X ⟶ S} {f : U ⟶ S}
    [IsSeparated g] (u : V ⟶ X) (v : V ⟶ U) [IsOpenImmersion u] [QuasiCompact v]
    (h : u ≫ g = v ≫ f) : IsOpenImmersion (pullback.lift u v h).toImage := by
  have : IsImmersion (pullback.lift u v h) := DCAG.AmpleProjectiveImmersion.isImmersion_lift _ _ h
  have : QuasiCompact (pullback.lift u v h ≫ pullback.snd g f) := by rwa [pullback.lift_snd]
  exact isOpenImmersion_toImage _ (Or.inl (QuasiCompact.of_comp _ (pullback.snd g f)))

/-- Let `f : U ⟶ S` be separated and of finite type, `V` a quasi-compact open of `U` and `Y` a
compactification of `V` over `S`.  There are a `V`-admissible blowup `b : Y' ⟶ Y`, an open `V'` of
`Y'` and a proper morphism `V' ⟶ U` over `S` that extends the inclusion of `V`; the image of `V` in
`Y'` is the inverse image of `V` in `Y`. -/
@[stacks 0F3Z]
theorem exists_isAdmissibleBlowup_properExtension
    {S U : Scheme.{u}} (f : U ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S]
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (V : U.Opens) [QuasiCompact V.ι]
    (j : CompactificationOf (Over.mk (V.ι ≫ f))) :
    ∃ (Y' : Scheme.{u}) (b : Y' ⟶ j.space) (V' : Y'.Opens)
      (e : V.toScheme ⟶ V'.toScheme) (p : V'.toScheme ⟶ U),
      DCAG.Blowup.IsAdmissibleBlowup j.immersion.opensRange b ∧
        IsOpenImmersion e ∧
        Set.range (e ≫ V'.ι).base =
          (b ⁻¹ᵁ j.immersion.opensRange : Y'.Opens) ∧
        e ≫ V'.ι ≫ b = j.immersion ∧
        IsProper p ∧
        e ≫ p = V.ι ∧ p ≫ f = V'.ι ≫ b ≫ j.toBase := by
  have := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace (Over.mk (V.ι ≫ f)).left :=
    (quasiCompact_iff_compactSpace V.ι).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated j.toBase
  have := (quasiCompact_iff_compactSpace j.toBase).mp inferInstance
  have hW : IsCompact (j.immersion.opensRange : Set j.space) :=
    isCompact_range j.immersion.continuous
  have hj : j.immersion ≫ j.toBase = V.ι ≫ f := by
    simp [CompactificationOf.immersion, CompactificationOf.toBase]
  let s : V.toScheme ⟶ pullback j.toBase f := pullback.lift j.immersion V.ι hj
  have : IsOpenImmersion s.toImage := isOpenImmersion_toImage_lift _ _ hj
  have hs := isIso_pullback_snd_imageι_comp (pullback.fst j.toBase f) j.immersion hW s
    (pullback.lift_fst _ _ _)
  have hsW : s.toImage ≫ s.imageι ≫ pullback.fst j.toBase f = j.immersion := by simp [s]
  have hle := opensRange_eq_preimage_of_isIso_pullbackSnd s.toImage _ j.immersion hsW
  have := (isIso_morphismRestrict_iff_isIso_pullback_snd _ _).mpr hs
  obtain ⟨Y', b, V', t, hb, ht, hbt⟩ := exists_isAdmissibleBlowup_isOpenImmersion_of_isIso
    (s.imageι ≫ pullback.fst j.toBase f) j.immersion.opensRange hW
  obtain ⟨e, he⟩ := exists_section_of_isAdmissibleBlowup ht s.toImage hle.le
  have : IsProper t := ht.isProper
  have : IsOpenImmersion e := isOpenImmersion_lift_admissibleBlowup s.toImage t e (hle ▸ ht) he
  have heb : (e ≫ V'.ι) ≫ b = j.immersion := by
    rw [Category.assoc, hbt, reassoc_of% he, hsW]
  have := (isIso_morphismRestrict_iff_isIso_pullback_snd b _).mp
    (isIso_morphismRestrict_of_isAdmissibleBlowup _ b hb)
  refine ⟨Y', b, V', e, t ≫ s.imageι ≫ pullback.snd j.toBase f, hb, inferInstance,
    congrArg SetLike.coe (opensRange_eq_preimage_of_isIso_pullbackSnd (e ≫ V'.ι) b _ heb),
    by rw [← heb, Category.assoc], inferInstance, by simp [reassoc_of% he, s], ?_⟩
  rw [reassoc_of% hbt, Category.assoc, Category.assoc, pullback.condition]

end AlgebraicGeometry

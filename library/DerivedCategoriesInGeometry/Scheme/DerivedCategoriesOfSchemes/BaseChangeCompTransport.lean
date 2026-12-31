/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/BaseChangeCompTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeCompAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeCompLocal
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.AlongAnIsomorphism

/-!
# The base change composition and isomorphic squares

The composition `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E ⟶ Rf'_*E'` of the derived base change map with the image
of a morphism `ψ : L(g')^*E ⟶ E'` is invertible for a commutative square of schemes if it is for an
isomorphic square and the pulled back morphism.  For affine opens `U ⊆ X`, `V ⊆ S` and
`V' ⊆ g⁻¹(V)` with `U ⊆ f⁻¹(V)`, this applies to the square of spectra of their coordinate rings.
See also [Stacks, Tag 0DJ9].

## Main results

* `DCAG.Cohomology.BaseChangeCover.isIso_comp_of_isIso_comp_of_iso`: transport along an isomorphism
  of squares.
* `DCAG.Cohomology.BaseChangeCover.repGood_of_chart`: the composition for an affine open, from the
  square of spectra.

## References

* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChangeCover

open _root_.AlgebraicGeometry DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Derived pullback along an isomorphism of schemes reflects isomorphisms. -/
theorem isIso_of_isIso_derivedPullback_map {A B : Scheme.{u}} (h : A ⟶ B) [IsIso h]
    {E F : DerivedCategory (SheafOfModules.{u} (structureSheafRing B.toSheafedSpace))}
    (x : E ⟶ F) (hx : IsIso ((derivedPullback h.toLRSHom.toShHom).map x)) : IsIso x := by
  let e : A.toSheafedSpace ≅ B.toSheafedSpace :=
    (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace).mapIso (asIso h)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ x
    (DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackEquivalence e).functor hx _

/-- The derived base change map of a square whose horizontal morphisms are isomorphisms is
invertible. -/
private theorem isIso_derivedBaseChangeMap_of_iso_horiz {A B C D : Scheme.{u}} (i : A ⟶ B)
    (a : A ⟶ C) (b : B ⟶ D) (k : C ⟶ D) [IsIso i] [IsIso k] (w : i ≫ b = a ≫ k)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing B.toSheafedSpace))) :
    IsIso (derivedBaseChangeMap i.toLRSHom.toShHom a.toLRSHom.toShHom b.toLRSHom.toShHom
      k.toLRSHom.toShHom (comp_toShHom_of_comm w) E) :=
  isIso_derivedBaseChangeMap_of_isOpenImmersions _ _ _ _
    (AlgebraicGeometry.isPullback_toShHom_of_isOpenImmersion i a b k
      (IsPullback.of_horiz_isIso ⟨w⟩)) E

/-- **Transport of the base change composition along an isomorphism of squares.**  Let `iZ`, `iZ'`,
`iT`, `iT'` be isomorphisms from the square of `gZ₂`, `fZ₂`, `fZ₂'`, `gT₂` to the square of `gZ₁`,
`fZ₁`, `fZ₁'`, `gT₁`.  If the composition for the first square and the pullback of `ψ` is
invertible, then so is the one for the second square and `ψ`. -/
theorem isIso_comp_of_isIso_comp_of_iso {Z₁ Z₁' T₁ T₁' Z₂ Z₂' T₂ T₂' : Scheme.{u}}
    (gZ₁ : Z₁' ⟶ Z₁) (fZ₁ : Z₁ ⟶ T₁) (fZ₁' : Z₁' ⟶ T₁') (gT₁ : T₁' ⟶ T₁)
    (hq₁ : gZ₁ ≫ fZ₁ = fZ₁' ≫ gT₁)
    (gZ₂ : Z₂' ⟶ Z₂) (fZ₂ : Z₂ ⟶ T₂) (fZ₂' : Z₂' ⟶ T₂') (gT₂ : T₂' ⟶ T₂)
    (hq₂ : gZ₂ ≫ fZ₂ = fZ₂' ≫ gT₂)
    (iZ : Z₂ ⟶ Z₁) (iZ' : Z₂' ⟶ Z₁') (iT : T₂ ⟶ T₁) (iT' : T₂' ⟶ T₁')
    [IsIso iZ] [IsIso iZ'] [IsIso iT] [IsIso iT']
    (hg : gZ₂ ≫ iZ = iZ' ≫ gZ₁) (h₁ : iZ ≫ fZ₁ = fZ₂ ≫ iT) (h₂ : iZ' ≫ fZ₁' = fZ₂' ≫ iT')
    (hT : gT₂ ≫ iT = iT' ≫ gT₁)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z₁.toSheafedSpace)))
    (E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z₁'.toSheafedSpace)))
    (ψ : (derivedPullback gZ₁.toLRSHom.toShHom).obj E ⟶ E')
    (h : IsIso (derivedBaseChangeMap gZ₂.toLRSHom.toShHom fZ₂'.toLRSHom.toShHom
        fZ₂.toLRSHom.toShHom gT₂.toLRSHom.toShHom (comp_toShHom_of_comm hq₂)
        ((derivedPullback iZ.toLRSHom.toShHom).obj E) ≫
      (derivedPushforward fZ₂'.toLRSHom.toShHom).map
        (pullDatum gZ₂.toLRSHom.toShHom iZ'.toLRSHom.toShHom iZ.toLRSHom.toShHom
          gZ₁.toLRSHom.toShHom (comp_toShHom_of_comm hg) E E' ψ))) :
    IsIso (derivedBaseChangeMap gZ₁.toLRSHom.toShHom fZ₁'.toLRSHom.toShHom fZ₁.toLRSHom.toShHom
        gT₁.toLRSHom.toShHom (comp_toShHom_of_comm hq₁) E ≫
      (derivedPushforward fZ₁'.toLRSHom.toShHom).map ψ) := by
  have := isIso_derivedBaseChangeMap_of_iso_horiz iZ fZ₂ fZ₁ iT h₁ E
  have := isIso_derivedBaseChangeMap_of_iso_horiz iZ' fZ₂' fZ₁' iT' h₂ E'
  exact isIso_of_isIso_derivedPullback_map iT' _
    (isIso_derivedPullback_map_comp_of_chart gZ₁.toLRSHom.toShHom fZ₁'.toLRSHom.toShHom
      fZ₁.toLRSHom.toShHom gT₁.toLRSHom.toShHom (comp_toShHom_of_comm hq₁) iZ.toLRSHom.toShHom
      iZ'.toLRSHom.toShHom fZ₂.toLRSHom.toShHom fZ₂'.toLRSHom.toShHom gZ₂.toLRSHom.toShHom
      gT₂.toLRSHom.toShHom iT.toLRSHom.toShHom iT'.toLRSHom.toShHom (comp_toShHom_of_comm hg)
      (comp_toShHom_of_comm hq₂) (comp_toShHom_of_comm h₁) (comp_toShHom_of_comm h₂)
      (comp_toShHom_of_comm hT) E E' ψ h)

/-- Whether the composition for a pulled back morphism is invertible depends on the two morphisms
along which it is pulled back only up to equality. -/
theorem isIso_comp_pullDatum_congr {W W' X X' T T' : Scheme.{u}} (gW : W' ⟶ W) (fW : W ⟶ T)
    (fW' : W' ⟶ T') (gT : T' ⟶ T) (hq : gW ≫ fW = fW' ≫ gT) (g' : X' ⟶ X) {e₁ e₂ : W ⟶ X}
    {e₁' e₂' : W' ⟶ X'} (h : e₁ = e₂) (h' : e₁' = e₂') (w₁ : gW ≫ e₁ = e₁' ≫ g')
    (w₂ : gW ≫ e₂ = e₂' ≫ g')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X'.toSheafedSpace)))
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') :
    IsIso (derivedBaseChangeMap gW.toLRSHom.toShHom fW'.toLRSHom.toShHom fW.toLRSHom.toShHom
        gT.toLRSHom.toShHom (comp_toShHom_of_comm hq)
          ((derivedPullback e₁.toLRSHom.toShHom).obj K) ≫
      (derivedPushforward fW'.toLRSHom.toShHom).map
        (pullDatum gW.toLRSHom.toShHom e₁'.toLRSHom.toShHom e₁.toLRSHom.toShHom
          g'.toLRSHom.toShHom (comp_toShHom_of_comm w₁) K K' φ)) ↔
    IsIso (derivedBaseChangeMap gW.toLRSHom.toShHom fW'.toLRSHom.toShHom fW.toLRSHom.toShHom
        gT.toLRSHom.toShHom (comp_toShHom_of_comm hq)
          ((derivedPullback e₂.toLRSHom.toShHom).obj K) ≫
      (derivedPushforward fW'.toLRSHom.toShHom).map
        (pullDatum gW.toLRSHom.toShHom e₂'.toLRSHom.toShHom e₂.toLRSHom.toShHom
          g'.toLRSHom.toShHom (comp_toShHom_of_comm w₂) K K' φ)) := by
  subst h h'
  rfl

/-- The morphism `Spec Γ(Y, W) ⟶ Y` of an affine open `W` has the range of any open immersion with
image `W`. -/
private theorem range_fromSpec_eq_of_range_eq {Y Z : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W)
    {j : Z ⟶ Y} [IsOpenImmersion j] (hr : j.opensRange = W) :
    Set.range hW.fromSpec = Set.range j := by
  rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hr]
  exact congrArg SetLike.coe hW.opensRange_fromSpec

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- Let `j : Z ⟶ X`, `iT : T ⟶ S` and `iT' : T' ⟶ S'` be open immersions with the images of `U`, `V`
and `V'` in a chart of a cartesian square.  Then the square of spectra of the chart is isomorphic
to any cartesian square with sides `Z ⟶ T` and `T' ⟶ T` that is compatible with these immersions. -/
private theorem exists_squareIso_of_chart (sq : IsPullback g' f' f g)
    (ch : BaseChangeChart f g f' g') {Z Z' T T' : Scheme.{u}} {j : Z ⟶ X} {j' : Z' ⟶ X'}
    {fZ : Z ⟶ T} {fZ' : Z' ⟶ T'} {gZ : Z' ⟶ Z} {iT : T ⟶ S} {iT' : T' ⟶ S'} {gT : T' ⟶ T}
    [IsOpenImmersion j] [IsOpenImmersion iT] [IsOpenImmersion iT']
    (eU : Set.range ch.incU = Set.range j) (eV : Set.range ch.incV = Set.range iT)
    (eV' : Set.range ch.incV' = Set.range iT') (hT : gT ≫ iT = iT' ≫ g) (hf : fZ ≫ iT = j ≫ f)
    (hf' : fZ' ≫ iT' = j' ≫ f') (hg : gZ ≫ j = j' ≫ g') (hq : IsPullback gZ fZ' fZ gT) :
    ∃ (iZ : Spec ch.A ⟶ Z) (iZ' : Spec ch.A' ⟶ Z') (iR : Spec ch.R ⟶ T) (iR' : Spec ch.R' ⟶ T'),
      IsIso iZ ∧ IsIso iZ' ∧ IsIso iR ∧ IsIso iR' ∧ iZ ≫ j = ch.incU ∧ iZ' ≫ j' = ch.incU' ∧
      Spec.map ch.c ≫ iZ = iZ' ≫ gZ ∧ iZ ≫ fZ = Spec.map ch.a ≫ iR ∧
      iZ' ≫ fZ' = Spec.map ch.d ≫ iR' ∧ Spec.map ch.b ≫ iR = iR' ≫ gT := by
  have := ch.isOpenImmersion_incU
  have := ch.isOpenImmersion_incV
  have := ch.isOpenImmersion_incV'
  have hiZ := IsOpenImmersion.isoOfRangeEq_hom_fac ch.incU j eU
  have hiR := IsOpenImmersion.isoOfRangeEq_hom_fac ch.incV iT eV
  have hiR' := IsOpenImmersion.isoOfRangeEq_hom_fac ch.incV' iT' eV'
  have h₁ : (IsOpenImmersion.isoOfRangeEq ch.incU j eU).hom ≫ fZ =
      Spec.map ch.a ≫ (IsOpenImmersion.isoOfRangeEq ch.incV iT eV).hom := by
    rw [← cancel_mono iT, Category.assoc, hf, ← Category.assoc, hiZ, Category.assoc, hiR, ch.wU]
  have hb : Spec.map ch.b ≫ (IsOpenImmersion.isoOfRangeEq ch.incV iT eV).hom =
      (IsOpenImmersion.isoOfRangeEq ch.incV' iT' eV').hom ≫ gT := by
    rw [← cancel_mono iT, Category.assoc, hiR, Category.assoc, hT, ← Category.assoc, hiR',
      ch.wV']
  have hpb := (isPullback_SpecMap_of_isPushout _ _ _ _ ch.isPushout).of_iso (Iso.refl _)
    (IsOpenImmersion.isoOfRangeEq ch.incU j eU) (IsOpenImmersion.isoOfRangeEq ch.incV' iT' eV')
    (IsOpenImmersion.isoOfRangeEq ch.incV iT eV) (Category.id_comp _).symm
    (Category.id_comp _).symm h₁.symm hb
  have hfst := hpb.isoIsPullback_hom_fst _ _ hq
  have hsnd := hpb.isoIsPullback_hom_snd _ _ hq
  refine ⟨_, (hpb.isoIsPullback _ _ hq).hom, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, hiZ, sq.hom_ext ?_ ?_, hfst.symm, h₁, hsnd, hb⟩
  · rw [Category.assoc, ← hg, ← Category.assoc, hfst, Category.assoc, hiZ, ch.wU'U]
  · rw [Category.assoc, ← hf', ← Category.assoc, hsnd, Category.assoc, hiR', ch.wU'V']

/-- **The base change composition for an affine open, from the square of spectra.**  Let `U ⊆ X`,
`V ⊆ S` and `V' ⊆ g⁻¹(V)` be affine opens with `U ⊆ f⁻¹(V)`.  If the composition is invertible for
the square of spectra of their coordinate rings and the pullback of `φ`, then it is invertible for
`U` over `V' ⟶ V`. -/
theorem repGood_of_chart (sq : IsPullback g' f' f g) (V : S.Opens) (V' : S'.Opens)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ g ⁻¹ᵁ V) (U : X.Opens)
    (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X'.toSheafedSpace)))
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K')
    (H : let ch := BaseChangeChart.ofAffineOpens sq U V V' hU hV hV' hUV hle
      IsIso (derivedBaseChangeMap (Spec.map ch.c).toLRSHom.toShHom
          (Spec.map ch.d).toLRSHom.toShHom (Spec.map ch.a).toLRSHom.toShHom
          (Spec.map ch.b).toLRSHom.toShHom
          (comp_toShHom_of_comm (isPullback_SpecMap_of_isPushout _ _ _ _ ch.isPushout).w)
          ((derivedPullback ch.incU.toLRSHom.toShHom).obj K) ≫
        (derivedPushforward (Spec.map ch.d).toLRSHom.toShHom).map
          (pullDatum (Spec.map ch.c).toLRSHom.toShHom ch.incU'.toLRSHom.toShHom
            ch.incU.toLRSHom.toShHom g'.toLRSHom.toShHom (comp_toShHom_of_comm ch.wU'U.symm)
            K K' φ))) :
    repGood% f f' g' V.ι V'.ι (g.resLE V V' hle) K K' φ U := by
  intro Z Z' j j' fZ fZ' gZ _ _ hr hf hf' hg hq
  let ch := BaseChangeChart.ofAffineOpens sq U V V' hU hV hV' hUV hle
  have hsp := isPullback_SpecMap_of_isPushout _ _ _ _ ch.isPushout
  obtain ⟨iZ, iZ', iT, iT', _, _, _, _, hiZ, hiZ', hg₂, h₁, h₂, hT⟩ :=
    exists_squareIso_of_chart sq ch (range_fromSpec_eq_of_range_eq hU hr)
      (range_fromSpec_eq_of_range_eq hV V.opensRange_ι)
      (range_fromSpec_eq_of_range_eq hV' V'.opensRange_ι) (Scheme.Hom.resLE_comp_ι g hle)
      hf hf' hg hq
  refine isIso_comp_of_isIso_comp_of_iso gZ fZ fZ' (g.resLE V V' hle) hq.w (Spec.map ch.c)
    (Spec.map ch.a) (Spec.map ch.d) (Spec.map ch.b) hsp.w iZ iZ' iT iT' hg₂ h₁ h₂ hT _ _ _ ?_
  refine (isIso_bc_iff_of_iso _ _ _ _ _ _ _ _ _
    (pullDatum_comp (Spec.map ch.c).toLRSHom.toShHom iZ'.toLRSHom.toShHom
      iZ.toLRSHom.toShHom gZ.toLRSHom.toShHom j'.toLRSHom.toShHom j.toLRSHom.toShHom
      g'.toLRSHom.toShHom (comp_toShHom_of_comm hg₂) (comp_toShHom_of_comm hg) K K' φ)).2 ?_
  exact (isIso_comp_pullDatum_congr (Spec.map ch.c) (Spec.map ch.a) (Spec.map ch.d)
    (Spec.map ch.b) hsp.w g' hiZ.symm hiZ'.symm ch.wU'U.symm
    (by rw [← Category.assoc, hg₂, Category.assoc, hg, Category.assoc]) K K' φ).1 H

end DCAG.Cohomology.BaseChangeCover

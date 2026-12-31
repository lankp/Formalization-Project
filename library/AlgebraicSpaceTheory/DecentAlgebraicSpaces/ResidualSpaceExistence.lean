/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidualSpaceExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceAt
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaDesc
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.TopologiesOnSchemes.ResidueFieldInBigSite

/-!
# Existence of the residual space at a point

Every point `x` of an algebraic space `X` has a residual space (Stacks 06R0): a monomorphism
`Z ⟶ X` from a reduced, locally Noetherian algebraic space whose only point maps to `x`.

## Main definitions

* `AlgebraicGeometry.Space.presentationOfAtlas`: the presentation of an algebraic space by an étale
  atlas and its kernel pair (Stacks 0263).
* `AlgebraicGeometry.Space.presentationOfIsAlgebraicSpace`: the same for a chosen atlas.

## Main results

* `AlgebraicGeometry.Space.exists_isResidualSpaceAt`: the existence of the residual space
  (Stacks 06QZ).

## Implementation notes

Let `a : U ⟶ X` be an étale atlas, `u` a point of `U` over `x` and `W` the spectrum of its residue
field.  The composite `b : W ⟶ U ⟶ X` has the kernel pair `R = W ×_X W`, a subscheme of
`U ×_X W`, which is étale over `W`.  A monomorphism into a scheme étale over a field is étale
(Stacks 03DP and 03PC), so `R` is an étale equivalence relation and `Z = W/R` is an algebraic space
(Stacks 02WW).  The morphism `Z ⟶ X` is a monomorphism since `b` and `W ⟶ Z` have the same kernel
pair.  The Stacks Project takes for `W` the disjoint union over all points `u` above `x`; one of
them is enough.

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 0263](https://stacks.math.columbia.edu/tag/0263)
* [Stacks Project, Tag 03DP](https://stacks.math.columbia.edu/tag/03DP)
* [Stacks Project, Tag 03PC](https://stacks.math.columbia.edu/tag/03PC)
* [Stacks Project, Tag 06QZ](https://stacks.math.columbia.edu/tag/06QZ)
* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- A monomorphism into a scheme étale over a field is étale. -/
private theorem etale_of_mono_of_etale_spec {Y V : Scheme.{u}} {k : Type u} [Field k]
    (m : Y ⟶ V) (e : V ⟶ Spec (.of k)) [Mono m] [Etale e] : Etale m := by
  obtain ⟨I, K, _, _, _, _, i, -⟩ :=
    (etale_iff_iso_coproduct_spectra_finite_separable k e).mp inferInstance
  obtain ⟨J, j, hj⟩ := exists_iso_coproduct_spec_of_mono K (m ≫ i.hom)
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  have : Etale (Sigma.desc fun l : J ↦ Sigma.ι (fun i : I ↦ Spec (.of (K i))) l.1) :=
    IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  rw [← Category.comp_id m, ← i.hom_inv_id, ← Category.assoc, ← hj]
  infer_instance

namespace Space

open DCAG.Groupoids

section KernelPair

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : BigFppfOver B S hS}

/-- The kernel pair of a morphism `a : U ⟶ X` is an étale equivalence relation if its projections
are étale. -/
private theorem isEtaleEquivalenceRelation_of_isPullback {a : yoneda.obj U ⟶ X} {s t : R ⟶ U}
    (h : IsPullback (yoneda.map t) (yoneda.map s) a a)
    (hs : Etale ((BigFppfOver.toScheme B S hS).map s))
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t)) :
    IsEtaleEquivalenceRelation (relation B S hS s t) := by
  have h₁ : PreRelation.source (relation B S hS s t) = (Over.post B.inclusion).map s :=
    prod.lift_snd _ _
  have h₂ : PreRelation.target (relation B S hS s t) = (Over.post B.inclusion).map t :=
    prod.lift_fst _ _
  exact
    { isEquivalenceRelation := h₁ ▸ h₂ ▸ isEquivalenceRelation_of_isPullback B S hS a t s h
      etale_source := h₁ ▸ hs
      etale_target := h₂ ▸ ht }

/-- The presentation of an algebraic space `X` attached to a surjective étale morphism
`a : U ⟶ X`: the relation is the kernel pair `U ×_X U`. -/
noncomputable def presentationOfAtlas (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (hasurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (haetale : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    Presentation B S hS X hX :=
  have h : IsPullback (yoneda.map (yoneda.preimage (haetale.1.fst a)))
      (yoneda.map (haetale.1.snd a)) a a := by
    simpa using haetale.1.isPullback a
  { U := U
    R := haetale.1.pullback a
    target := yoneda.preimage (haetale.1.fst a)
    source := haetale.1.snd a
    isEtaleEquivalenceRelation := by
      exact isEtaleEquivalenceRelation_of_isPullback B S hS h (haetale.2 a _ _ h)
        (haetale.2 a _ _ h.flip)
    toSpace := a
    surjective := hasurj
    etale := haetale
    isPullback := h }

/-- A presentation of an algebraic space, by a chosen surjective étale atlas and its kernel
pair. -/
noncomputable def presentationOfIsAlgebraicSpace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) : Presentation B S hS X hX :=
  presentationOfAtlas B S hS X hX hX.exists_atlas.choose hX.exists_atlas.choose_spec.choose
    hX.exists_atlas.choose_spec.choose_spec.1 hX.exists_atlas.choose_spec.choose_spec.2

/-- Let `q : U ⟶ Z` be a locally surjective morphism to a sheaf and `d : Z ⟶ X`.  If `q` and
`q ≫ d` have the same kernel pair, then `d` is a monomorphism. -/
private theorem mono_of_isPullback_of_isLocallySurjective
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Z)
    (q : yoneda.obj U ⟶ Z) (d : Z ⟶ X) {s t : R ⟶ U}
    [Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) q]
    (hq : yoneda.map t ≫ q = yoneda.map s ≫ q) {b : yoneda.obj U ⟶ X} (hb : q ≫ d = b)
    (h : IsPullback (yoneda.map t) (yoneda.map s) b b) : Mono d := by
  subst hb
  let J := BigFppfOver.topology B S hS
  refine (NatTrans.mono_iff_mono_app d).2 fun T ↦ (mono_iff_injective _).2 fun z₁ z₂ hz ↦ ?_
  refine (((isSheaf_iff_isSheaf_of_type J Z).1 hZ).isSeparated _ (J.intersection_covering
    (Presheaf.imageSieve_mem J q z₁) (Presheaf.imageSieve_mem J q z₂))).ext ?_
  rintro V f ⟨⟨v₁, h₁⟩, ⟨v₂, h₂⟩⟩
  have hv : (q ≫ d).app (op V) v₁ = (q ≫ d).app (op V) v₂ := by
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, h₁, h₂, NatTrans.naturality_apply,
      NatTrans.naturality_apply, hz]
  have hv' : yoneda.map v₁ ≫ q ≫ d = yoneda.map v₂ ≫ q ≫ d :=
    yonedaEquiv.injective (by simpa [yonedaEquiv_apply] using hv)
  have hw : yoneda.map v₁ ≫ q = yoneda.map v₂ ≫ q :=
    calc yoneda.map v₁ ≫ q
      _ = h.lift _ _ hv' ≫ yoneda.map t ≫ q := by rw [← Category.assoc, h.lift_fst]
      _ = yoneda.map v₂ ≫ q := by rw [hq, ← Category.assoc, h.lift_snd]
  rw [← h₁, ← h₂]
  simpa [yonedaEquiv_apply] using congrArg yonedaEquiv hw

end KernelPair

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `W` be the spectrum of a field, `g : W ⟶ U` a monomorphism and `a : U ⟶ X` étale.  Then
the projections of the kernel pair of `g ≫ a` are étale. -/
private theorem etale_of_isPullback_of_mono {k : Type u} [Field k] {R U W : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj W ≅ Spec (.of k)) (g : W ⟶ U) [Mono g]
    {a : yoneda.obj U ⟶ X}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) {s t : R ⟶ W}
    (h : IsPullback (yoneda.map t) (yoneda.map s) (yoneda.map g ≫ a) (yoneda.map g ≫ a)) :
    Etale ((BigFppfOver.toScheme B S hS).map s) := by
  have hP := ha.1.isPullback (yoneda.map g ≫ a)
  have hsnd : Etale ((BigFppfOver.toScheme B S hS).map (ha.1.snd (yoneda.map g ≫ a))) :=
    ha.2 _ _ _ hP
  let m : R ⟶ ha.1.pullback (yoneda.map g ≫ a) := yoneda.preimage
    (hP.lift (yoneda.map t ≫ yoneda.map g) (yoneda.map s) (by rw [Category.assoc, h.w]))
  have hm₁ : yoneda.map m ≫ ha.1.fst (yoneda.map g ≫ a) = yoneda.map (t ≫ g) := by
    rw [yoneda.map_preimage, hP.lift_fst, Functor.map_comp]
  have hm₂ : m ≫ ha.1.snd (yoneda.map g ≫ a) = s := yoneda.map_injective <| by
    rw [Functor.map_comp, yoneda.map_preimage, hP.lift_snd]
  have : Mono m := ⟨fun v w hvw ↦ by
    refine yoneda.map_injective (h.hom_ext ?_ ?_) <;> rw [← Functor.map_comp, ← Functor.map_comp]
    · refine congrArg _ ((cancel_mono g).1 (yoneda.map_injective ?_))
      simpa [← hm₁] using congrArg (fun c ↦ yoneda.map c ≫ ha.1.fst (yoneda.map g ≫ a)) hvw
    · rw [← hm₂, reassoc_of% hvw]⟩
  have : Etale ((BigFppfOver.toScheme B S hS).map m) := etale_of_mono_of_etale_spec _
    ((BigFppfOver.toScheme B S hS).map (ha.1.snd (yoneda.map g ≫ a)) ≫ e.hom)
  rw [← hm₂, Functor.map_comp]
  infer_instance

/-- Let `W` be the spectrum of a field and `b : W ⟶ X` a morphism that factors as a monomorphism
`W ⟶ U` and an étale morphism `U ⟶ X`.  Then `b` factors as a surjective étale morphism to an
algebraic space `Z` and a monomorphism `Z ⟶ X`. -/
private theorem exists_surjective_etale_mono_fac {k : Type u} [Field k] {U W : BigFppfOver B S hS}
    (hX : IsAlgebraicSpace B S hS X)
    (e : (BigFppfOver.toScheme B S hS).obj W ≅ Spec (.of k)) (g : W ⟶ U) [Mono g]
    {a : yoneda.obj U ⟶ X}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    ∃ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (q : yoneda.obj W ⟶ Z) (d : Z ⟶ X),
      IsAlgebraicSpace B S hS Z ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q ∧ Mono d ∧ q ≫ d = yoneda.map g ≫ a := by
  have hb : yoneda.relativelyRepresentable (yoneda.map g ≫ a) :=
    MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.map _ g) ha.1
  let t := yoneda.preimage (hb.fst (yoneda.map g ≫ a))
  let s := hb.snd (yoneda.map g ≫ a)
  have h : IsPullback (yoneda.map t) (yoneda.map s) (yoneda.map g ≫ a) (yoneda.map g ≫ a) := by
    simpa [t, s] using hb.isPullback (yoneda.map g ≫ a)
  have := isEtaleEquivalenceRelation_of_isPullback B S hS h
    (etale_of_isPullback_of_mono B S hS e g ha h)
    (etale_of_isPullback_of_mono B S hS e g ha h.flip)
  have hZ := isAlgebraicSpace_quotient B S hS s t
  have hq := quotientMap_isPullback B S hS s t
  have hsurj := quotientMap_surjective B S hS s t
  have hetale := quotientMap_etale B S hS s t
  obtain ⟨d, hd, -⟩ := existsUnique_desc_of_surjective_etale_atlas B S hS hZ.isSheaf _ hq hsurj
    hetale hX.isSheaf _ h.w
  have := isLocallySurjective_of_surjective_etale B S hS _ hsurj hetale
  exact ⟨_, _, d, hZ, hsurj, hetale, mono_of_isPullback_of_isLocallySurjective B S hS hZ.isSheaf _ d
    hq.w hd h, hd⟩

/-- **Stacks 06QZ**, existence.  Every point of an algebraic space has a residual space. -/
@[stacks 06QZ "existence"]
theorem exists_isResidualSpaceAt (hXalg : IsAlgebraicSpace B S hS X) (x : points B S hS X) :
    ∃ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : Z ⟶ X), IsResidualSpaceAt B S hS X x f := by
  obtain ⟨U, a, hsurj, hetale⟩ := hXalg.exists_atlas
  obtain ⟨v, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hXalg U a).1 hsurj x
  let u := pointsToScheme B S hS U v
  have hu := B.contains_spec_residueField U.left.property u
  let W := residueFieldObject B S hS U u hu
  let g : W ⟶ U := residueFieldMap B S hS U u hu
  have := mono_yoneda_map_residueFieldMap B S hS U u hu
  have : Mono g := yoneda.mono_of_mono_map this
  obtain ⟨Z, q, d, hZ, hqs, hqe, hd, hqd⟩ :=
    exists_surjective_etale_mono_fac B S hS hXalg (k := U.left.1.residueField u) (Iso.refl _) g
      hetale
  have hpts := (presheafSurjective_iff_isSurjective_yoneda B S hS Z hZ W q).1 hqs
  have hg (w) : pointsMap B S hS (yoneda.obj W) (yoneda.map g) w = v := by
    rw [pointsMap_yoneda_map_residueFieldMap]
    exact injective_pointsToScheme B S hS U (pointsToScheme_presheafPoint B S hS U u hu)
  have hdx (z) : pointsMap B S hS Z d z = pointsMap B S hS (yoneda.obj U) a v := by
    obtain ⟨w, rfl⟩ := hpts z
    rw [← pointsMap_comp_apply, hqd, pointsMap_comp_apply, hg]
  exact ⟨Z, d, hZ, hd, ⟨W, q, hqs, hqe, inferInstanceAs (IsReduced (Spec (.of _)))⟩,
    ⟨W, q, hqs, hqe, inferInstanceAs (IsLocallyNoetherian (Spec (.of _)))⟩,
    ⟨pointsMap B S hS _ q ((pointsEquivScheme B S hS W).symm
      (IsLocalRing.closedPoint (U.left.1.residueField u)))⟩,
    ⟨fun z₁ z₂ ↦ pointsMap_injective_of_mono B S hS d ((hdx z₁).trans (hdx z₂).symm)⟩, hdx⟩

end Space

end AlgebraicGeometry

end

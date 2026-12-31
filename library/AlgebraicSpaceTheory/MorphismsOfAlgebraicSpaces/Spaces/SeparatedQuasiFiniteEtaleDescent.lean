/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedQuasiFiniteEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties

/-!
# Descent of representability along a surjective étale morphism

Let `Z ⟶ W` be a separated and locally quasi-finite morphism from an algebraic space to a scheme and
`T' ⟶ W` a surjective étale morphism of schemes. If `Z ×_W T'` is a scheme, then so is `Z`. This is
the last step of Stacks 03XW.

## References

* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
* [Stacks Project, Tag 02W5](https://stacks.math.columbia.edu/tag/02W5)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `A` be a presheaf that is represented by a scheme `a`. If the morphism of schemes `a ⟶ T'`
has `P`, then every base change of `A ⟶ T'` has `P`. -/
theorem presheaf_inverseImage_of_isRepresentable (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] [P.IsStableUnderBaseChange]
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T' : BigFppfOver B S hS} {g : A ⟶ yoneda.obj T'}
    {a : BigFppfOver B S hS} (e : yoneda.obj a ≅ A)
    (hP : P ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (e.hom ≫ g)))) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf g := by
  have h1 : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (yoneda.map (yoneda.preimage (e.hom ≫ g))) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 hP
  rw [Functor.map_preimage] at h1
  rw [show g = e.inv ≫ e.hom ≫ g by rw [Iso.inv_hom_id_assoc]]
  exact MorphismProperty.RespectsIso.precomp _ _ _ h1

/-! ### The image of an étale morphism -/

/-- An étale morphism of schemes is the composite of a surjective étale morphism and an open
immersion. A morphism whose image lies in that of the étale morphism factors through the open
immersion. See also [SGA, 1 V 3.5]. -/
theorem exists_openImage_surjective_etale {T' T : BigFppfOver B S hS} (t : T' ⟶ T)
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t)) :
    ∃ (W : BigFppfOver B S hS) (q : T' ⟶ W) (w : W ⟶ T),
      q ≫ w = t ∧
        _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map w) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map w) =
          Set.range ((BigFppfOver.toScheme B S hS).map t) ∧
        Surjective ((BigFppfOver.toScheme B S hS).map q) ∧
        Etale ((BigFppfOver.toScheme B S hS).map q) ∧
        ∀ {T'' : BigFppfOver B S hS} (g : T'' ⟶ T),
          Set.range ((BigFppfOver.toScheme B S hS).map g) ⊆
            Set.range ((BigFppfOver.toScheme B S hS).map t) →
            ∃ h : T'' ⟶ W, h ≫ w = g := by
  have _ht := ht
  obtain ⟨W, w, hwoi, hwrange, hfac⟩ := exists_restrict_bigFppfOver T
    ⟨Set.range ((BigFppfOver.toScheme B S hS).map t).base,
      ((BigFppfOver.toScheme B S hS).map t).isOpenMap.isOpen_range⟩
  obtain ⟨q, hq⟩ := hfac t (by rfl)
  have _hwoi := hwoi
  have hinj : Function.Injective ((BigFppfOver.toScheme B S hS).map w).base :=
    ((BigFppfOver.toScheme B S hS).map w).isOpenEmbedding.injective
  refine ⟨W, q, w, hq, hwoi, hwrange, ⟨?_⟩, ?_, fun g hg ↦ hfac g hg⟩
  · intro z
    obtain ⟨x, hx⟩ := hwrange.subset (Set.mem_range_self z)
    refine ⟨x, hinj ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, hq]
    exact hx
  · have hcomp : Etale ((BigFppfOver.toScheme B S hS).map q ≫
        (BigFppfOver.toScheme B S hS).map w) := by
      rw [← Functor.map_comp, hq]; exact ht
    exact MorphismProperty.HasOfPostcompProperty.of_postcomp (W' := @Etale)
      ((BigFppfOver.toScheme B S hS).map q) ((BigFppfOver.toScheme B S hS).map w)
      inferInstance hcomp

/-- Let `W ⟶ T` be a monomorphism of schemes. A morphism `Z ⟶ T` from a presheaf factors through `W`
if all its sections do. -/
theorem exists_lift_yoneda_of_forall_exists_factor
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T W : BigFppfOver B S hS}
    {f : Z ⟶ yoneda.obj T} {w : W ⟶ T} (hw : Mono w)
    (hfac : ∀ (a : (BigFppfOver B S hS)ᵒᵖ) (x : Z.obj a),
      ∃ h : a.unop ⟶ W, h ≫ w = f.app a x) :
    ∃ g : Z ⟶ yoneda.obj W, g ≫ yoneda.map w = f := by
  classical
  have _hw := hw
  choose lift hlift using hfac
  refine ⟨{ app := fun a ↦ ↾fun x ↦ lift a x, naturality := ?_ }, ?_⟩
  · intro a b φ
    ext x
    have key : lift b (Z.map φ x) = φ.unop ≫ lift a x := by
      refine (cancel_mono w).1 ?_
      rw [hlift b (Z.map φ x), Category.assoc, hlift a x]
      simp
    simpa using key
  · ext a x
    exact hlift a x

/-! ### Left factors -/

/-- Let `m` be a monomorphism. If `g ≫ m` is separated, then so is `g`. -/
theorem isSeparated_of_comp_mono {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : F ⟶ G) (m : G ⟶ H) (hm : Mono m) (h : IsSeparated B S hS (g ≫ m)) :
    IsSeparated B S hS g := by
  have _hm := hm
  set Q := MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS) with hQ
  have sq : IsPullback (pullback.fst g g) (pullback.snd g g) (g ≫ m) (g ≫ m) :=
    IsPullback.of_isLimit (pullbackIsPullbackOfCompMono g g m)
  obtain ⟨e, hf, hs⟩ : ∃ e : (pullback g g : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ≅
      pullback (g ≫ m) (g ≫ m),
      e.hom ≫ pullback.fst (g ≫ m) (g ≫ m) = pullback.fst g g ∧
        e.hom ≫ pullback.snd (g ≫ m) (g ≫ m) = pullback.snd g g :=
    ⟨sq.isoIsPullback _ _ (IsPullback.of_hasPullback (g ≫ m) (g ≫ m)),
      sq.isoIsPullback_hom_fst _ _ _, sq.isoIsPullback_hom_snd _ _ _⟩
  have hd : pullback.diagonal g ≫ e.hom = pullback.diagonal (g ≫ m) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hf]; simp
    · rw [Category.assoc, hs]; simp
  have h0 : Q.presheaf (pullback.diagonal (g ≫ m)) := h
  rw [← hd] at h0
  exact (Q.presheaf.cancel_right_of_respectsIso (pullback.diagonal g) e.hom).1 h0

/-- Let `m` be étale. A property that `g ≫ m` has on every étale chart holds for `g` on every étale
chart. -/
theorem holdsOnEveryEtaleChart_of_comp_etale {P : MorphismProperty Scheme.{u}}
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G) (m : G ⟶ H)
    (hm : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf m)
    (h : HoldsOnEveryEtaleChart B S hS P (g ≫ m)) :
    HoldsOnEveryEtaleChart B S hS P g := by
  have hmul := isMultiplicative_presheaf_etale B S hS
  intro U V a b k ha hb hcomm
  exact h U V a (b ≫ m) k ha (MorphismProperty.comp_mem _ b m hb hm)
    (by rw [← Category.assoc, hcomm, Category.assoc])

/-! ### Descent -/

/-- Let `Z ⟶ W` be a separated and locally quasi-finite morphism to a scheme and `T' ⟶ W` a
surjective étale morphism of schemes. If `Z ×_W T'` is a scheme, then so is `Z`. -/
theorem isRepresentable_of_isRepresentable_pullback_of_surjectiveEtaleChart
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    {W : BigFppfOver B S hS} (f : Z ⟶ yoneda.obj W)
    (hsep : IsSeparated B S hS f) (hlqf : IsLocallyQuasiFinite B S hS f)
    {T' : BigFppfOver B S hS} {q : T' ⟶ W}
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    (hrep : (pullback f (yoneda.map q)).IsRepresentable) :
    Z.IsRepresentable := by
  have _hbcP :=
    isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange.{u}
  have _hriP : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let g := pullback.snd f (yoneda.map q)
  let e := (pullback f (yoneda.map q)).reprW
  let k := yoneda.preimage (e.hom ≫ g)
  have hmap : yoneda.map k = e.hom ≫ g := Functor.map_preimage _ _
  have hsepk : _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map k) :=
    (isSeparated_yoneda_map_iff B S hS k).1 <| hmap ▸ isSeparated_comp B S hS e.hom g
      (isSeparated_of_isIso B S hS e.hom) (isSeparated_pullback B S hS _ (yoneda.map q) hsep)
  have hlqfk := IsLocallyQuasiFinite.of_isPullback B S hS
    (IsPullback.of_hasPullback f (yoneda.map q)).flip hZ (isAlgebraicSpace_yoneda B S hS W) hlqf
    _ T' e.hom (𝟙 (yoneda.obj T')) k (presheaf_etale_of_iso B S hS e)
    (presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj T'))) (by rw [hmap, Category.comp_id])
  have hbc := presheaf_inverseImage_of_isRepresentable
    (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType) e
    (g := g) ⟨⟨hsepk, hlqfk.2⟩, hlqfk.1⟩
  exact Functor.isRepresentable_of_relativelyRepresentable_of_target_isRepresentable _
    (presheaf_of_surjectiveEtaleChart
      (isEffectiveDescentAlongSurjectiveEtale_isSeparated_inf_locallyQuasiFinite_inf_lft B S hS)
      hZ.isSheaf (isAlgebraicSpace_yoneda B S hS W).isSheaf
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqs)
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqe) hbc).rep

end AlgebraicGeometry.Space

end

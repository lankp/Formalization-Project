/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GluingAlongOpenSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquareGluing
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Perfect.SeparatedFromElementarySquare

/-!
# Gluing two algebraic spaces along a common open subspace

Let `X₁₂ ⟶ X₁` and `X₁₂ ⟶ X₂` be open immersions of algebraic spaces over `S`.

## Main results

* `AlgebraicGeometry.Space.exists_isPushout_isOpenImmersion_of_isOpenImmersion`: they have a pushout
  `W` in algebraic spaces, in which `X₁` and `X₂` are open
* `AlgebraicGeometry.Space.isPullback_of_isClosedImmersion_lift`: if `X₁₂ ⟶ X₁ ×_Y X₂` is a closed
  immersion for a morphism `W ⟶ Y`, and `X₁₂` contains a scheme-theoretically dense open subspace of
  `X₁`, then `X₁₂` is the intersection of `X₁` and `X₂` in `W`
* `AlgebraicGeometry.Space.isSeparated_of_isPullback_of_isClosedImmersion_lift`: then `W` is
  separated over `Y` if `X₁` and `X₂` are
* `AlgebraicGeometry.Space.isFiniteType_of_isElementaryDistinguishedSquare`: a space covered by an
  elementary distinguished square of spaces of finite type over a quasi-compact and quasi-separated
  `Y` is of finite type over `Y`

## References

* [Stacks Project, Tag 0DVJ](https://stacks.math.columbia.edu/tag/0DVJ)
* [Stacks Project, Tag 0F45](https://stacks.math.columbia.edu/tag/0F45)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- For a monomorphism `p`, the inverse of the isomorphism onto the image, followed by `p`, is the
inclusion of the image. -/
@[reassoc (attr := simp)]
theorem CategoryTheory.Subfunctor.inv_toRange_comp_of_mono {C : Type*} [Category C]
    {F F' : C ⥤ Type u} (p : F' ⟶ F) [Mono p] :
    inv (Subfunctor.toRange p) ≫ p = (Subfunctor.range p).ι := by
  rw [IsIso.inv_comp_eq, Subfunctor.toRange_ι]

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For open immersions `e₁ : X₁₂ ⟶ X₁` and `e₂ : X₁₂ ⟶ X₂` there are an algebraic space `W`, a
morphism `i₁ : X₁ ⟶ W` and an open subspace `Uw ⊆ W` isomorphic to `X₂` such that `(Uw ⊆ W, i₁)` is
an elementary distinguished square and `W` is the pushout of `X₁ ← X₁₂ → X₂`. -/
theorem exists_isPushout_isElementaryDistinguishedSquare_of_isOpenImmersion
    {X₁₂ X₁ X₂ : AlgebraicSpaces B S hS} (e₁ : X₁₂ ⟶ X₁) (e₂ : X₁₂ ⟶ X₂)
    (he₁ : IsOpenImmersion B S hS e₁.hom) (he₂ : IsOpenImmersion B S hS e₂.hom) :
    ∃ (W : AlgebraicSpaces B S hS) (i₁ : X₁ ⟶ W) (Uw : Subfunctor W.obj)
      (ε : X₂.obj ≅ Uw.toFunctor),
      IsElementaryDistinguishedSquare B S hS W.property Uw i₁.hom ∧
        IsPushout e₁ e₂ i₁ (ObjectProperty.homMk (ε.hom ≫ Uw.ι)) := by
  have : Mono e₁.hom := mono_of_isOpenImmersion B S hS _ he₁
  have hV' : IsOpenSubspace B S hS (Subfunctor.range e₁.hom) :=
    isOpenSubspace_range_of_open B S hS e₁.hom X₁₂.2 he₁
  let t : X₁₂.obj ≅ (Subfunctor.range e₁.hom).toFunctor := asIso (Subfunctor.toRange e₁.hom)
  have hf' : IsOpenImmersion B S hS (t.inv ≫ e₂.hom) :=
    isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _) he₂
  obtain ⟨W, Uw, ε, f, hsq, hpo⟩ := exists_pushout_isElementaryDistinguishedSquare B S hS X₂ X₁
    (Subfunctor.range e₁.hom) hV' (t.inv ≫ e₂.hom)
    (isEtale_of_isOpenImmersion B S hS hf')
    (isSeparated_of_mono B S hS _ (mono_of_isOpenImmersion B S hS _ hf'))
  refine ⟨W, f, Uw, ε, hsq, ?_⟩
  refine hpo.of_iso' (ObjectProperty.isoMk _ t) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · ext : 1
    simp [t]
  · ext : 1
    simp
  · simp
  · simp

/-- For open immersions `e₁ : X₁₂ ⟶ X₁` and `e₂ : X₁₂ ⟶ X₂` there is a pushout `W` in algebraic
spaces such that `i₁ : X₁ ⟶ W` and `i₂ : X₂ ⟶ W` are open immersions.  Moreover `i₂` is an
isomorphism onto an open subspace `Uw` of `W`, and `(Uw ⊆ W, i₁)` is an elementary distinguished
square. -/
theorem exists_isPushout_isOpenImmersion_of_isOpenImmersion
    {X₁₂ X₁ X₂ : AlgebraicSpaces B S hS} (e₁ : X₁₂ ⟶ X₁) (e₂ : X₁₂ ⟶ X₂)
    (he₁ : IsOpenImmersion B S hS e₁.hom) (he₂ : IsOpenImmersion B S hS e₂.hom) :
    ∃ (W : AlgebraicSpaces B S hS) (i₁ : X₁ ⟶ W) (i₂ : X₂ ⟶ W),
      IsPushout e₁ e₂ i₁ i₂ ∧ IsOpenImmersion B S hS i₁.hom ∧ IsOpenImmersion B S hS i₂.hom ∧
        ∃ (Uw : Subfunctor W.obj) (ε : X₂.obj ≅ Uw.toFunctor), i₂.hom = ε.hom ≫ Uw.ι ∧
          IsElementaryDistinguishedSquare B S hS W.property Uw i₁.hom := by
  obtain ⟨W, i₁, Uw, ε, hsq, hpo⟩ :=
    exists_isPushout_isElementaryDistinguishedSquare_of_isOpenImmersion e₁ e₂ he₁ he₂
  obtain ⟨W', i₂', Uw', ε', hsq', hpo'⟩ :=
    exists_isPushout_isElementaryDistinguishedSquare_of_isOpenImmersion e₂ e₁ he₂ he₁
  let φ := hpo.isoIsPushout _ _ hpo'.flip
  have hφ : i₁ = ObjectProperty.homMk (ε'.hom ≫ Uw'.ι) ≫ φ.inv := by
    rw [Iso.eq_comp_inv]
    exact hpo.inl_isoIsPushout_hom _ _ hpo'.flip
  refine ⟨W, i₁, ObjectProperty.homMk (ε.hom ≫ Uw.ι), hpo, ?_, ?_, Uw, ε, rfl, hsq⟩
  · rw [hφ]
    change IsOpenImmersion B S hS ((ε'.hom ≫ Uw'.ι) ≫ φ.inv.hom)
    exact isOpenImmersion_comp B S hS _ _
      (isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _)
        hsq'.isOpenSubspace.2)
      (isOpenImmersion_of_isIso B S hS _)
  · exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS _)
      hsq.isOpenSubspace.2

/-- A morphism whose image lies in that of a monomorphism factors through it. -/
private theorem exists_comp_eq_of_range_le {C : Type*} [Category C] {F G E : C ⥤ Type u} {f : F ⟶ G}
    {e : E ⟶ G} [Mono e] (h : Subfunctor.range f ≤ Subfunctor.range e) : ∃ k : F ⟶ E, k ≫ e = f :=
  ⟨Subfunctor.lift f h ≫ inv (Subfunctor.toRange e), by
    simp only [Category.assoc, Subfunctor.inv_toRange_comp_of_mono, Subfunctor.lift_ι]⟩

/-- Let `e₁ ≫ i₁ = e₂ ≫ i₂` with `e₁` and `i₂` monomorphisms.  If the preimage of the image of `i₂`
under `i₁` lies in the image of `e₁`, then the square is cartesian. -/
private theorem isPullback_of_preimage_range_le {C : Type*} [Category C] {E F₁ F₂ G : C ⥤ Type u}
    {e₁ : E ⟶ F₁} {e₂ : E ⟶ F₂} {i₁ : F₁ ⟶ G} {i₂ : F₂ ⟶ G} [Mono e₁] [Mono i₂]
    (hw : e₁ ≫ i₁ = e₂ ≫ i₂) (h : (Subfunctor.range i₂).preimage i₁ ≤ Subfunctor.range e₁) :
    IsPullback e₁ e₂ i₁ i₂ := by
  have hs (s : PullbackCone i₁ i₂) : ∃ k : s.pt ⟶ E, k ≫ e₁ = s.fst := by
    refine exists_comp_eq_of_range_le (le_trans ?_ h)
    rw [← Subfunctor.image_le_iff, ← Subfunctor.range_comp, s.condition]
    exact Subfunctor.range_comp_le _ _
  choose k hk using hs
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw k hk (fun s ↦ ?_)
    fun s m hm _ ↦ (cancel_mono e₁).1 (hm.trans (hk s).symm))
  rw [← cancel_mono i₂, Category.assoc, ← hw, ← Category.assoc, hk, s.condition]

/-- Let `N` and `D` be subspaces of `X` with `N` open and `D` scheme-theoretically dense.  If a
morphism `Γ : N ⟶ P` factors on `D ∩ N` through a closed immersion `c`, then its image lies in that
of `c`. -/
private theorem range_le_range_of_isSchemeTheoreticallyDense
    {X Q P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {N D : Subfunctor X} (hN : IsOpenSubspace B S hS N)
    (hD : IsSchemeTheoreticallyDense B S hS D) (hQ : IsAlgebraicSpace B S hS Q)
    (hP : IsAlgebraicSpace B S hS P) {c : Q ⟶ P} (hc : IsClosedImmersion B S hS c)
    {Γ : N.toFunctor ⟶ P} {κ : (D.preimage N.ι).toFunctor ⟶ Q}
    (hκ : (D.preimage N.ι).ι ≫ Γ = κ ≫ c) : Subfunctor.range Γ ≤ Subfunctor.range c := by
  have hC : IsClosedSubspace B S hS ((Subfunctor.range c).preimage Γ) :=
    isClosedSubspace_preimage B S hS Γ _ hP hN.1
      (isClosedSubspace_range_of_isClosedImmersion B S hS c hQ hc)
  have hDN : D.preimage N.ι ≤ (Subfunctor.range c).preimage Γ := by
    rw [← Subfunctor.image_le_iff, ← Subfunctor.range_ι (D.preimage N.ι), ← Subfunctor.range_comp,
      hκ]
    exact Subfunctor.range_comp_le _ _
  refine (Subfunctor.preimage_eq_top_iff _ _).1 (top_unique ?_)
  rw [← hD hN.1 N.ι (isEtale_of_isOpenImmersion B S hS hN.2)]
  exact schemeTheoreticImageSubfunctor_le B S hS _ hC (by rwa [Subfunctor.range_ι])

/-- Let `e₁ : X₁₂ ⟶ X₁`, `i₁ : X₁ ⟶ W` and `e₂ : X₁₂ ⟶ X₂`, `i₂ : X₂ ⟶ W` be morphisms over `Y` with
`e₁ ≫ i₁ = e₂ ≫ i₂`, and `e₁` and `i₂` open immersions.  If `X₁₂ ⟶ X₁ ×_Y X₂` is a closed immersion
and the image of `e₁` contains a scheme-theoretically dense subspace `D` of `X₁`, then `X₁₂` is the
intersection of `X₁` and `X₂` in `W`. -/
theorem isPullback_of_isClosedImmersion_lift
    {X₁₂ X₁ X₂ W Y : AlgebraicSpaces B S hS} {e₁ : X₁₂ ⟶ X₁} {e₂ : X₁₂ ⟶ X₂}
    {i₁ : X₁ ⟶ W} {i₂ : X₂ ⟶ W} (hw : e₁ ≫ i₁ = e₂ ≫ i₂)
    (he₁ : IsOpenImmersion B S hS e₁.hom)
    (hi₂ : IsOpenImmersion B S hS i₂.hom) (g : W ⟶ Y) {g₁ : X₁ ⟶ Y} {g₂ : X₂ ⟶ Y}
    (h₁ : i₁ ≫ g = g₁) (h₂ : i₂ ≫ g = g₂) (hg : e₁.hom ≫ g₁.hom = e₂.hom ≫ g₂.hom)
    (hc : IsClosedImmersion B S hS (pullback.lift e₁.hom e₂.hom hg))
    (D : Subfunctor X₁.obj) (hD : IsSchemeTheoreticallyDense B S hS D)
    (hDe : D ≤ Subfunctor.range e₁.hom) :
    IsPullback e₁.hom e₂.hom i₁.hom i₂.hom := by
  subst h₁ h₂
  have hw' : e₁.hom ≫ i₁.hom = e₂.hom ≫ i₂.hom := congrArg (fun k ↦ k.hom) hw
  have : Mono e₁.hom := mono_of_isOpenImmersion B S hS _ he₁
  have : Mono i₂.hom := mono_of_isOpenImmersion B S hS _ hi₂
  refine isPullback_of_preimage_range_le hw' ?_
  set N := (Subfunctor.range i₂.hom).preimage i₁.hom
  have hN : IsOpenSubspace B S hS N := isOpenSubspace_preimage B S hS i₁.hom _ W.2 X₁.2
    (isOpenSubspace_range_of_open B S hS i₂.hom X₂.2 hi₂)
  obtain ⟨γ, hγ⟩ : ∃ γ : N.toFunctor ⟶ X₂.obj, γ ≫ i₂.hom = N.ι ≫ i₁.hom :=
    exists_comp_eq_of_range_le (by
      rw [Subfunctor.range_comp, Subfunctor.range_ι, Subfunctor.image_le_iff])
  have hγg : N.ι ≫ (i₁ ≫ g).hom = γ ≫ (i₂ ≫ g).hom := by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      ← Category.assoc, ← hγ, Category.assoc]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ≫ e₁.hom = (D.preimage N.ι).ι ≫ N.ι := exists_comp_eq_of_range_le (by
    rw [← Subfunctor.fromPreimage_ι D N.ι]
    exact (Subfunctor.range_comp_le _ _).trans ((Subfunctor.range_ι D).le.trans hDe))
  have hκc : (D.preimage N.ι).ι ≫ pullback.lift N.ι γ hγg = κ ≫ pullback.lift e₁.hom e₂.hom hg := by
    refine pullback.hom_ext ?_ ((cancel_mono i₂.hom).1 ?_)
    · simp only [Category.assoc, pullback.lift_fst, hκ]
    · simp only [Category.assoc, pullback.lift_snd, hγ, ← hw', reassoc_of% hκ]
  have h := range_le_range_of_isSchemeTheoreticallyDense hN hD X₁₂.2
    (isAlgebraicSpace_pullback B S hS _ _ X₁.2 X₂.2 Y.2) hc hκc
  rw [← Subfunctor.range_ι N, ← pullback.lift_fst N.ι γ hγg, Subfunctor.range_comp,
    Subfunctor.image_le_iff]
  refine h.trans ?_
  rw [← Subfunctor.image_le_iff, ← Subfunctor.range_comp, pullback.lift_fst]

section ClosedLift

variable {P X X' Y Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If `P` is the fibre product `X ×_Z Y` and `P ⟶ X ×_T Y` is a closed immersion for `Z ⟶ T`, then
so is `X ×_Z Y ⟶ X ×_T Y`. -/
theorem isClosedImmersion_mapDesc_of_isPullback {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z}
    {h : Y ⟶ Z} (hpb : IsPullback a b f h) (g : Z ⟶ T)
    (hc : IsClosedImmersion B S hS (pullback.lift a b
      (by rw [← Category.assoc, hpb.w, Category.assoc]) : P ⟶ pullback (f ≫ g) (h ≫ g))) :
    IsClosedImmersion B S hS (pullback.mapDesc f h g) := by
  have h1 : pullback.mapDesc f h g ≫ pullback.fst _ _ = pullback.fst f h :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have h2 : pullback.mapDesc f h g ≫ pullback.snd _ _ = pullback.snd f h :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have heq : pullback.mapDesc f h g = hpb.isoPullback.inv ≫ pullback.lift a b
      (by rw [← Category.assoc, hpb.w, Category.assoc]) := by
    rw [Iso.eq_inv_comp]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h1, IsPullback.isoPullback_hom_fst, pullback.lift_fst]
    · rw [Category.assoc, h2, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
  rw [heq]
  exact isClosedImmersion_comp B S hS _ _ (isClosedImmersion_of_isIso B S hS _) hc

/-- If `(a, b) : P ⟶ X ×_T Y` is a closed immersion, then so is `(b, a) : P ⟶ Y ×_T X`. -/
theorem isClosedImmersion_lift_swap {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ T} {h : Y ⟶ T}
    (w : a ≫ f = b ≫ h) (hc : IsClosedImmersion B S hS (pullback.lift a b w)) :
    IsClosedImmersion B S hS (pullback.lift b a w.symm) := by
  have heq : pullback.lift b a w.symm = pullback.lift a b w ≫ (pullbackSymmetry f h).hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
    · rw [pullback.lift_snd, Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst]
  rw [heq]
  exact isClosedImmersion_comp B S hS _ _ hc (isClosedImmersion_of_isIso B S hS _)

/-- If `(a, b) : P ⟶ X ×_T Y` is a closed immersion, then it remains one when `X` is replaced by an
isomorphic space over `T`. -/
theorem isClosedImmersion_lift_of_iso {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ T} {h : Y ⟶ T}
    (w : a ≫ f = b ≫ h) (hc : IsClosedImmersion B S hS (pullback.lift a b w))
    (φ : X ≅ X') {f' : X' ⟶ T} (hf : f = φ.hom ≫ f') :
    IsClosedImmersion B S hS (pullback.lift (f := f') (g := h) (a ≫ φ.hom) b
      (by rw [Category.assoc, ← hf, w])) := by
  let m : pullback f h ⟶ pullback f' h :=
    pullback.lift (pullback.fst f h ≫ φ.hom) (pullback.snd f h)
      (by rw [Category.assoc, ← hf, pullback.condition])
  let m' : pullback f' h ⟶ pullback f h :=
    pullback.lift (pullback.fst f' h ≫ φ.inv) (pullback.snd f' h)
      (by rw [Category.assoc, hf, Iso.inv_hom_id_assoc, pullback.condition])
  have hm : IsIso m := by
    refine ⟨m', ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  have heq : pullback.lift (f := f') (g := h) (a ≫ φ.hom) b (by rw [Category.assoc, ← hf, w]) =
      pullback.lift a b w ≫ m := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [heq]
  exact isClosedImmersion_comp B S hS _ _ hc (isClosedImmersion_of_isIso B S hS _)

end ClosedLift

/-- For a monomorphism `i : X ⟶ Z` the morphism `X ×_Z X ⟶ X ×_T X` is the projection to `X`
followed by the diagonal. -/
private theorem mapDesc_eq_fst_comp_diagonal {X Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (i : X ⟶ Z)
    [Mono i] (g : Z ⟶ T) :
    pullback.mapDesc i i g = pullback.fst i i ≫ pullback.diagonal (i ≫ g) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.diagonal_fst, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, pullback.diagonal_snd, pullback.lift_snd, Category.comp_id,
      Category.comp_id, fst_eq_snd_of_mono_eq]

/-- Let `i₁ : X₁ ⟶ W` and `i₂ : X₂ ⟶ W` be open immersions with fibre product `X₁₂`, such that `i₂`
is an isomorphism onto an open subspace `Uw` and `(Uw ⊆ W, i₁)` is an elementary distinguished
square.  Let `g : W ⟶ Y` be such that `X₁` and `X₂` are separated over `Y` and `X₁₂ ⟶ X₁ ×_Y X₂` is
a closed immersion. Then `g` is separated. -/
theorem isSeparated_of_isPullback_of_isClosedImmersion_lift
    {X₁₂ X₁ X₂ W Y : AlgebraicSpaces B S hS} {e₁ : X₁₂ ⟶ X₁} {e₂ : X₁₂ ⟶ X₂}
    {i₁ : X₁ ⟶ W} {i₂ : X₂ ⟶ W} (hpb : IsPullback e₁.hom e₂.hom i₁.hom i₂.hom)
    (hi₁ : IsOpenImmersion B S hS i₁.hom) {Uw : Subfunctor W.obj} (ε : X₂.obj ≅ Uw.toFunctor)
    (hi₂ : i₂.hom = ε.hom ≫ Uw.ι)
    (hsq : IsElementaryDistinguishedSquare B S hS W.property Uw i₁.hom) (g : W ⟶ Y)
    {g₁ : X₁ ⟶ Y} {g₂ : X₂ ⟶ Y} (h₁ : i₁ ≫ g = g₁) (h₂ : i₂ ≫ g = g₂)
    (hs₁ : IsSeparated B S hS g₁.hom) (hs₂ : IsSeparated B S hS g₂.hom)
    (hg : e₁.hom ≫ g₁.hom = e₂.hom ≫ g₂.hom)
    (hc : IsClosedImmersion B S hS (pullback.lift e₁.hom e₂.hom hg)) :
    IsSeparated B S hS g.hom := by
  subst h₁ h₂
  have hg₁ : IsSeparated B S hS (i₁.hom ≫ g.hom) := hs₁
  have hg₂ : IsSeparated B S hS (i₂.hom ≫ g.hom) := hs₂
  have hUwg : Uw.ι ≫ g.hom = ε.inv ≫ i₂.hom ≫ g.hom := by
    rw [hi₂, Category.assoc, Iso.inv_hom_id_assoc]
  have hP : ∀ {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ Y.obj) (b : G ⟶ Y.obj),
      IsAlgebraicSpace B S hS F → IsAlgebraicSpace B S hS G →
        IsAlgebraicSpace B S hS (pullback a b) := fun a b hF hG ↦
    AlgebraicGeometry.isAlgebraicSpace_pullback B S hS a b hF hG Y.2
  refine isSeparated_of_elementaryDistinguishedSquare B S hS W.2 Y.2 g.hom Uw i₁.hom hsq ?_ hg₁
    ?_ ?_
  · rw [hUwg]
    exact isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS _) hg₂
  · have hpb' : IsPullback (e₂.hom ≫ ε.hom) e₁.hom Uw.ι i₁.hom := by
      exact hpb.flip.of_iso (Iso.refl _) ε (Iso.refl _) (Iso.refl _) (by simp) (by simp)
        (by rw [hi₂]; simp) (by simp)
    refine isClosedMorphism_of_isClosedImmersion B S hS
      (AlgebraicGeometry.isAlgebraicSpace_pullback B S hS _ _ hsq.isOpenSubspace.1
        hsq.isAlgebraicSpace W.2) (hP _ _ hsq.isOpenSubspace.1 hsq.isAlgebraicSpace) _ ?_
    refine isClosedImmersion_mapDesc_of_isPullback hpb' g.hom ?_
    exact isClosedImmersion_lift_of_iso _ (isClosedImmersion_lift_swap _ hc) ε
      (by rw [hUwg, Iso.hom_inv_id_assoc, ObjectProperty.FullSubcategory.comp_hom])
  · have : Mono i₁.hom := mono_of_isOpenImmersion B S hS _ hi₁
    rw [mapDesc_eq_fst_comp_diagonal]
    refine isClosedMorphism_of_isClosedImmersion B S hS
      (AlgebraicGeometry.isAlgebraicSpace_pullback B S hS _ _ hsq.isAlgebraicSpace
        hsq.isAlgebraicSpace W.2) (hP _ _ hsq.isAlgebraicSpace hsq.isAlgebraicSpace) _ ?_
    exact isClosedImmersion_comp B S hS _ _ (isClosedImmersion_of_isIso B S hS _) hg₁

/-- An étale covering of an algebraic space is a covering for the fppf topology. -/
private theorem ofArrows_mem_precoverage_fppf {I : Type} {W : AlgebraicSpaces B S hS}
    {Q : I → AlgebraicSpaces B S hS} {q : ∀ i, Q i ⟶ W}
    (h : IsEtaleCovering B S hS (fun i ↦ (Q i).obj) fun i ↦ (q i).hom) :
    Presieve.ofArrows Q q ∈ Topology.precoverage.{u, 0} .fppf B S hS W :=
  ⟨I, _, _, rfl, W.2, fun i ↦ (Q i).2, isFppfCovering_of_isEtaleCovering B S hS h⟩

/-- Let `(Uw ⊆ W, f : V ⟶ W)` be an elementary distinguished square and `g : W ⟶ Y` a morphism to a
quasi-compact and quasi-separated algebraic space.  If `Uw` and `V` are of finite type over `Y`,
then so is `W`. -/
theorem isFiniteType_of_isElementaryDistinguishedSquare
    {V W Y : AlgebraicSpaces B S hS} {Uw : Subfunctor W.obj} {f : V ⟶ W}
    (hsq : IsElementaryDistinguishedSquare B S hS W.property Uw f.hom) (g : W ⟶ Y)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (hU : IsFiniteType B S hS (Uw.ι ≫ g.hom)) (hV : IsFiniteType B S hS (f.hom ≫ g.hom)) :
    IsFiniteType B S hS g.hom := by
  let Q : Bool → AlgebraicSpaces B S hS := fun
    | false => ⟨Uw.toFunctor, hsq.isOpenSubspace.1⟩
    | true => V
  let q : ∀ j, Q j ⟶ W := fun
    | false => ObjectProperty.homMk Uw.ι
    | true => f
  have hft : ∀ j, IsFiniteType B S hS ((q j).hom ≫ g.hom) := fun
    | false => hU
    | true => hV
  have hQqc : ∀ j, IsQuasiCompactSpace B S hS (Q j).obj := fun j ↦
    IsQuasiCompactSpace.of_iso B S hS ((hft j).2 Y.1 Y.2 hYqc (𝟙 Y.1))
      (asIso (pullback.snd (𝟙 Y.1) ((q j).hom ≫ g.hom)))
  have hcov : IsEtaleCovering B S hS (fun j ↦ (Q j).obj) fun j ↦ (q j).hom := by
    have h := isEtaleCovering_of_isElementaryDistinguishedSquare B S hS W.2 Uw f.hom hsq
    refine ⟨W.2, fun j ↦ (Q j).2, fun j ↦ ?_, Set.eq_univ_iff_forall.2 fun x ↦ ?_⟩
    · cases j
      exacts [h.etale false, h.etale true]
    · obtain ⟨j, hx⟩ := Set.mem_iUnion.1 (Set.eq_univ_iff_forall.1 h.jointly_surjective x)
      exact Set.mem_iUnion.2 ⟨j, by cases j <;> exact hx⟩
  have hWqc : IsQuasiCompactSpace B S hS W.obj :=
    isQuasiCompactSpace_of_finite_jointly_surjective B S hS (fun j ↦ (Q j).2) W.2
      (fun j ↦ (q j).hom) hcov.jointly_surjective hQqc
  refine ⟨?_, isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hWqc g.hom⟩
  let P : MorphismProperty (AlgebraicSpaces B S hS) :=
    fun ⦃_ _ : AlgebraicSpaces B S hS⦄ k ↦ IsLocallyOfFiniteType B S hS k.hom
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := P)
    (ofArrows_mem_precoverage_fppf hcov) ?_
  rintro T k ⟨j⟩
  exact (hft j).1

end AlgebraicGeometry.Space

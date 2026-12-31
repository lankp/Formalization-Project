/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductDecomposition.lean,
StacksFrontier/AlgebraicGeometry/Spaces/CoproductInclusion.lean and
StacksFrontier/AlgebraicGeometry/Spaces/CoproductSummand.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SheafCoproduct

/-!
# Coproducts of sheaves on a big fppf site decompose schemes

Let `P` be the coproduct of a family of sheaves of sets `F i` on the big fppf site of a scheme `S`.
Each `F i ⟶ P` is representable by open and closed immersions.  Hence a section of `P` over an
object `W` of the site decomposes `W` into disjoint open subschemes `W i` over which it comes from
`F i`.

## Main results

* `AlgebraicGeometry.BigFppfSite.exists_mem_arrows_mem_range`,
  `AlgebraicGeometry.BigFppfOver.exists_mem_arrows_mem_range`: covering sieves are jointly
  surjective on points.
* `AlgebraicGeometry.Sheaf.exists_isPullback_of_isColimit_cofan`: the fibre product of `F i ⟶ P`
  and `h_W ⟶ P` is represented by an open and closed subscheme of `W`.
* `AlgebraicGeometry.coproductIncl_isOpenImmersion`,
  `AlgebraicGeometry.coproductIncl_isClosedImmersion`: `F i ⟶ P` is representable by open and by
  closed immersions; `AlgebraicGeometry.coproductInl_isOpenImmersion` and
  `AlgebraicGeometry.coproductInl_isClosedImmersion` are the case of two sheaves.
* `AlgebraicGeometry.Sheaf.exists_clopen_decomposition_of_isColimit_cofan`: the decomposition of
  `W`.
* `AlgebraicGeometry.BigFppfOver.exists_section_of_disjoint_openCover`: sections of a sheaf over
  the members of a covering by disjoint open subschemes glue.
* `AlgebraicGeometry.exists_hom_yoneda_of_isColimit_cofan`: morphisms `h_{U i} ⟶ F i` glue to a
  morphism from `h_V`, if `V` is the coproduct of the `U i` in the site.

## References

* [Stacks Project, Tag 02WO](https://stacks.math.columbia.edu/tag/02WO)
* [Stacks Project, Tag 0F15](https://stacks.math.columbia.edu/tag/0F15)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ u₁ u

/-- A monomorphism of sheaves of sets on a subcanonical site is injective on sections. -/
lemma CategoryTheory.Sheaf.injective_app_of_mono {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} [J.Subcanonical] {F G : Sheaf J (Type v₁)} (f : F ⟶ G)
    [Mono f] (W : C) : Function.Injective (f.hom.app (Opposite.op W)) := by
  intro s t hst
  let Y : Sheaf J (Type v₁) := ⟨yoneda.obj W, (isSheaf_iff_isSheaf_of_type J _).2
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩
  have h : (⟨yonedaEquiv.symm s⟩ : Y ⟶ F) ≫ f = (⟨yonedaEquiv.symm t⟩ : Y ⟶ F) ≫ f :=
    Sheaf.hom_ext (yonedaEquiv.injective (by
      simpa only [ObjectProperty.FullSubcategory.comp_hom, yonedaEquiv_comp,
        Equiv.apply_symm_apply] using hst))
  exact yonedaEquiv.symm.injective (Sheaf.hom_ext_iff.1 ((cancel_mono f).1 h))

namespace AlgebraicGeometry

/-- The chosen coverings of a big fppf site are jointly surjective on points. -/
lemma BigFppfSite.exists_mem_range_of_mem_precoverage (B : BigFppfSite.{u}) {X : B.Schemes}
    {R : Presieve X} (hR : R ∈ B.precoverage X) (x : B.inclusion.obj X) :
    ∃ (Y : B.Schemes) (f : Y ⟶ X), R f ∧ x ∈ Set.range (B.inclusion.map f) := by
  obtain ⟨E, rfl, hE⟩ := hR
  have h1 : Presieve.ofArrows (fun i ↦ B.inclusion.obj (E.X i))
      (fun i ↦ B.inclusion.map (E.f i)) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj X) := by
    have h2 := B.isFppfCovering_of_isCovering hE
    rw [IsFppfCovering, Precoverage.mem_comap_iff] at h2
    rwa [PreZeroHypercover.presieve₀, Presieve.map_ofArrows] at h2
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at h1
  obtain ⟨i, hi⟩ := h1.1 x
  exact ⟨E.X i, E.f i, ⟨i⟩, hi⟩

/-- Every covering sieve of a big fppf site is jointly surjective on points. -/
theorem BigFppfSite.exists_mem_arrows_mem_range (B : BigFppfSite.{u}) {X : B.Schemes}
    {R : Sieve X} (hR : R ∈ B.topology X) :
    ∀ x : B.inclusion.obj X,
      ∃ (Y : B.Schemes) (f : Y ⟶ X), R.arrows f ∧ x ∈ Set.range (B.inclusion.map f) := by
  rw [Precoverage.mem_toGrothendieck_iff] at hR
  induction hR with
  | of X R hR =>
      intro x
      obtain ⟨Y, f, hf, hx⟩ := B.exists_mem_range_of_mem_precoverage hR x
      exact ⟨Y, f, ⟨Y, 𝟙 Y, f, hf, by simp⟩, hx⟩
  | top X => exact fun x ↦ ⟨X, 𝟙 X, trivial, by simp⟩
  | pullback X S _ Y f ih =>
      intro y
      obtain ⟨Z, g, hg, z, hz⟩ := ih (B.inclusion.map f y)
      obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_preimage_of_isPullback
        ((IsPullback.of_hasPullback f g).map B.inclusion) y z hz.symm
      exact ⟨Limits.pullback f g, Limits.pullback.fst f g,
        by simpa [Limits.pullback.condition] using S.downward_closed hg (pullback.snd f g),
        p, hp₁⟩
  | transitive X S R _ _ ih₁ ih₂ =>
      intro x
      obtain ⟨Z, g, hg, z, hz⟩ := ih₁ x
      obtain ⟨W, h, hh, w, hw⟩ := ih₂ hg z
      refine ⟨W, h ≫ g, hh, w, ?_⟩
      rw [B.inclusion.map_comp, Scheme.Hom.comp_apply, hw, hz]

/-- Every covering sieve of the big fppf site of `S` is jointly surjective on points. -/
theorem BigFppfOver.exists_mem_arrows_mem_range (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X : BigFppfOver B S hS} {R : Sieve X}
    (hR : R ∈ BigFppfOver.topology B S hS X) (x : (BigFppfOver.toScheme B S hS).obj X) :
    ∃ (Y : BigFppfOver B S hS) (f : Y ⟶ X), R.arrows f ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map f) := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨Y, f, hf, hx⟩ := B.exists_mem_arrows_mem_range hR x
  exact ⟨Over.mk (f ≫ X.hom), Over.homMk f, (Sieve.overEquiv_iff R f).1 hf, hx⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type w}
  {F : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
  {P : Sheaf (BigFppfOver.topology B S hS) (Type u)}

/-- There is a morphism from the coproduct of sheaves `F i` to the sheaf represented by `⊤ ⨿ ⊤`
that sends `F i₀` to the left summand and every other `F i` to the right one. -/
private theorem Sheaf.exists_desc_coprod_terminal (ι : ∀ i, F i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) (i₀ : I) :
    ∃ χ : P.obj ⟶ yoneda.obj ((⊤_ (BigFppfOver B S hS)) ⨿ (⊤_ (BigFppfOver B S hS))),
      (∀ T z, χ.app (op T) ((ι i₀).hom.app (op T) z) = terminal.from T ≫ coprod.inl) ∧
      ∀ i ≠ i₀, ∀ T z, χ.app (op T) ((ι i).hom.app (op T) z) = terminal.from T ≫ coprod.inr := by
  classical
  let Y : Sheaf (BigFppfOver.topology B S hS) (Type u) :=
    ⟨_, BigFppfOver.isSheaf_yoneda_obj B S hS
      ((⊤_ (BigFppfOver B S hS)) ⨿ (⊤_ (BigFppfOver B S hS)))⟩
  let κ : ∀ i, F i ⟶ Y := fun i ↦
    ⟨Presheaf.constToYoneda (F i).obj (if i = i₀ then coprod.inl else coprod.inr)⟩
  have key : ∀ i T (z : (F i).obj.obj (op T)),
      (Cofan.IsColimit.desc hP κ).hom.app (op T) ((ι i).hom.app (op T) z) =
        terminal.from T ≫ (if i = i₀ then coprod.inl else coprod.inr) := fun i T z ↦
    congrArg (fun m : F i ⟶ Y ↦ m.hom.app (op T) z) (Limits.comp_cofan_isColimit_desc hP κ i)
  exact ⟨(Cofan.IsColimit.desc hP κ).hom, fun T z ↦ by rw [key, ite_eq_left rfl],
    fun i hi T z ↦ by rw [key, ite_eq_right hi]⟩

/-- A section of the coproduct of sheaves `F i` comes from `F i₀` if its image under the morphism of
`Sheaf.exists_desc_coprod_terminal` lies in the left summand. -/
private theorem Sheaf.exists_app_eq_of_desc_eq_inl (ι : ∀ i, F i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) (i₀ : I)
    {χ : P.obj ⟶ yoneda.obj ((⊤_ (BigFppfOver B S hS)) ⨿ (⊤_ (BigFppfOver B S hS)))}
    (hχ : ∀ i ≠ i₀, ∀ T z,
      χ.app (op T) ((ι i).hom.app (op T) z) = terminal.from T ≫ coprod.inr)
    {T : BigFppfOver B S hS} (y : P.obj.obj (op T))
    (hy : χ.app (op T) y = terminal.from T ≫ coprod.inl) :
    ∃ z, (ι i₀).hom.app (op T) z = y := by
  have := Sheaf.mono_cofan_inj_bigFppfOver ι hP i₀
  have : Mono (ι i₀).hom := (sheafToPresheaf _ _).map_mono (ι i₀)
  have hP' := (isSheaf_iff_isSheaf_of_type _ _).1 P.property
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 (F i₀).property
  have hr : Presieve.IsSheaf (BigFppfOver.topology B S hS)
      (Subfunctor.range (ι i₀).hom).toFunctor :=
    Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange (ι i₀).hom)) hF
  refine ((Subfunctor.range (ι i₀).hom).isSheaf_iff hP').1 hr _ y
    (GrothendieckTopology.superset_covering _ (fun T' t ht ↦ ?_)
      (CategoryTheory.Sheaf.sieveOfSection_iSup_range_mem _ ι hP (op T) y))
  rw [Subfunctor.sieveOfSection_apply, Subfunctor.iSup_obj, Set.mem_iUnion] at ht
  obtain ⟨i, z, hz⟩ := ht
  obtain rfl | hi := eq_or_ne i i₀
  · exact ⟨z, hz⟩
  have hbot := BigFppfOver.bot_mem_topology T' <| isEmpty_toScheme_of_comp_inl_eq_comp_inr
    (t ≫ terminal.from T) (terminal.from T') <| by
      rw [Category.assoc, ← hy, ← hχ i hi T' z, hz]
      exact (NatTrans.naturality_apply χ t.op y).symm
  obtain ⟨z'⟩ := hF.nonempty_obj_of_bot_mem _ hbot
  exact ⟨z', (hP'.subsingleton_obj_of_bot_mem _ hbot).elim _ _⟩

/-- The morphism of `Sheaf.exists_desc_coprod_terminal` makes `F i₀` the preimage of the left
summand. -/
private theorem Sheaf.exists_isPullback_coprod_terminal (ι : ∀ i, F i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) (i₀ : I) :
    ∃ (χ : P.obj ⟶ yoneda.obj ((⊤_ (BigFppfOver B S hS)) ⨿ (⊤_ (BigFppfOver B S hS))))
      (τ : (F i₀).obj ⟶ yoneda.obj (⊤_ (BigFppfOver B S hS))),
      IsPullback (ι i₀).hom τ χ (yoneda.map coprod.inl) := by
  have := Sheaf.mono_cofan_inj_bigFppfOver ι hP i₀
  obtain ⟨χ, hl, hr⟩ := Sheaf.exists_desc_coprod_terminal ι hP i₀
  refine ⟨χ, Presheaf.constToYoneda _ (𝟙 _), IsPullback.of_forall_isPullback_app fun ⟨T⟩ ↦
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y h ↦ ?_, fun y t hyt ↦ ?_⟩⟩
  · ext z
    exact (hl T z).trans (congrArg (· ≫ coprod.inl) (terminal.hom_ext _ _))
  · exact CategoryTheory.Sheaf.injective_app_of_mono (ι i₀) T h.1
  · obtain rfl : t = terminal.from T := terminal.hom_ext _ _
    obtain ⟨z, hz⟩ := Sheaf.exists_app_eq_of_desc_eq_inl ι hP i₀ hr y hyt
    exact ⟨z, hz, terminal.hom_ext _ _⟩

/-- The left injection of a binary coproduct of schemes is a closed immersion. -/
private theorem isClosedImmersion_left_of_isColimit_binaryCofan {X Y Z : Scheme.{u}} {f : X ⟶ Z}
    {g : Y ⟶ Z} (hc : IsColimit (BinaryCofan.mk f g)) : IsClosedImmersion f := by
  obtain ⟨e, rfl, -⟩ := exists_iso_of_isColimit_binaryCofan hc
  have : IsClosedImmersion (coprod.inl : X ⟶ X ⨿ Y) := by
    refine .of_isPreimmersion _ ?_
    rw [(isCompl_range_inl_inr X Y).eq_compl]
    exact (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl
  infer_instance

/-- Let `P` be the coproduct of sheaves of sets `F i` on the big fppf site of `S`, with legs `ι i`.
The fibre product of `ι i₀` with a morphism `h_W ⟶ P` is represented by an open and closed
subscheme of `W`. -/
theorem Sheaf.exists_isPullback_of_isColimit_cofan (ι : ∀ i, F i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) {W : BigFppfOver B S hS} (g : yoneda.obj W ⟶ P.obj) (i₀ : I) :
    ∃ (W₀ : BigFppfOver B S hS) (p : W₀ ⟶ W) (z : yoneda.obj W₀ ⟶ (F i₀).obj),
      IsPullback z (yoneda.map p) (ι i₀).hom g ∧
        IsOpenImmersion ((BigFppfOver.toScheme B S hS).map p) ∧
        IsClosedImmersion ((BigFppfOver.toScheme B S hS).map p) := by
  obtain ⟨χ, τ, h⟩ := Sheaf.exists_isPullback_coprod_terminal ι hP i₀
  obtain ⟨d, hd⟩ := yoneda.map_surjective (g ≫ χ)
  have h' := (IsPullback.of_hasPullback d coprod.inl).map yoneda
  rw [hd] at h'
  have w := (Category.assoc _ _ _).trans h'.w
  have hT := ((IsPullback.of_hasPullback d coprod.inl).map (BigFppfOver.toScheme B S hS)).flip
  have hc := isColimitBinaryCofanToSchemeMap (B := B) (hS := hS) (⊤_ _) (⊤_ _)
  exact ⟨_, pullback.fst d coprod.inl, h.lift _ _ w,
    .of_right (by rw [h.lift_snd]; exact h'.flip) (h.lift_fst _ _ w) h.flip,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hT
      (isOpenImmersion_left_of_isColimit_binaryCofan hc),
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hT
      (isClosedImmersion_left_of_isColimit_binaryCofan hc)⟩

section Immersions

variable (B S hS) (F P)

/-- The legs of a coproduct of sheaves of sets on the big fppf site of `S` are representable by open
immersions. -/
theorem coproductIncl_isOpenImmersion (ι : ∀ i, F i ⟶ P) (hc : IsColimit (Cofan.mk P ι)) (i : I) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (ι i).hom :=
  have := MorphismProperty.RespectsIso.inverseImage
    (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)
  MorphismProperty.relative.of_exists fun _ g ↦
    let ⟨W, p, z, h, hp, _⟩ := Sheaf.exists_isPullback_of_isColimit_cofan ι hc g i
    ⟨W, z, p, h, hp⟩

/-- The legs of a coproduct of sheaves of sets on the big fppf site of `S` are representable by
closed immersions. -/
theorem coproductIncl_isClosedImmersion (ι : ∀ i, F i ⟶ P) (hc : IsColimit (Cofan.mk P ι))
    (i : I) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (ι i).hom :=
  have := MorphismProperty.RespectsIso.inverseImage
    (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)
  MorphismProperty.relative.of_exists fun _ g ↦
    let ⟨W, p, z, h, _, hp⟩ := Sheaf.exists_isPullback_of_isColimit_cofan ι hc g i
    ⟨W, z, p, h, hp⟩

variable (F G H : Sheaf (BigFppfOver.topology B S hS) (Type u)) (iF : F ⟶ H) (iG : G ⟶ H)

/-- A colimit binary cofan, as a colimit cofan over `WalkingPair`. -/
private noncomputable def isColimitCofanOfBinaryCofan {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hc : IsColimit (BinaryCofan.mk f g)) :
    IsColimit (Cofan.mk (f := fun j ↦ WalkingPair.casesOn j X Y) Z
      fun j ↦ WalkingPair.casesOn j f g) :=
  Cofan.IsColimit.mk _
    (fun s ↦ BinaryCofan.IsColimit.desc (s := .mk f g) hc (s.inj .left) (s.inj .right))
    (by rintro s (_ | _)
        exacts [BinaryCofan.IsColimit.inl_desc hc _ _, BinaryCofan.IsColimit.inr_desc hc _ _])
    fun s m hm ↦ BinaryCofan.IsColimit.hom_ext hc
      ((hm .left).trans (BinaryCofan.IsColimit.inl_desc hc _ _).symm)
      ((hm .right).trans (BinaryCofan.IsColimit.inr_desc hc _ _).symm)

/-- Let `H` be the coproduct of the sheaves of sets `F` and `G` on the big fppf site of `S`.  Then
`F ⟶ H` is representable by open immersions. -/
@[stacks 0F15 "open immersion"]
theorem coproductInl_isOpenImmersion (hc : IsColimit (BinaryCofan.mk iF iG)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) iF.hom :=
  coproductIncl_isOpenImmersion B S hS _ _ _ (isColimitCofanOfBinaryCofan hc) .left

/-- Let `H` be the coproduct of the sheaves of sets `F` and `G` on the big fppf site of `S`.  Then
`F ⟶ H` is representable by closed immersions. -/
@[stacks 0F15 "closed immersion"]
theorem coproductInl_isClosedImmersion (hc : IsColimit (BinaryCofan.mk iF iG)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) iF.hom :=
  coproductIncl_isClosedImmersion B S hS _ _ _ (isColimitCofanOfBinaryCofan hc) .left

end Immersions

/-- Let `P` be the coproduct of sheaves of sets `F i` on the big fppf site of `S`, with legs `ι i`,
and `g : h_W ⟶ P`.  There are open immersions `p i : W' i ⟶ W` with disjoint images that cover `W`,
such that `W' i` represents the fibre product of `ι i` and `g`. -/
theorem Sheaf.exists_isPullback_decomposition_of_isColimit_cofan (ι : ∀ i, F i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) {W : BigFppfOver B S hS} (g : yoneda.obj W ⟶ P.obj) :
    ∃ (W' : I → BigFppfOver B S hS) (p : ∀ i, W' i ⟶ W) (z : ∀ i, yoneda.obj (W' i) ⟶ (F i).obj),
      (∀ i, IsPullback (z i) (yoneda.map (p i)) (ι i).hom g) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p i))) ∧
      (∀ i i', i ≠ i' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (W' i))
        (y' : (BigFppfOver.toScheme B S hS).obj (W' i')),
        (BigFppfOver.toScheme B S hS).map (p i) y ≠
          (BigFppfOver.toScheme B S hS).map (p i') y') ∧
      ∀ w : (BigFppfOver.toScheme B S hS).obj W,
        ∃ i, w ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p i)) := by
  choose W' p z hz hp _ using fun i ↦ Sheaf.exists_isPullback_of_isColimit_cofan ι hP g i
  refine ⟨W', p, z, hz, hp, fun i i' hii' y y' hyy' ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨q, -, -⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_hasPullback (p i) (p i')).map (BigFppfOver.toScheme B S hS)) y y' hyy'
    refine (Sheaf.isEmpty_toScheme_of_eq_of_ne ι hP hii'
      (yonedaEquiv (yoneda.map (pullback.fst (p i) (p i')) ≫ z i))
      (yonedaEquiv (yoneda.map (pullback.snd (p i) (p i')) ≫ z i')) ?_).false q
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc, (hz i).w,
      (hz i').w, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, pullback.condition]
  · obtain ⟨T, t, ht, y, rfl⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
      (CategoryTheory.Sheaf.sieveOfSection_iSup_range_mem _ ι hP (op W) (yonedaEquiv g)) w
    rw [Subfunctor.sieveOfSection_apply, Subfunctor.iSup_obj, Set.mem_iUnion] at ht
    obtain ⟨i, x, hx⟩ := ht
    obtain ⟨l, -, hl⟩ := (hz i).exists_lift (yonedaEquiv.symm x) (yoneda.map t)
      (yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx, yonedaEquiv_naturality]))
    obtain ⟨l, rfl⟩ := yoneda.map_surjective l
    refine ⟨i, (BigFppfOver.toScheme B S hS).map l y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp,
      yoneda.map_injective ((Functor.map_comp _ _ _).trans hl)]

/-- Let `P` be the coproduct of sheaves of sets `F i` on the big fppf site of `S`, with legs `ι i`,
and `x` a section of `P` over `W`.  There are open immersions `p i : W' i ⟶ W` with disjoint images
that cover `W`, such that `x` comes from `F i` over `W' i`, and every `T ⟶ W` over which `x` comes
from `F i` factors through `p i`. -/
theorem Sheaf.exists_clopen_decomposition_of_isColimit_cofan (ι : ∀ i, F i ⟶ P)
    (hP : IsColimit (Cofan.mk P ι)) (W : BigFppfOver B S hS) (x : P.obj.obj (op W)) :
    ∃ (W' : I → BigFppfOver B S hS) (p : ∀ i, W' i ⟶ W),
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p i))) ∧
      (∀ i, ∃ z : (F i).obj.obj (op (W' i)),
        (ι i).hom.app (op (W' i)) z = P.obj.map (p i).op x) ∧
      (∀ i i', i ≠ i' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (W' i))
        (y' : (BigFppfOver.toScheme B S hS).obj (W' i')),
        (BigFppfOver.toScheme B S hS).map (p i) y ≠
          (BigFppfOver.toScheme B S hS).map (p i') y') ∧
      (∀ w : (BigFppfOver.toScheme B S hS).obj W,
        ∃ i, w ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p i))) ∧
      (∀ (i : I) (T : BigFppfOver B S hS) (t : T ⟶ W),
        (∃ z : (F i).obj.obj (op T), (ι i).hom.app (op T) z = P.obj.map t.op x) →
        ∃ t' : T ⟶ W' i, t' ≫ p i = t) := by
  obtain ⟨W', p, z, hz, hp, hdisj, hcov⟩ :=
    Sheaf.exists_isPullback_decomposition_of_isColimit_cofan ι hP (yonedaEquiv.symm x)
  refine ⟨W', p, hp, fun i ↦ ⟨yonedaEquiv (z i), ?_⟩, hdisj, hcov, fun i T t ⟨y, hy⟩ ↦ ?_⟩
  · rw [← yonedaEquiv_comp, (hz i).w, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  · obtain ⟨l, -, hl⟩ := (hz i).exists_lift (yonedaEquiv.symm y) (yoneda.map t)
      (yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hy, ← yonedaEquiv_naturality,
          Equiv.apply_symm_apply]))
    obtain ⟨l, rfl⟩ := yoneda.map_surjective l
    exact ⟨l, yoneda.map_injective ((Functor.map_comp _ _ _).trans hl)⟩

/-- Let `p k : W k ⟶ T` be open immersions of the big fppf site of `S` with disjoint images that
cover `T`. Sections `σ k` of a sheaf over the `W k` glue to a section over `T`. -/
theorem BigFppfOver.exists_section_of_disjoint_openCover
    {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hH : Presieve.IsSheaf (BigFppfOver.topology B S hS) H)
    {K : Type w} {T : BigFppfOver B S hS} {W : K → BigFppfOver B S hS} (p : ∀ k, W k ⟶ T)
    (hoi : ∀ k, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (p k)))
    (hdisj : ∀ k k', k ≠ k' → ∀ (y : (BigFppfOver.toScheme B S hS).obj (W k))
      (y' : (BigFppfOver.toScheme B S hS).obj (W k')),
      (BigFppfOver.toScheme B S hS).map (p k) y ≠
        (BigFppfOver.toScheme B S hS).map (p k') y')
    (hcov : ∀ t : (BigFppfOver.toScheme B S hS).obj T,
      ∃ k, t ∈ Set.range ((BigFppfOver.toScheme B S hS).map (p k)))
    (σ : ∀ k, H.obj (op (W k))) :
    ∃ τ : H.obj (op T), ∀ k, H.map (p k).op τ = σ k := by
  have h := (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate _).2
    (hH _ (BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS p hoi hcov)))
  refine (h σ fun k k' T' l l' hl ↦ ?_).exists
  obtain rfl | hk := eq_or_ne k k'
  · have := hoi k
    have : Mono (p k) := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
    rw [(cancel_mono (p k)).1 hl]
  refine (hH.subsingleton_obj_of_bot_mem _ (BigFppfOver.bot_mem_topology T' ⟨fun y ↦ ?_⟩)).elim _ _
  refine hdisj k k' hk ((BigFppfOver.toScheme B S hS).map l y)
    ((BigFppfOver.toScheme B S hS).map l' y) ?_
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Functor.map_comp, hl]

/-- Let `P` be the coproduct of sheaves of sets `F i` on the big fppf site of `S`, with legs `ι i`,
and `V` the coproduct of objects `U i` of the site, with legs `j i`.  Morphisms
`f i : h_{U i} ⟶ F i` glue to a morphism `h_V ⟶ P`. -/
theorem exists_hom_yoneda_of_isColimit_cofan (ι : ∀ i, F i ⟶ P)
    {U : I → BigFppfOver B S hS} (f : ∀ i, yoneda.obj (U i) ⟶ (F i).obj)
    {V : BigFppfOver B S hS} {j : ∀ i, U i ⟶ V} (hV : IsColimit (Cofan.mk V j)) :
    ∃ v : yoneda.obj V ⟶ P.obj, ∀ i, yoneda.map (j i) ≫ v = f i ≫ (ι i).hom := by
  obtain ⟨x, hx⟩ := BigFppfOver.exists_section_of_disjoint_openCover
    ((isSheaf_iff_isSheaf_of_type _ _).1 P.property) j (isOpenImmersion_toScheme_map_cofan hV)
    (fun _ _ ↦ ne_toScheme_map_cofan hV)
    (fun w ↦ Set.mem_iUnion.1 ((iUnion_range_toScheme_map_cofan hV).symm ▸ Set.mem_univ w))
    fun i ↦ yonedaEquiv (f i ≫ (ι i).hom)
  exact ⟨yonedaEquiv.symm x, fun i ↦ yonedaEquiv.injective (by
    rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, hx])⟩

end AlgebraicGeometry

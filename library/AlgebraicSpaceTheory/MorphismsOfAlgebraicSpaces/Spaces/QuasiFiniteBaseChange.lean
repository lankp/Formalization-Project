/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiFiniteBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite

/-!
# Base change of finite type and locally quasi-finite morphisms

## Main results

* `AlgebraicGeometry.Space.presheaf_etale_of_postcomp`: if `a' ≫ e` and `e` are étale, then `a'` is
  étale.
* `AlgebraicGeometry.Space.exists_isPullback_chart`: charts of `X`, `Y` and `Z` give a chart of `Z
  ×_Y X`.
* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_of_isPullback_of_descent`: base change of a
  property which is tested on étale charts.
* `AlgebraicGeometry.Space.IsLocallyOfFiniteType.of_isPullback`,
  `AlgebraicGeometry.Space.IsFiniteType.of_isPullback`: being locally of finite type, and of finite
  type, is stable under base change ([Stacks, Tag 03XH]).
* `AlgebraicGeometry.Space.IsLocallyQuasiFinite.of_isPullback`: **Stacks 03XL**, for locally
  quasi-finite morphisms.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Tag 03XL](https://stacks.math.columbia.edu/tag/03XL)
* [Stacks Project, Tag 0ABM](https://stacks.math.columbia.edu/tag/0ABM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Étale morphisms of presheaves are stable under base change. -/
private theorem etale_presheaf_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
  MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _

/-- Let `e : N ⟶ M` and `a : A ⟶ M` be étale. A morphism `a' : A ⟶ N` with `a' ≫ e = a` is étale. -/
theorem presheaf_etale_of_postcomp
    {N M : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A : BigFppfOver B S hS}
    {e : N ⟶ M} {a : yoneda.obj A ⟶ M} {a' : yoneda.obj A ⟶ N}
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hcomm : a' ≫ e = a) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a' := by
  have hbc := etale_presheaf_isStableUnderBaseChange B S hS
  have hi : a' ≫ e = yoneda.map (𝟙 A) ≫ a := by simpa using hcomm
  have h1 : yoneda.map (he.rep.lift a' (𝟙 A) hi) ≫ he.rep.fst a = a' :=
    he.rep.lift_fst a' (𝟙 A) hi
  have h2 : he.rep.lift a' (𝟙 A) hi ≫ he.rep.snd a = 𝟙 A := he.rep.lift_snd a' (𝟙 A) hi
  have hk : Etale ((BigFppfOver.toScheme B S hS).map (he.rep.snd a)) := he.property_snd a
  have hsEtale : Etale ((BigFppfOver.toScheme B S hS).map (he.rep.lift a' (𝟙 A) hi)) := by
    refine MorphismProperty.of_postcomp (@Etale.{u} : MorphismProperty Scheme.{u}) _
      ((BigFppfOver.toScheme B S hS).map (he.rep.snd a)) hk ?_
    rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id]
    infer_instance
  have hys := presheaf_yoneda_map_of_inverseImage B S hS
    (P := @Etale.{u}) inferInstance (he.rep.lift a' (𝟙 A) hi) hsEtale
  rw [← h1]
  exact MorphismProperty.comp_mem _ _ _ hys (hbc.of_isPullback (he.rep.isPullback a).flip ha)

/-- Let `W = Z ×_Y X` and let `a : A ⟶ X` and `d : D ⟶ Z` have a property which is stable under
composition and base change. Then `D ×_Y A ⟶ W` has it. -/
private theorem presheaf_of_isPullback_comp {Q : MorphismProperty (BigFppfOver B S hS)}
    [Q.presheaf.IsStableUnderComposition] {W X Z Y A D E : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y} (sq : IsPullback p q g f)
    {a : A ⟶ X} {d : D ⟶ Z} {s : E ⟶ D} {t : E ⟶ A} (sq' : IsPullback s t (d ≫ g) (a ≫ f))
    (ha : Q.presheaf a) (hd : Q.presheaf d) {e : E ⟶ W} (hp : e ≫ p = s ≫ d)
    (hq : e ≫ q = t ≫ a) : Q.presheaf e := by
  have h₁ : IsPullback (pullback.fst d p) (pullback.snd d p) d p := IsPullback.of_hasPullback d p
  have h₂ : IsPullback (h₁.lift s e hp.symm) t (pullback.snd d p ≫ q) a :=
    IsPullback.of_right (by rwa [h₁.lift_fst])
      (by rw [← Category.assoc, h₁.lift_snd, hq]) (h₁.paste_vert sq)
  have hbc := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) Q
  rw [← h₁.lift_snd s e hp.symm]
  exact MorphismProperty.comp_mem _ _ _ (hbc.of_isPullback h₂.flip ha)
    (hbc.of_isPullback h₁ hd)

/-- Let `W = Z ×_Y X`, let `U ⟶ X` lie over a representable morphism `V ⟶ Y`, and let `D ⟶ Z` be a
morphism. Put `V' = V ×_Y D` and `U' = V' ×_V U`. There is a morphism `U' ⟶ W` over `V' ⟶ Z` and
`U ⟶ X`, and it has every property of `U ⟶ X` and `D ⟶ Z` which is stable under composition and base
change. -/
theorem exists_isPullback_chart {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y} (sq : IsPullback p q g f)
    {U V D : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y} {h : U ⟶ V}
    (hcomm : yoneda.map h ≫ b = a ≫ f) (hb : yoneda.relativelyRepresentable b)
    (d : yoneda.obj D ⟶ Z) :
    ∃ (V' U' : BigFppfOver B S hS) (φ : V' ⟶ V) (δ : V' ⟶ D) (h' : U' ⟶ V') (ψ : U' ⟶ U)
      (a' : yoneda.obj U' ⟶ W),
      IsPullback (yoneda.map φ) (yoneda.map δ) b (d ≫ g) ∧ IsPullback h' ψ φ h ∧
      IsPullback (yoneda.map h' ≫ yoneda.map δ) (yoneda.map ψ) (d ≫ g) (a ≫ f) ∧
      a' ≫ p = yoneda.map h' ≫ yoneda.map δ ≫ d ∧ a' ≫ q = yoneda.map ψ ≫ a ∧
      ∀ Q : MorphismProperty (BigFppfOver B S hS), Q.presheaf.IsStableUnderComposition →
        Q.presheaf a → Q.presheaf d → Q.presheaf a' := by
  have h₁ := hb.isPullback' (d ≫ g)
  have h₂ := IsPullback.of_hasPullback (hb.fst' (d ≫ g)) h
  have h₃ := (h₂.map yoneda).paste_horiz h₁.flip
  rw [hcomm] at h₃
  have hw : ((yoneda.map (pullback.fst (hb.fst' (d ≫ g)) h) ≫
      yoneda.map (hb.snd (d ≫ g))) ≫ d) ≫ g =
      (yoneda.map (pullback.snd (hb.fst' (d ≫ g)) h) ≫ a) ≫ f := by
    simpa only [Category.assoc] using h₃.w
  exact ⟨_, _, _, _, _, _, sq.lift _ _ hw, h₁, h₂, h₃,
    (sq.lift_fst _ _ hw).trans (Category.assoc _ _ _), sq.lift_snd _ _ hw,
    fun Q _ ha hd ↦ presheaf_of_isPullback_comp B S hS sq h₃ ha hd (sq.lift_fst _ _ hw)
      (sq.lift_snd _ _ hw)⟩

/-- Let `P` be a property of morphisms of schemes which is stable under base change and composition,
holds for étale morphisms, and descends along surjective étale morphisms of the source. If `P` holds
on every étale chart of `f : X ⟶ Y`, then it holds on every étale chart of `Z ×_Y X ⟶ Z`. -/
theorem holdsOnEveryEtaleChart_of_isPullback_of_descent {P : MorphismProperty Scheme.{u}}
    (hPbc : MorphismProperty.IsStableUnderBaseChange P)
    (hPcomp : MorphismProperty.IsStableUnderComposition P)
    (hPet : ∀ {T₁ T₂ : Scheme.{u}} (i : T₁ ⟶ T₂), Etale i → P i)
    (hPdesc : ∀ {T₁ T₂ T₃ : Scheme.{u}} (α : T₁ ⟶ T₂) (k : T₂ ⟶ T₃), Surjective α → Etale α →
      P (α ≫ k) → P k)
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : HoldsOnEveryEtaleChart B S hS P f) :
    HoldsOnEveryEtaleChart B S hS P p := by
  have hbc := etale_presheaf_isStableUnderBaseChange B S hS
  have hmul := isMultiplicative_presheaf_etale B S hS
  intro U V a b h ha hb hcomm
  obtain ⟨V₁, d, hds, hde⟩ := hY.exists_atlas
  obtain ⟨U₁, c, t, hct, hcs, hce⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V₁ d hds hde
  obtain ⟨V', R, φ, δ, r, s, e, hV', hR, hR', hep, heq, he⟩ :=
    exists_isPullback_chart B S hS sq hct.symm hde.rep b
  have hU := hce.rep.isPullback' (a ≫ q)
  set ψ := hce.rep.snd (a ≫ q)
  set τ := hce.rep.fst' (a ≫ q)
  obtain ⟨ω, hω⟩ := yoneda.map_surjective (hR'.lift (yoneda.map (ψ ≫ h)) (yoneda.map τ) (by
    rw [← Category.assoc _ c, hU.w, Functor.map_comp]
    simp only [Category.assoc, ← sq.w, reassoc_of% hcomm]))
  have hω₁ : ω ≫ r ≫ δ = ψ ≫ h := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hω, hR'.lift_fst])
  have hωe : yoneda.map ω ≫ e = yoneda.map ψ ≫ a := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hep, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
        hω₁, Functor.map_comp, Category.assoc, Category.assoc, hcomm]
    · rw [Category.assoc, heq, ← Category.assoc, hω, hR'.lift_snd, hU.w, Category.assoc]
  have hω' := (presheaf_yoneda_map_etale_iff B S hS ω).1 (presheaf_etale_of_postcomp B S hS
    (he _ hmul.toIsStableUnderComposition hce hb)
    (MorphismProperty.comp_mem _ _ _ (hbc.of_isPullback hU hce) ha) hωe)
  have hδ := (presheaf_yoneda_map_etale_iff B S hS δ).1 (hbc.of_isPullback hV' hde)
  refine hPdesc _ _ (hcs.property _ _ _ hU) (hce.property _ _ _ hU) ?_
  rw [← Functor.map_comp, ← hω₁, Functor.map_comp, Functor.map_comp]
  exact MorphismProperty.comp_mem _ _ _ (hPet _ hω') (MorphismProperty.comp_mem _ _ _
    (hPbc.of_isPullback (hR.map (BigFppfOver.toScheme B S hS)).flip
      (hf U₁ V₁ c d t hce hde hct.symm)) (hPet _ hδ))

/-- **Stacks 03XH.** The base change of a morphism locally of finite type is locally of finite type.
-/
@[stacks 03XH "locally of finite type"]
theorem IsLocallyOfFiniteType.of_isPullback
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyOfFiniteType B S hS p :=
  holdsOnEveryEtaleChart_of_isPullback_of_descent B S hS inferInstance inferInstance
    (fun i hi ↦ by
      have : Etale i := hi
      exact inferInstanceAs (LocallyOfFiniteType i))
    (fun α k hs het hαk ↦ locallyOfFiniteType_of_comp_surjective_etale α k hs het hαk)
    sq hX hY hf

/-- **Stacks 03XH.** The base change of a morphism of finite type is of finite type. -/
@[stacks 03XH "finite type"]
theorem IsFiniteType.of_isPullback
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsFiniteType B S hS f) :
    IsFiniteType B S hS p :=
  ⟨IsLocallyOfFiniteType.of_isPullback B S hS sq hX hY hf.1,
    isQuasiCompact_of_isPullback B S hS sq.flip hf.2⟩

/-- **Stacks 03XL.** The base change of a locally quasi-finite morphism is locally quasi-finite. -/
@[stacks 03XL "locally quasi-finite", stacks 0ABM "part (3): locally quasi-finite"]
theorem IsLocallyQuasiFinite.of_isPullback
    {W X Z Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : W ⟶ Z} {q : W ⟶ X} {g : Z ⟶ Y} {f : X ⟶ Y}
    (sq : IsPullback p q g f)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyQuasiFinite B S hS f) :
    IsLocallyQuasiFinite B S hS p :=
  holdsOnEveryEtaleChart_of_isPullback_of_descent B S hS
    MorphismProperty.IsStableUnderBaseChange.inf
    MorphismProperty.IsStableUnderComposition.inf
    (fun i hi ↦ have : Etale i := hi; locallyQuasiFinite_of_etale i)
    (fun α k hs het hαk ↦ locallyQuasiFinite_of_comp_surjective_etale α k hs het hαk)
    sq hX hY hf

end AlgebraicGeometry.Space

end

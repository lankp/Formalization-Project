/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ImmersionQuasiAffineTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineRepresentable

/-!
# Criteria for immersions and quasi-affine morphisms of algebraic spaces

Let `P` be a property of morphisms of schemes that is Zariski local on the target and satisfies
effective descent along surjective étale morphisms. Then "representable with `P`" has five
equivalent forms. Open immersions and immersions are examples. Quasi-affine morphisms have four.

## Main results

* `AlgebraicGeometry.Space.presheaf_of_affine_presheaf_pullback_snd`: `P` may be tested on the base
  changes to affine schemes.
* `AlgebraicGeometry.Space.presheaf_of_zariskiCover_presheaf_pullback_snd`: `P` may be tested over a
  Zariski covering of the target.
* `AlgebraicGeometry.Space.presheaf_tfae`, `AlgebraicGeometry.Space.isOpenImmersion_tfae`,
  `AlgebraicGeometry.Space.isImmersion_tfae`: the five forms.
* `AlgebraicGeometry.Space.presheaf_isQuasiAffineHom_of_isQuasiAffineHom_of_isAlgebraicSpace`: the
  represented base changes of a quasi-affine morphism are quasi-affine.
* `AlgebraicGeometry.Space.isQuasiAffineHom_tfae`: the four forms for quasi-affine morphisms.

## Implementation notes

`AlgebraicGeometry.Space.isClosedImmersion_tfae` is the case of closed immersions, with effective
descent proved.

## References

* [Stacks Project, Tag 03M4](https://stacks.math.columbia.edu/tag/03M4)
* [Stacks Project, Tag 03WM](https://stacks.math.columbia.edu/tag/03WM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03M4, (3) ⟹ (1).** Let `P` be Zariski local on the target. If the base changes of `f`
to affine schemes are representable with `P`, then so is `f`. -/
theorem presheaf_of_affine_presheaf_pullback_snd {P : MorphismProperty Scheme.{u}}
    (hP : IsZariskiLocalAtTarget P) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G}
    (h : ∀ Z : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
      ∀ g : yoneda.obj Z ⟶ G,
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
  refine presheaf_of_affineBaseChange B S hS hP hF hG fun Z hZ g ↦ ?_
  have hq := h Z hZ g
  have step := (hq.rep.isPullback (𝟙 (yoneda.obj Z))).paste_horiz
    (IsPullback.of_hasPullback f g)
  rw [Category.id_comp] at step
  exact ⟨_, _, _, step, hq.property_snd _⟩

/-- **Stacks 03M4, (5) ⟹ (1).** Let `P` be Zariski local on the target. If `f` is representable with
`P` over the members of a Zariski covering of its target, then so is `f`. See also [SGA, 3 XI 3.4].
-/
theorem presheaf_of_zariskiCover_presheaf_pullback_snd {P : MorphismProperty Scheme.{u}}
    (hP : IsZariskiLocalAtTarget P) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G}
    {I : Type u} {U : I → Subfunctor G} (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.snd f (U i).ι)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  presheaf_of_affineBaseChange B S hS hP hF hG fun _ hZ g ↦
    exists_representing_of_zariskiCover_of_isAffine B S hS hP hF hG hU h hZ g

/-! ### The characterizations of open immersions and of immersions -/

/-- **Stacks 03M4 for a property `P`** that is Zariski local on the target and satisfies effective
descent along surjective étale morphisms. The following are equivalent for a morphism `f : F ⟶ G` of
algebraic spaces: `f` is representable with `P`; so is its base change to every object of the site;
so is its base change to every affine object; so is its base change to some surjective étale chart
of `G`; so are its base changes to the members of some Zariski covering of `G`. -/
theorem presheaf_tfae (P : MorphismProperty Scheme.{u}) (hP : IsZariskiLocalAtTarget P)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS P)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE [
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f,
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor G),
        IsZariskiCover B S hS I U ∧
        ∀ i, (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.snd f (U i).ι))
    ] := by
  have := hP
  have hRI : (P.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  tfae_have 1 ↔ 2 :=
    MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ f
  tfae_have 2 → 3 := fun h Z g _ ↦ h Z g
  tfae_have 3 → 1 := fun h ↦
    presheaf_of_affine_presheaf_pullback_snd B S hS hP hF hG fun Z hZ g ↦ h Z g hZ
  tfae_have 1 → 4 := fun h ↦ exists_surjective_etale_chart_of_presheaf B S hS P hG h
  tfae_have 4 → 1 := fun ⟨_, _, hs, he, hq⟩ ↦
    presheaf_of_surjectiveEtaleChart hdesc hF.isSheaf hG.isSheaf hs he hq
  tfae_have 1 → 5 := fun h ↦ exists_isZariskiCover_of_presheaf B S hS P hG h
  tfae_have 5 → 1 := fun ⟨_, _, hU, h⟩ ↦
    presheaf_of_zariskiCover_presheaf_pullback_snd B S hS hP hF hG hU h
  tfae_finish

/-- **Stacks 03M4 for open immersions**, if open immersions of schemes satisfy effective descent
along surjective étale morphisms. The following are equivalent for a morphism `f : F ⟶ G` of
algebraic spaces: `f` is an open immersion; so is its base change to every object of the site; so is
its base change to every affine object; so is its base change to some surjective étale chart of `G`;
so are its base changes to the members of some Zariski covering of `G`. -/
theorem isOpenImmersion_tfae
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}))
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE [
      IsOpenImmersion B S hS f,
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsOpenImmersion B S hS (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          IsOpenImmersion B S hS (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        IsOpenImmersion B S hS (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor G),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsOpenImmersion B S hS (pullback.snd f (U i).ι))
    ] :=
  presheaf_tfae B S hS _ _root_.AlgebraicGeometry.isOpenImmersion_isZariskiLocalAtTarget
    hdesc hF hG f

/-- **Stacks 03M4 for immersions**, if immersions of schemes satisfy effective descent along
surjective étale morphisms. The following are equivalent for a morphism `f : F ⟶ G` of algebraic
spaces: `f` is an immersion; so is its base change to every object of the site; so is its base
change to every affine object; so is its base change to some surjective étale chart of `G`; so are
its base changes to the members of some Zariski covering of `G`. -/
theorem isImmersion_tfae
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}))
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE [
      IsImmersion B S hS f,
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsImmersion B S hS (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          IsImmersion B S hS (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        IsImmersion B S hS (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor G),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsImmersion B S hS (pullback.snd f (U i).ι))
    ] :=
  presheaf_tfae B S hS _ inferInstance hdesc hF hG f

/-! ### The characterizations of quasi-affine morphisms -/

/-- **Stacks 03WM, (2) ⟹ (1).** A quasi-affine morphism of algebraic spaces is representable, and
its represented base changes are quasi-affine. -/
theorem presheaf_isQuasiAffineHom_of_isQuasiAffineHom_of_isAlgebraicSpace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : IsQuasiAffineHom B S hS f) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  refine presheaf_of_affineBaseChange B S hS inferInstance hX hY fun Z hZ g ↦ ?_
  obtain ⟨W, hWqa, ⟨e⟩⟩ := hf ⟨Z, hZ⟩ g
  refine ⟨W, yoneda.preimage (e.hom ≫ pullback.fst g f), e.hom ≫ pullback.snd g f, ?_, ?_⟩
  · rw [Functor.map_preimage]
    exact (IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl).flip
  · exact isQuasiAffineHom_of_isQuasiAffine _ hWqa hZ

/-- **Stacks 03WM, (4) ⟹ (1).** A morphism of algebraic spaces that is quasi-affine over the members
of a Zariski covering of its target is representable, and its represented base changes are
quasi-affine. -/
theorem presheaf_isQuasiAffineHom_of_zariskiCover
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} {I : Type u} {U : I → Subfunctor Y}
    (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, IsQuasiAffineHom B S hS (pullback.fst (U i).ι f)) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso
    (P := @_root_.AlgebraicGeometry.IsQuasiAffineHom.{u})
  have hRI : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine presheaf_of_zariskiCover_presheaf_pullback_snd B S hS inferInstance hX hY hU
    fun i ↦ ?_
  have hi := presheaf_isQuasiAffineHom_of_isQuasiAffineHom_of_isAlgebraicSpace B S hS
    (isAlgebraicSpace_pullback B S hS (U i).ι f (hU.1 i).1 hX hY) (hU.1 i).1 (h i)
  rw [← pullbackSymmetry_hom_comp_fst (f := f) (g := (U i).ι)]
  exact MorphismProperty.RespectsIso.precomp _ _ _ hi

/-- **Stacks 03WM.** Suppose that quasi-affine morphisms of schemes satisfy effective descent along
surjective étale morphisms. The following are equivalent for a morphism `f` of algebraic spaces: `f`
is representable with quasi-affine represented base changes; `f` is quasi-affine; the base change of
`f` to some surjective étale chart `V` of the target is an object of the site that is quasi-affine
over `V`; `f` is quasi-affine over the members of some Zariski covering of the target. -/
theorem isQuasiAffineHom_tfae
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u}))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    List.TFAE [
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f,
      IsQuasiAffineHom B S hS f,
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y)
          (W : BigFppfOver B S hS)
          (e : yoneda.obj W ≅ pullback g f),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        _root_.AlgebraicGeometry.IsQuasiAffineHom
          ((BigFppfOver.toScheme B S hS).map
            (yoneda.preimage (e.hom ≫ pullback.fst g f)))),
      (∃ (I : Type u) (U : I → Subfunctor Y),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsQuasiAffineHom B S hS (pullback.fst (U i).ι f))
    ] := by
  tfae_have 1 → 2 := fun h ↦ isQuasiAffineHom_of_presheaf h
  tfae_have 2 → 1 := fun h ↦
    presheaf_isQuasiAffineHom_of_isQuasiAffineHom_of_isAlgebraicSpace B S hS hX hY h
  tfae_have 1 → 3 := fun h ↦ exists_etaleChart_isQuasiAffineHom_of_presheaf hY h
  tfae_have 3 → 1 := fun ⟨_, _, _, e, hs, he, hq⟩ ↦
    presheaf_isQuasiAffineHom_of_surjectiveEtaleChart hdesc hX hY e hs he hq
  tfae_have 2 → 4 := fun h ↦ exists_isZariskiCover_isQuasiAffineHom hY h
  tfae_have 4 → 1 := fun ⟨_, _, hU, h⟩ ↦
    presheaf_isQuasiAffineHom_of_zariskiCover B S hS hX hY hU h
  tfae_finish

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Immersions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ZariskiCover

/-!
# Representable properties of morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme `S` is an open immersion, a closed immersion or an
immersion if every base change of it to a scheme over `S` is.  Each of these is
`(P.inverseImage (AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presheaf` for a property `P` of
morphisms of schemes, and the results hold for every `P`.

## Main results

* `CategoryTheory.MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd`: a morphism of
  presheaves has the property if and only if its base changes to representable presheaves do.
* `CategoryTheory.MorphismProperty.presheaf_of_isIso`: isomorphisms have the property.
* `AlgebraicGeometry.Space.mono_of_presheaf`: a morphism which is representable by monomorphisms is
  a monomorphism.
* `AlgebraicGeometry.IsAlgebraicSpace.of_iso`: a presheaf isomorphic to an algebraic space is one.
* `AlgebraicGeometry.Space.isZariskiCover_top`: an algebraic space covers itself.
* `AlgebraicGeometry.Space.exists_surjective_etale_chart_of_presheaf`,
  `AlgebraicGeometry.Space.exists_isZariskiCover_of_presheaf`: the property holds on a surjective
  étale chart, and on a Zariski covering, of the target.
* `AlgebraicGeometry.Space.exists_etale_isPullback_presheaf_of_chart`: if it holds on one
  surjective étale chart, then it holds on every scheme over the target after a surjective étale
  base change.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 02YV](https://stacks.math.columbia.edu/tag/02YV)
* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
* [Stacks Project, Tag 03M4](https://stacks.math.columbia.edu/tag/03M4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] (P : MorphismProperty C) {F G : Cᵒᵖ ⥤ Type v}

/-- An isomorphism of presheaves is representable with every property `P` which contains the
identities and respects isomorphisms. -/
theorem presheaf_of_isIso [P.ContainsIdentities] [P.RespectsIso] (f : F ⟶ G) [IsIso f] :
    P.presheaf f :=
  relative.of_exists fun a g ↦
    ⟨a, g ≫ inv f, 𝟙 a, IsPullback.of_vert_isIso ⟨by simp⟩, P.id_mem a⟩

/-- If every base change of `f` to a representable presheaf is representable with `P`, then so is
`f`. -/
theorem presheaf_of_forall_presheaf_pullback_snd [P.RespectsIso] {f : F ⟶ G}
    (h : ∀ (Z : C) (g : yoneda.obj Z ⟶ G), P.presheaf (pullback.snd f g)) :
    P.presheaf f := by
  refine relative.of_exists fun a g ↦ ?_
  have hq := h a g
  refine ⟨hq.rep.pullback (𝟙 (yoneda.obj a)), hq.rep.fst (𝟙 _) ≫ pullback.fst f g,
    hq.rep.snd (𝟙 _), ?_, hq.property_snd (𝟙 _)⟩
  simpa using ((hq.rep.isPullback (𝟙 _)).flip.paste_vert (IsPullback.of_hasPullback f g).flip).flip

/-- A morphism of presheaves is representable with `P` if and only if each of its base changes to a
representable presheaf is. -/
theorem presheaf_iff_forall_presheaf_pullback_snd [P.RespectsIso] (f : F ⟶ G) :
    P.presheaf f ↔ ∀ (Z : C) (g : yoneda.obj Z ⟶ G), P.presheaf (pullback.snd f g) := by
  have := relative_isStableUnderBaseChange (F := yoneda) P
  exact ⟨fun hf _ g ↦ pullback_snd f g hf, presheaf_of_forall_presheaf_pullback_snd P⟩

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry

/-- A presheaf isomorphic to an algebraic space over `S` is an algebraic space over `S`. -/
theorem IsAlgebraicSpace.of_iso {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (h : IsAlgebraicSpace B S hS F) (e : F ≅ F') :
    IsAlgebraicSpace B S hS F' :=
  isAlgebraicSpace_of_iso B S hS e.symm h

namespace Space

section Mono

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of presheaves which is representable by monomorphisms of schemes is a monomorphism.
-/
theorem mono_of_presheaf {P : MorphismProperty Scheme.{u}}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hP : P ≤ MorphismProperty.monomorphisms Scheme.{u})
    (hf : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f) : Mono f :=
  MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
    (MorphismProperty.relative_monotone
      (fun _ _ _ h ↦ (BigFppfOver.toScheme B S hS).mono_of_mono_map (hP _ h)) _ hf)

/-- A morphism of the big fppf site of `S` which is an open immersion of schemes is a monomorphism.
-/
lemma inverseImage_isOpenImmersion_le_monomorphisms :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty
      Scheme.{u})
        (BigFppfOver.toScheme B S hS)) ≤
      MorphismProperty.monomorphisms (BigFppfOver B S hS) :=
  fun _ _ _ (_ : _root_.AlgebraicGeometry.IsOpenImmersion _) ↦
    (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance

/-- An open immersion of presheaves on the big fppf site of `S` is a monomorphism. -/
lemma mono_of_presheaf_isOpenImmersion {F P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : P ⟶ F}
    (hp : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} :
      MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p) : Mono p :=
  Space.mono_of_isOpenImmersion B S hS p hp

end Mono

section Top

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An algebraic space is an open subspace of itself. -/
theorem isOpenSubspace_top (hF : IsAlgebraicSpace B S hS F) :
    IsOpenSubspace B S hS (⊤ : Subfunctor F) :=
  ⟨hF.of_iso (asIso (Subfunctor.ι (⊤ : Subfunctor F))).symm,
    MorphismProperty.presheaf_of_isIso _ _⟩

/-- An algebraic space is a Zariski covering of itself. -/
theorem isZariskiCover_top (hF : IsAlgebraicSpace B S hS F) :
    IsZariskiCover B S hS PUnit.{u + 1} (fun _ ↦ (⊤ : Subfunctor F)) :=
  ⟨fun _ ↦ isOpenSubspace_top hF,
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac _
      (Sigma.ι_comp_desc (fun _ : PUnit.{u + 1} ↦ (⊤ : Subfunctor F).ι) PUnit.unit)⟩

end Top

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty Scheme.{u}) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : F ⟶ G` be a morphism to an algebraic space which is representable with `P`. Then `G`
has a surjective étale chart such that the base change of `f` to it is representable with `P`. -/
theorem exists_surjective_etale_chart_of_presheaf [P.RespectsIso]
    (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G}
    (hf : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f) :
    ∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) g ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) g ∧
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g) := by
  obtain ⟨V, g, h₁, h₂⟩ := hG.exists_atlas
  exact ⟨V, g, h₁, h₂,
    ((MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ f).1 hf) V g⟩

/-- Let `f : F ⟶ G` be a morphism to an algebraic space which is representable with `P`. Then `G`
has a Zariski covering such that the base change of `f` to each member is representable with `P`. -/
theorem exists_isZariskiCover_of_presheaf (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G}
    (hf : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f) :
    ∃ (I : Type u) (U : I → Subfunctor G), IsZariskiCover B S hS I U ∧
      ∀ i, (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
        (pullback.snd f (U i).ι) := by
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (P.inverseImage (BigFppfOver.toScheme B S hS))
  exact ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top hG,
    fun _ ↦ MorphismProperty.pullback_snd _ _ hf⟩

/-- Let `g` be a surjective étale chart of `G` such that the base change of `f : F ⟶ G` to it is
representable with `P`. Then for every `h : yoneda.obj a ⟶ G` there is a surjective étale morphism
`q : c ⟶ a` such that the base change of `f` along `yoneda.map q ≫ h` is representable with `P`. -/
theorem exists_etale_isPullback_presheaf_of_chart {f : F ⟶ G}
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ G}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hq : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g))
    (a : BigFppfOver B S hS) (h : yoneda.obj a ⟶ G) :
    ∃ (c : BigFppfOver B S hS) (q : c ⟶ a) (A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
      (m : A ⟶ F) (r : A ⟶ yoneda.obj c),
      Surjective ((BigFppfOver.toScheme B S hS).map q) ∧
      Etale ((BigFppfOver.toScheme B S hS).map q) ∧
      IsPullback m r f (yoneda.map q ≫ h) ∧
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r := by
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (P.inverseImage (BigFppfOver.toScheme B S hS))
  have sq := hs.rep.isPullback h
  refine ⟨hs.rep.pullback h, hs.rep.snd h, pullback (pullback.snd f g) (hs.rep.fst h),
    pullback.fst (pullback.snd f g) (hs.rep.fst h) ≫ pullback.fst f g,
    pullback.snd (pullback.snd f g) (hs.rep.fst h),
    hs.property h _ _ sq, he.property h _ _ sq, ?_,
    MorphismProperty.pullback_snd _ _ hq⟩
  rw [← sq.w]
  exact (IsPullback.of_hasPullback (pullback.snd f g) (hs.rep.fst h)).paste_horiz
    (IsPullback.of_hasPullback f g)

end Space

end AlgebraicGeometry

add_to_stacks 02YV "parts (1)-(3), for a property stable under composition"
  CategoryTheory.MorphismProperty.relative_isStableUnderComposition
add_to_stacks 02YV "parts (1)-(3), for the composition of two morphisms"
  CategoryTheory.MorphismProperty.comp_mem

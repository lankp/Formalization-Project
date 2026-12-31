/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineHomTfaeComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.AtlasOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative

/-!
# The five criteria for an affine morphism of algebraic spaces

Let `Q` be a property of morphisms of schemes that is Zariski local on the target. A morphism of
algebraic spaces is representable with `Q` if its base changes to affine schemes are. With `Q` the
affine morphisms, this gives that `f : X ⟶ Y` is affine if it is representable and affine, if its
base changes to affine schemes étale over `Y` are affine, if its base change to one surjective étale
chart of `Y` is, or if its restrictions over a Zariski covering of `Y` are
(`AlgebraicGeometry.Space.isAffineHom_tfae`).

## Main results

* `AlgebraicGeometry.Space.exists_representing_over_of_affineBaseChange`,
  `AlgebraicGeometry.Space.presheaf_of_affineBaseChange`: the statement above, over an object of the
  site and over an algebraic space.
* `AlgebraicGeometry.Space.exists_representing_of_zariskiCover_of_isAffine`: the base change to an
  affine scheme is representable with `Q` if this holds over a Zariski covering of the target.
* `AlgebraicGeometry.Space.presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace`: the represented
  base changes of an affine morphism are affine.
* `AlgebraicGeometry.Space.isAffineHom_of_zariskiCover_isAffineHom`: a morphism that is affine over
  a Zariski covering is affine.
* `AlgebraicGeometry.Space.isAffineHom_tfae`: the five conditions, if affine morphisms satisfy
  effective descent.

## References

* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-! ### Schemes with empty carrier -/

/-- Every big fppf site contains the empty schemes. -/
theorem BigFppfSite.contains_of_isEmpty (B : BigFppfSite.{u}) {Z : Scheme.{u}}
    (hZ : IsEmpty Z) : B.Contains Z := by
  refine lt_of_le_of_lt (Scheme.size_le_of_bounds le_rfl ?_ ?_) B.aleph0_lt_cutoff
  · have hsub : Subsingleton Z.affineOpens :=
      ⟨fun _ _ ↦ Subtype.ext (TopologicalSpace.Opens.ext (by ext x; exact (hZ.false x).elim))⟩
    exact (le_one_iff_subsingleton.mpr hsub).trans one_le_aleph0
  · exact fun U ↦ (le_one_iff_subsingleton.mpr inferInstance).trans one_le_aleph0

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Space

/-! ### Properties that are Zariski local on the target -/

/-- A pullback square stays one if its corner is replaced by an isomorphic object. -/
private theorem isPullback_of_iso_inv_comp {C : Type*} [Category C] {X Y Z P P' : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsPullback fst snd f g)
    (e : P ≅ P') (q : P' ⟶ Y) (hq : e.inv ≫ snd = q) : IsPullback (e.inv ≫ fst) q f g :=
  hpb.of_iso' e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simpa using hq) (by simp) (by simp)

/-- **Stacks 03JH, relative form.** Let `F` be an algebraic space, `π : F ⟶ h_T`, and let `Q` be
Zariski local on the target. If the base change of `π` to every affine scheme is represented by an
object whose projection has `Q`, then `F` is represented by an object whose projection to `T` has
`Q`. -/
theorem exists_representing_over_of_affineBaseChange
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    {T : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (π : F ⟶ yoneda.obj T)
    (hπ : ∀ Z : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
      ∀ g : yoneda.obj Z ⟶ yoneda.obj T,
        ∃ (W : BigFppfOver B S hS) (p : W ⟶ Z) (q : yoneda.obj W ⟶ F),
          IsPullback q (yoneda.map p) π g ∧ Q ((BigFppfOver.toScheme B S hS).map p)) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (P : Y ⟶ T),
      e.inv ≫ π = yoneda.map P ∧ Q ((BigFppfOver.toScheme B S hS).map P) := by
  obtain ⟨U₀, a, haS, haE⟩ := hF.exists_atlas
  choose V u hu hurange hVaff using
    fun U ↦ BigFppfOver.exists_affineOpen_restrict B S hS T U
  choose W p q hpb hQp using fun U ↦ hπ (V U) (hVaff U) (yoneda.map (u U))
  refine exists_representing_over_of_openCover B S hS hQ hF.isSheaf π
    (V := V) (W := W) (u := u) (p := p) (q := q) hu ?_ hpb hQp ?_
  · intro y
    have hy : y ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj T).Opens) := trivial
    rw [← iSup_affineOpens_eq_top] at hy
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨U, by rw [hurange U]; exact hU⟩
  · intro Z k hk hkcov
    have hne : Nonempty ((BigFppfOver.toScheme B S hS).obj T).affineOpens :=
      ⟨⟨⊥, isAffineOpen_bot _⟩⟩
    have hμ : max #((BigFppfOver.toScheme B S hS).obj T).affineOpens
        (max (2 ^ #((BigFppfOver.toScheme B S hS).obj U₀ : Type u))
          (2 ^ ((BigFppfOver.toScheme B S hS).obj U₀).size)) < B.cutoff :=
      max_lt (((BigFppfOver.toScheme B S hS).obj T).mk_affineOpens_le_size.trans_lt
          T.left.property)
        (Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit B.cutoff_isStrongPrelimit
          U₀.left.property)
    have := hk
    refine B.contains_of_openCover_of_size_le hμ (le_max_left _ _) k hkcov fun U ↦ ?_
    exact le_max_of_le_right (size_le_of_isOpenImmersion_of_atlas B S hS haS haE
      (isOpenImmersion_of_isPullback_yoneda_map B S hS (hu U) (hpb U)))

/-- Let `f : F ⟶ G` be a morphism of algebraic spaces and let `P` be Zariski local on the target. If
the base change of `f` to every affine scheme is represented by an object whose projection has `P`,
then `f` is representable and its represented base changes have `P`. -/
theorem presheaf_of_affineBaseChange {P : MorphismProperty Scheme.{u}}
    (hP : IsZariskiLocalAtTarget P) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G}
    (h : ∀ Z : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
      ∀ g : yoneda.obj Z ⟶ G,
        ∃ (W : BigFppfOver B S hS) (p : W ⟶ Z) (q : yoneda.obj W ⟶ F),
          IsPullback q (yoneda.map p) f g ∧ P ((BigFppfOver.toScheme B S hS).map p)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f := by
  refine MorphismProperty.relative.of_exists ?_
  intro T g
  have hpbT : IsPullback (pullback.fst f g) (pullback.snd f g) f g :=
    IsPullback.of_hasPullback f g
  have key : ∀ Z : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
      ∀ g' : yoneda.obj Z ⟶ yoneda.obj T,
        ∃ (W : BigFppfOver B S hS) (p : W ⟶ Z) (m : yoneda.obj W ⟶ pullback f g),
          IsPullback m (yoneda.map p) (pullback.snd f g) g' ∧
            P ((BigFppfOver.toScheme B S hS).map p) := by
    intro Z hZ g'
    obtain ⟨W, p, q, sq, hPp⟩ := h Z hZ (g' ≫ g)
    exact ⟨W, p, _, IsPullback.of_right' sq hpbT, hPp⟩
  obtain ⟨Y, e, p, hp, hPp⟩ :=
    exists_representing_over_of_affineBaseChange B S hS hP
      (isAlgebraicSpace_pullback B S hS f g hF (isAlgebraicSpace_yoneda B S hS T) hG)
      (pullback.snd f g) key
  exact ⟨Y, e.inv ≫ pullback.fst f g, p, isPullback_of_iso_inv_comp hpbT e _ hp, hPp⟩

/-- Let `F` be an algebraic space and let `Q` be Zariski local on the target. If `π : F ⟶ h_T` has
`Q` on affine base changes, then `F` is represented by an object whose projection to `T` has `Q`. -/
theorem exists_representing_over_of_holdsOnAffineBaseChange_of_isAlgebraicSpace
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    {T : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (π : F ⟶ yoneda.obj T)
    (hπ : HoldsOnAffineBaseChange B S hS Q π) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (P : Y ⟶ T),
      e.inv ≫ π = yoneda.map P ∧ Q ((BigFppfOver.toScheme B S hS).map P) :=
  exists_representing_over_of_affineBaseChange B S hS hQ hF π fun Z hZ g ↦
    let ⟨W, p, q, hpb, _, hp⟩ := hπ Z hZ g
    ⟨W, p, q, hpb, hp⟩

/-- Let `Q` be Zariski local on the target. A morphism of algebraic spaces that has `Q` on affine
base changes is representable, and its represented base changes have `Q`. -/
theorem presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace
    {Q : MorphismProperty Scheme.{u}} (hQ : IsZariskiLocalAtTarget Q)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) {π : F ⟶ G}
    (hπ : HoldsOnAffineBaseChange B S hS Q π) :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf π :=
  presheaf_of_affineBaseChange B S hS hQ hF hG fun Z hZ g ↦
    let ⟨W, p, q, hpb, _, hp⟩ := hπ Z hZ g
    ⟨W, p, q, hpb, hp⟩

/-- The site contains a scheme that is covered by finitely many open immersions from its objects. -/
private theorem contains_of_finite_openCover {ι : Type u} [Finite ι] (W : ι → BigFppfOver B S hS)
    (Z : Scheme.{u}) (k : ∀ i, (BigFppfOver.toScheme B S hS).obj (W i) ⟶ Z)
    (hk : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion (k i))
    (hkcov : ∀ z : Z, ∃ i, z ∈ Set.range (k i)) : B.Contains Z := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · exact B.contains_of_isEmpty ⟨fun z ↦ hemp.false (hkcov z).choose⟩
  · exact B.contains_of_openCover
      ((Cardinal.lt_aleph0_of_finite _).trans_le B.aleph0_lt_cutoff_cof.le)
      k hkcov fun i ↦ (W i).left.property

/-- Finitely many members of a Zariski covering cover a quasi-compact object. -/
private theorem exists_finset_cover_of_zariskiCover {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {I : Type u} {U : I → Subfunctor G} (hU : IsZariskiCover B S hS I U) {Z : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj Z)] (g : yoneda.obj Z ⟶ G) :
    ∃ σ : Finset I, ∀ y : (BigFppfOver.toScheme B S hS).obj Z, ∃ i : {i // i ∈ σ},
      y ∈ Set.range ((BigFppfOver.toScheme B S hS).map ((hU.1 i.1).2.rep.snd g)) := by
  obtain ⟨σ, hσ⟩ := (isCompact_univ
      (X := (BigFppfOver.toScheme B S hS).obj Z)).elim_finite_subcover
    (fun i ↦ Set.range ((BigFppfOver.toScheme B S hS).map ((hU.1 i).2.rep.snd g)))
    (fun i ↦ by
      have : _root_.AlgebraicGeometry.IsOpenImmersion
          ((BigFppfOver.toScheme B S hS).map ((hU.1 i).2.rep.snd g)) := (hU.1 i).2.property_snd g
      exact ((BigFppfOver.toScheme B S hS).map
        ((hU.1 i).2.rep.snd g)).isOpenEmbedding.isOpen_range)
    fun y _ ↦ Set.mem_iUnion.2 (exists_mem_range_snd_of_zariskiCover B S hS hU g y)
  refine ⟨σ, fun y ↦ ?_⟩
  obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 (hσ (Set.mem_univ y))
  exact ⟨⟨i, hi⟩, hy⟩

/-- Let the represented base changes of `F ×_G U ⟶ U` have `P`. Then the base change of `F ×_G Z ⟶
Z` to `Z ×_G U` is represented by an object whose projection to `Z ×_G U` has `P`. -/
private theorem exists_isPullback_of_presheaf_pullback_snd {P : MorphismProperty Scheme.{u}}
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} {U : Subfunctor G}
    (h : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f U.ι))
    {Z : BigFppfOver B S hS} {g : yoneda.obj Z ⟶ G} (hU : yoneda.relativelyRepresentable U.ι) :
    ∃ (W : BigFppfOver B S hS) (p : W ⟶ hU.pullback g) (q : yoneda.obj W ⟶ pullback f g),
      IsPullback q (yoneda.map p) (pullback.snd f g) (yoneda.map (hU.snd g)) ∧
      P ((BigFppfOver.toScheme B S hS).map p) := by
  have step := (h.rep.isPullback (hU.fst g)).paste_horiz (IsPullback.of_hasPullback f U.ι)
  rw [(hU.isPullback g).w] at step
  exact ⟨_, _, _, IsPullback.of_right' step (IsPullback.of_hasPullback f g), h.property_snd _⟩

/-- Let `P` be Zariski local on the target. If the represented base changes of `f : F ⟶ G` have `P`
over the members of a Zariski covering of `G`, then the base change of `f` to every affine scheme is
represented by an object whose projection has `P`. -/
theorem exists_representing_of_zariskiCover_of_isAffine {P : MorphismProperty Scheme.{u}}
    (hP : IsZariskiLocalAtTarget P) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) {f : F ⟶ G}
    {I : Type u} {U : I → Subfunctor G} (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.snd f (U i).ι))
    {Z : BigFppfOver B S hS} (hZ : IsAffine ((BigFppfOver.toScheme B S hS).obj Z))
    (g : yoneda.obj Z ⟶ G) :
    ∃ (W : BigFppfOver B S hS) (p : W ⟶ Z) (q : yoneda.obj W ⟶ F),
      IsPullback q (yoneda.map p) f g ∧ P ((BigFppfOver.toScheme B S hS).map p) := by
  have := hZ
  have hpbT : IsPullback (pullback.fst f g) (pullback.snd f g) f g :=
    IsPullback.of_hasPullback f g
  choose W p q hpb hPp using fun i ↦ exists_isPullback_of_presheaf_pullback_snd B S hS (h i)
    (g := g) (hU.1 i).2.rep
  obtain ⟨σ, hσ⟩ := exists_finset_cover_of_zariskiCover B S hS hU g
  obtain ⟨Y₀, e, p₀, hp₀, hPp₀⟩ := exists_representing_over_of_openCover B S hS hP
    (BigFppfOver.isSheaf_pullback_yoneda_obj f g hF.isSheaf hG.isSheaf)
    (pullback.snd f g)
    (V := fun i : {i // i ∈ σ} ↦ (hU.1 i.1).2.rep.pullback g)
    (W := fun i : {i // i ∈ σ} ↦ W i.1) (u := fun i : {i // i ∈ σ} ↦ (hU.1 i.1).2.rep.snd g)
    (p := fun i : {i // i ∈ σ} ↦ p i.1) (q := fun i : {i // i ∈ σ} ↦ q i.1)
    (fun i : {i // i ∈ σ} ↦ (hU.1 i.1).2.property_snd g) hσ (fun i ↦ hpb i.1) (fun i ↦ hPp i.1)
    (contains_of_finite_openCover B S hS fun i : {i // i ∈ σ} ↦ W i.1)
  exact ⟨Y₀, p₀, e.inv ≫ pullback.fst f g, isPullback_of_iso_inv_comp hpbT e _ hp₀, hPp₀⟩

/-! ### The characterizations of affine morphisms -/

/-- **Stacks 03WG, (2) ⟹ (1).** An affine morphism of algebraic spaces is representable, and its
represented base changes are affine. -/
theorem presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsAffineHom B S hS f) :
    yoneda.relativelyRepresentable f ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f := by
  have h := presheaf_of_holdsOnAffineBaseChange_of_isAlgebraicSpace B S hS
    isZariskiLocalAtTarget_isAffineHom hX hY
    ((isAffineHom_iff_holdsOnAffineBaseChange f).1 hf)
  exact ⟨h.rep, h⟩

/-- **Stacks 03WG, (4) ⟹ (1).** Suppose that affine morphisms of schemes satisfy effective descent
along surjective étale morphisms. A morphism of algebraic spaces that is affine over a surjective
étale chart of its target is representable, and its represented base changes are affine. -/
theorem presheaf_isAffineHom_of_etaleChart_of_isAlgebraicSpace
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ Y}
    (hs : IsSurjective B S hS g) (he : IsEtale B S hS g)
    (h₄ : IsAffineHom B S hS (Limits.pullback.snd f g)) :
    yoneda.relativelyRepresentable f ∧
      (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  presheaf_isAffineHom_of_surjectiveEtaleChart hdesc hX hY hs he
    (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS
      (isAlgebraicSpace_pullback B S hS f g hX (isAlgebraicSpace_yoneda B S hS V) hY)
      (isAlgebraicSpace_yoneda B S hS V) h₄).2

/-- **Stacks 03WG, (5) ⟹ (2).** A morphism of algebraic spaces that is affine over the members of a
Zariski covering of its target is affine. -/
theorem isAffineHom_of_zariskiCover_isAffineHom
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    {I : Type u} {U : I → Subfunctor Y} (hU : IsZariskiCover B S hS I U)
    (h₅ : ∀ i, IsAffineHom B S hS (Limits.pullback.snd f (U i).ι)) :
    IsAffineHom B S hS f := by
  refine (isAffineHom_iff_holdsOnAffineBaseChange f).2 fun Z hZ g ↦ ?_
  obtain ⟨W, p, q, hpb, hp⟩ := exists_representing_of_zariskiCover_of_isAffine B S hS
    isZariskiLocalAtTarget_isAffineHom hX hY hU (fun i ↦
      (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS
        (isAlgebraicSpace_pullback B S hS f (U i).ι hX (hU.1 i).1 hY) (hU.1 i).1 (h₅ i)).2) hZ g
  have := hp
  have := hZ
  exact ⟨W, p, q, hpb, isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map p), hp⟩

/-- **Stacks 03WG.** Suppose that affine morphisms of schemes satisfy effective descent along
surjective étale morphisms. The following are equivalent for a morphism `f` of algebraic spaces: `f`
is representable with affine represented base changes; `f` is affine; the base change of `f` to
every affine étale chart of the target is affine; `f` is affine over some surjective étale chart of
the target; `f` is affine over the members of some Zariski covering of the target. -/
theorem isAffineHom_tfae {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})) :
    List.TFAE [
      (yoneda.relativelyRepresentable f ∧
        (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f),
      IsAffineHom B S hS f,
      (∀ (V : BigAffineFppf B S hS)
        (g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj V) ⟶ Y),
        IsEtale B S hS g →
          ∃ (W : BigAffineFppf B S hS)
            (p : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj W) ⟶ X)
            (q : (BigAffineFppf.inclusion B S hS).obj W ⟶
              (BigAffineFppf.inclusion B S hS).obj V),
            IsPullback p (yoneda.map q) f g),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        IsSurjective B S hS g ∧
        IsEtale B S hS g ∧
        IsAffineHom B S hS (Limits.pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor Y),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsAffineHom B S hS (Limits.pullback.snd f (U i).ι))] := by
  tfae_have 1 → 2 := fun h ↦ isAffineHom_of_presheaf h.2
  tfae_have 2 → 3 := fun h V g _ ↦ h V g
  tfae_have 3 → 4 := fun h ↦ exists_etaleChart_isAffineHom_of_isEtale_affine hX hY h
  tfae_have 4 → 1 := fun ⟨_, _, hs, he, h₄⟩ ↦
    presheaf_isAffineHom_of_etaleChart_of_isAlgebraicSpace B S hS hdesc hX hY hs he h₄
  tfae_have 2 → 5 := fun h ↦ IsAffineHom.exists_zariskiCover hY h
  tfae_have 5 → 2 := fun ⟨_, _, hU, h₅⟩ ↦
    isAffineHom_of_zariskiCover_isAffineHom B S hS hX hY hU h₅
  tfae_finish

end Space

end AlgebraicGeometry

end

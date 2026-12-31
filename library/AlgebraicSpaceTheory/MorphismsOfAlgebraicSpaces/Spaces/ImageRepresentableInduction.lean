/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ImageRepresentableInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenImmersionSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionZeroLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteUnionRepresentable
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.DegreeOneOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleDiagonalDecomposition

/-!
# Representability of the image of a quasi-affine open subspace

Let `T' ⟶ T` be an étale morphism of affine schemes, let `X ⟶ T` be a separated and locally
quasi-finite morphism of algebraic spaces, and let `V` be an open subspace of `T' ×_T X` that is
quasi-affine over `T'`. The image `U` of `V` in `X` is a quasi-compact open subspace and a scheme.

The proof is an induction on a bound for the degrees of the fibres of `T' ⟶ T`. If the bound is `1`,
then `T' ⟶ T` is an open immersion and `U = V`. In general, the complement of the diagonal of `T'
×_T T'` is an affine scheme over `T'` with a smaller bound. Its case and that of `V` show that `T'
×_T U` is a scheme, and `U` is a scheme by étale descent.

## References

* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
* [Stacks Project, Tag 03WM](https://stacks.math.columbia.edu/tag/03WM)
* [Stacks Project, Tag 03WU](https://stacks.math.columbia.edu/tag/03WU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open DCAG.SeparationLocal (openObjHom)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Sections of the image -/

/-- Let `V` be an open subspace of `T' ×_T X` with image `U` in `X`. A morphism from a scheme to
`U`, composed with `X ⟶ T`, has its image in the image of `t : T' ⟶ T`. -/
theorem range_map_app_subset_range_map_of_mem_image
    {T' T : BigFppfOver B S hS} {t : T' ⟶ T}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T)
    (V : Subfunctor (pullback (yoneda.map t) f))
    (a : (BigFppfOver B S hS)ᵒᵖ)
    (x : (openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor
        (V.ι ≫ pullback.snd (yoneda.map t) f)))).toFunctor.obj a) :
    Set.range ((BigFppfOver.toScheme B S hS).map (f.app a x.1)) ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map t) := by
  rintro - ⟨z, rfl⟩
  obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS a.unop z
  have hmem := (mem_openSubspaceOfPoints_iff B S hS _ x.1).1 x.2
  obtain ⟨v, hv⟩ := hmem (Set.mem_range_self (p.class B S hS (yoneda.obj a.unop)))
  have hyeq : yoneda.map (f.app a x.1) = yonedaEquiv.symm x.1 ≫ f := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
  have key : pointsMap B S hS (yoneda.obj T') (yoneda.map t)
      (pointsMap B S hS V.toFunctor (V.ι ≫ pullback.fst (yoneda.map t) f) v) =
      pointsMap B S hS (yoneda.obj a.unop) (yoneda.map (f.app a x.1))
        (p.class B S hS (yoneda.obj a.unop)) := by
    rw [← pointsMap_comp_apply, Category.assoc, pullback.condition, ← Category.assoc,
      pointsMap_comp_apply, hv, hyeq, pointsMap_comp_apply]
  refine ⟨pointsToScheme B S hS T'
    (pointsMap B S hS V.toFunctor (V.ι ≫ pullback.fst (yoneda.map t) f) v), ?_⟩
  rw [← pointsToScheme_pointsMap_yoneda, key, pointsToScheme_pointsMap_yoneda,
    pointsToScheme_class, hp]

/-! ### The base change `T' ×_T U` -/

/-- Let `G` be a subsheaf of `X`. Then `G ×_X (T' ×_T X)` is the fibre product of `G` and `T'` over
`T`. -/
theorem isPullback_pullback_ι_pullback_snd
    {T' T : BigFppfOver B S hS} (t : T' ⟶ T)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T) (G : Subfunctor X) :
    IsPullback (pullback.fst G.ι (pullback.snd (yoneda.map t) f))
      (pullback.snd G.ι (pullback.snd (yoneda.map t) f) ≫ pullback.fst (yoneda.map t) f)
      (G.ι ≫ f) (yoneda.map t) :=
  (IsPullback.of_hasPullback G.ι (pullback.snd (yoneda.map t) f)).paste_vert
    (IsPullback.of_hasPullback (yoneda.map t) f).flip

/-- Two fibre products of the same morphisms are both representable if one is. -/
private theorem isRepresentable_of_isPullback_of_isPullback
    {P P' F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : P ⟶ F} {b : P ⟶ G} {a' : P' ⟶ F}
    {b' : P' ⟶ G} {c : F ⟶ H} {d : G ⟶ H} (sq : IsPullback a b c d) (sq' : IsPullback a' b' c d)
    (h : P.IsRepresentable) : P'.IsRepresentable :=
  have _h := h
  Functor.IsRepresentable.mk' (P.reprW ≪≫ sq.isoIsPullback _ _ sq')

/-- Let `G` be a subsheaf of `X`. If `G ×_X (T' ×_T X)` is representable, then so is `G ×_T T'`. -/
theorem isRepresentable_pullback_ι_comp_of_isRepresentable
    {T' T : BigFppfOver B S hS} (t : T' ⟶ T)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T) (G : Subfunctor X)
    (h : (pullback G.ι (pullback.snd (yoneda.map t) f)).IsRepresentable) :
    (pullback (G.ι ≫ f) (yoneda.map t)).IsRepresentable :=
  isRepresentable_of_isPullback_of_isPullback (isPullback_pullback_ι_pullback_snd t f G)
    (IsPullback.of_hasPullback (G.ι ≫ f) (yoneda.map t)) h

/-! ### The case of an open immersion -/

/-- Let `t : T' ⟶ T` be an open immersion with `T'` affine, and let `V` be an open subspace of `T'
×_T X` that is quasi-affine over `T'`, with image `U` in `X`. Then `T' ×_T U` is representable. -/
theorem isRepresentable_pullback_image_of_isOpenImmersion
    {T' T : BigFppfOver B S hS} (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    {t : T' ⟶ T} (ht : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map t))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T)
    (V : Subfunctor (pullback (yoneda.map t) f)) (hV : IsOpenSubspace B S hS V)
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f)) :
    (pullback ((openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).ι ≫ f) (yoneda.map t)).IsRepresentable := by
  have hmt : Mono t := inverseImage_isOpenImmersion_le_monomorphisms t ht
  have hmyt : Mono (yoneda.map t) := inferInstance
  have hsnd : IsOpenImmersion B S hS (pullback.snd (yoneda.map t) f) :=
    presheaf_of_isPullback B S hS (IsPullback.of_hasPullback (yoneda.map t) f)
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ t).2 ht)
  have hViso := isIso_lift_range_pointsMap_of_isOpenImmersion B S hS hsnd hV
  set U := openSubspaceOfPoints B S hS X
    (Set.range (pointsMap B S hS V.toFunctor
      (V.ι ≫ pullback.snd (yoneda.map t) f))) with hU
  set j := Subfunctor.lift (V.ι ≫ pullback.snd (yoneda.map t) f)
    (range_le_openSubspaceOfPoints_range_pointsMap
      (V.ι ≫ pullback.snd (yoneda.map t) f)) with hjdef
  have hj : j ≫ U.ι = V.ι ≫ pullback.snd (yoneda.map t) f := Subfunctor.lift_ι _ _
  have hVrep : V.toFunctor.IsRepresentable :=
    (isRepresentable_of_isQuasiAffineHom_openSubspace hT' t f V hVqa).1
  have _hUrep : U.toFunctor.IsRepresentable :=
    Functor.IsRepresentable.mk' (V.toFunctor.reprW ≪≫ asIso j)
  set q : U.toFunctor ⟶ yoneda.obj T' :=
    inv j ≫ V.ι ≫ pullback.fst (yoneda.map t) f with hq
  have hfac : U.ι ≫ f = q ≫ yoneda.map t := by
    rw [hq, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc
      (V.ι) (pullback.snd (yoneda.map t) f) f, ← hj, Category.assoc,
      IsIso.inv_hom_id_assoc]
  have sq : IsPullback (𝟙 U.toFunctor) q (U.ι ≫ f) (yoneda.map t) := by
    rw [hfac]
    exact IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact isRepresentable_of_isPullback_of_isPullback sq
    (IsPullback.of_hasPullback (U.ι ≫ f) (yoneda.map t)) inferInstance

/-- Let `t : T' ⟶ T` be étale with `T'` affine and fibres of degree at most `1`, and let `V` be an
open subspace of `T' ×_T X` that is quasi-affine over `T'`, with image `U` in `X`. Then `T' ×_T U`
is representable. -/
theorem isRepresentable_pullback_image_of_boundsFiberDegrees_one
    {T' T : BigFppfOver B S hS} (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    {t : T' ⟶ T} (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    (hdeg : BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map t) ((1 : ℕ) : ℤ))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ yoneda.obj T)
    (V : Subfunctor (pullback (yoneda.map t) f)) (hV : IsOpenSubspace B S hS V)
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f)) :
    (pullback ((openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).ι ≫ f) (yoneda.map t)).IsRepresentable := by
  have _ht := ht
  exact isRepresentable_pullback_image_of_isOpenImmersion hT'
    (isOpenImmersion_of_boundsFiberDegrees_one _ hdeg) f V hV hVqa

/-! ### Cartesian squares

Below, `P = Y₁ ×_{Y₀} X`, the morphisms `α, β : A ⟶ Y₁` agree over `Y₀`, and `Q` is the base change
of `P` along `α`. The case of interest is `A = Y₁ ×_{Y₀} Y₁` with its two projections. -/

/-- The base change `Q` of `P = Y₁ ×_{Y₀} X` along `α` is also its base change along `β`. -/
private theorem isPullback_otherProjection {C : Type*} [Category C]
    {Y₀ Y₁ X A P Q : C} {t : Y₁ ⟶ Y₀} {f : X ⟶ Y₀} {α β : A ⟶ Y₁}
    {p₁ : P ⟶ Y₁} {p₂ : P ⟶ X} {r₁ : Q ⟶ A} {r₂ : Q ⟶ P} {v : Q ⟶ P}
    (hP : IsPullback p₁ p₂ t f) (hQ : IsPullback r₁ r₂ α p₁)
    (hv₁ : v ≫ p₁ = r₁ ≫ β) (hv₂ : v ≫ p₂ = r₂ ≫ p₂) (hαβ : α ≫ t = β ≫ t) :
    IsPullback v r₁ p₁ β := by
  have hbig : IsPullback (v ≫ p₂) r₁ f (β ≫ t) := by
    rw [hv₂, ← hαβ]
    exact hQ.flip.paste_horiz hP.flip
  exact hbig.of_right hv₁ hP.flip

/-- If `A = Y₁ ×_{Y₀} Y₁` with projections `α` and `β`, then `Q = P ×_X P`. -/
private theorem isPullback_otherProjection_of_isPullback {C : Type*} [Category C]
    {Y₀ Y₁ X A P Q : C} {t : Y₁ ⟶ Y₀} {f : X ⟶ Y₀} {α β : A ⟶ Y₁}
    {p₁ : P ⟶ Y₁} {p₂ : P ⟶ X} {r₁ : Q ⟶ A} {r₂ : Q ⟶ P} {v : Q ⟶ P}
    (hP : IsPullback p₁ p₂ t f) (hQ : IsPullback r₁ r₂ α p₁)
    (hv₁ : v ≫ p₁ = r₁ ≫ β) (hv₂ : v ≫ p₂ = r₂ ≫ p₂) (hαβ : IsPullback α β t t) :
    IsPullback v r₂ p₂ p₂ := by
  have hA : IsPullback v r₁ p₁ β := isPullback_otherProjection hP hQ hv₁ hv₂ hαβ.w
  have hs : IsPullback v (r₁ ≫ α) (p₁ ≫ t) t := hA.paste_vert hαβ.flip
  rw [hQ.w, hP.w] at hs
  exact hs.of_bot hv₂ hP.flip

/-- Let `δ` be a section of `β`. Then `P` is the base change of `Q` along `δ`. -/
private theorem isPullback_diagonalSection {C : Type*} [Category C]
    {Y₀ Y₁ X A P Q : C} {t : Y₁ ⟶ Y₀} {f : X ⟶ Y₀} {α β : A ⟶ Y₁}
    {p₁ : P ⟶ Y₁} {p₂ : P ⟶ X} {r₁ : Q ⟶ A} {r₂ : Q ⟶ P} {v : Q ⟶ P}
    (hP : IsPullback p₁ p₂ t f) (hQ : IsPullback r₁ r₂ α p₁)
    (hv₁ : v ≫ p₁ = r₁ ≫ β) (hv₂ : v ≫ p₂ = r₂ ≫ p₂) (hαβ : α ≫ t = β ≫ t)
    {δ : Y₁ ⟶ A} (hδβ : δ ≫ β = 𝟙 Y₁) {d : P ⟶ Q} (hd₁ : d ≫ r₁ = p₁ ≫ δ)
    (hdv : d ≫ v = 𝟙 P) : IsPullback d p₁ r₁ δ := by
  have hA : IsPullback v r₁ p₁ β := isPullback_otherProjection hP hQ hv₁ hv₂ hαβ
  have hs : IsPullback (d ≫ v) p₁ p₁ (δ ≫ β) := by
    rw [hdv, hδβ]
    exact IsPullback.of_id_fst
  exact hs.of_right hd₁ hA

/-- A subsheaf that is the base change of an open subspace is an open subspace. -/
private theorem isOpenSubspace_of_isPullback
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : Subfunctor X} {N : Subfunctor Y}
    {l : N.toFunctor ⟶ Z.toFunctor} {g : Y ⟶ X} (sq : IsPullback l N.ι Z.ι g)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsOpenSubspace B S hS Z) : IsOpenSubspace B S hS N :=
  ⟨(isAlgebraicSpace_pullback B S hS Z.ι g hZ.1 hY hX).of_iso
      (sq.isoIsPullback _ _ (IsPullback.of_hasPullback Z.ι g)).symm,
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hZ.2⟩

/-- Let `δ` be a section of `α` and of `β`. Then `P` is the base change of `Q` along `δ`, by a
common section of the two projections of `Q`. -/
private theorem exists_isPullback_diagonalSection {C : Type*} [Category C]
    {Y₀ Y₁ X A P Q : C} {t : Y₁ ⟶ Y₀} {f : X ⟶ Y₀} {α β : A ⟶ Y₁}
    {p₁ : P ⟶ Y₁} {p₂ : P ⟶ X} {r₁ : Q ⟶ A} {r₂ : Q ⟶ P} {v : Q ⟶ P}
    (hP : IsPullback p₁ p₂ t f) (hQ : IsPullback r₁ r₂ α p₁)
    (hv₁ : v ≫ p₁ = r₁ ≫ β) (hv₂ : v ≫ p₂ = r₂ ≫ p₂) (hαβ : α ≫ t = β ≫ t)
    {δ : Y₁ ⟶ A} (hδα : δ ≫ α = 𝟙 Y₁) (hδβ : δ ≫ β = 𝟙 Y₁) :
    ∃ d : P ⟶ Q, IsPullback d p₁ r₁ δ ∧ d ≫ r₂ = 𝟙 P ∧ d ≫ v = 𝟙 P := by
  have h : (p₁ ≫ δ) ≫ α = 𝟙 P ≫ p₁ := by
    rw [Category.assoc, hδα, Category.comp_id, Category.id_comp]
  have hd : hQ.lift (p₁ ≫ δ) (𝟙 P) h ≫ v = 𝟙 P := by
    refine hP.hom_ext ?_ ?_
    · rw [Category.assoc, hv₁, ← Category.assoc, hQ.lift_fst, Category.assoc, hδβ,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hv₂, ← Category.assoc, hQ.lift_snd, Category.id_comp]
  exact ⟨_, isPullback_diagonalSection hP hQ hv₁ hv₂ hαβ hδβ (hQ.lift_fst _ _ _) hd,
    hQ.lift_snd _ _ _, hd⟩

/-- The base change of `P` along `j ≫ α` is the base change of `Q` along `j`. -/
private theorem exists_isPullback_comp {C : Type*} [Category C]
    {Y₀ Y₁ X A A' P Q Q' : C} {t : Y₁ ⟶ Y₀} {f : X ⟶ Y₀} {α β : A ⟶ Y₁}
    {p₁ : P ⟶ Y₁} {p₂ : P ⟶ X} {r₁ : Q ⟶ A} {r₂ : Q ⟶ P} {v : Q ⟶ P}
    (hP : IsPullback p₁ p₂ t f) (hQ : IsPullback r₁ r₂ α p₁)
    (hv₁ : v ≫ p₁ = r₁ ≫ β) (hv₂ : v ≫ p₂ = r₂ ≫ p₂) {j : A' ⟶ A} {s₁ : Q' ⟶ A'} {s₂ v' : Q' ⟶ P}
    (hQ' : IsPullback s₁ s₂ (j ≫ α) p₁) (h₁ : v' ≫ p₁ = s₁ ≫ j ≫ β) (h₂ : v' ≫ p₂ = s₂ ≫ p₂) :
    ∃ m : Q' ⟶ Q, IsPullback s₁ m j r₁ ∧ m ≫ r₂ = s₂ ∧ m ≫ v = v' := by
  have h : (s₁ ≫ j) ≫ α = s₂ ≫ p₁ := by rw [Category.assoc, hQ'.w]
  refine ⟨hQ.lift (s₁ ≫ j) s₂ h, .of_bot ?_ (hQ.lift_fst _ _ _).symm hQ, hQ.lift_snd _ _ _,
    hP.hom_ext ?_ ?_⟩
  · rw [hQ.lift_snd]
    exact hQ'
  · rw [Category.assoc, hv₁, ← Category.assoc, hQ.lift_fst, Category.assoc, h₁]
  · rw [Category.assoc, hv₂, ← Category.assoc, hQ.lift_snd, h₂]

/-- Let `a, b : A ⟶ T'` agree over `T`, and let `P = T' ×_T X`. The base change of `P` along `a`
maps to `P` over `b` and over `X`. -/
private theorem exists_pullback_comparison {T' T : BigFppfOver B S hS} {t : T' ⟶ T}
    {X A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ yoneda.obj T} {a b : A ⟶ yoneda.obj T'}
    (h : a ≫ yoneda.map t = b ≫ yoneda.map t) :
    ∃ v : pullback a (pullback.fst (yoneda.map t) f) ⟶ pullback (yoneda.map t) f,
      v ≫ pullback.fst (yoneda.map t) f = pullback.fst a _ ≫ b ∧
        v ≫ pullback.snd (yoneda.map t) f = pullback.snd a _ ≫ pullback.snd (yoneda.map t) f ∧
        IsPullback v (pullback.fst a _) (pullback.fst (yoneda.map t) f) b := by
  have hc : (pullback.fst a (pullback.fst (yoneda.map t) f) ≫ b) ≫ yoneda.map t =
      (pullback.snd a _ ≫ pullback.snd (yoneda.map t) f) ≫ f := by
    rw [Category.assoc, ← h, ← Category.assoc, pullback.condition, Category.assoc,
      pullback.condition, Category.assoc]
  exact ⟨pullback.lift _ _ hc, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    isPullback_otherProjection (IsPullback.of_hasPullback _ f) (IsPullback.of_hasPullback a _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) h⟩

/-! ### The complement of the diagonal -/

/-- An isomorphism of schemes restricts to one between an open subscheme and its inverse image. -/
private theorem exists_iso_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    ∃ k : (e.hom ⁻¹ᵁ U).toScheme ≅ U.toScheme, k.hom ≫ U.ι = (e.hom ⁻¹ᵁ U).ι ≫ e.hom :=
  ⟨asIso (e.hom ∣_ U), morphismRestrict_ι _ _⟩

/-- A bound for the degrees of the fibres of `p` is one for those of its composite with an
isomorphism. -/
private theorem boundsFiberDegrees_iso_hom_comp {X Y Z : Scheme.{u}} (e : X ≅ Y) (p : Y ⟶ Z)
    {n : ℤ} (h : BoundsFiberDegrees p n) : BoundsFiberDegrees (e.hom ≫ p) n :=
  have _ : MorphismProperty.RespectsIso
      (fun {_ _ : Scheme.{u}} (p : _ ⟶ _) ↦ BoundsFiberDegrees p n) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  MorphismProperty.RespectsIso.precomp
    (fun {_ _ : Scheme.{u}} (p : _ ⟶ _) ↦ BoundsFiberDegrees p n) e.hom p h

/-- Let `t : T' ⟶ T` be an étale morphism of affine schemes whose fibres have degree at most `n +
1`. The complement of the diagonal in `T' ×_T T'` is affine. Its first projection to `T'` is étale
with fibres of degree at most `n`. -/
theorem exists_bigFppfOver_offDiagonal
    {T' T : BigFppfOver B S hS} (t : T' ⟶ T)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    (n : ℕ)
    (hdeg : BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map t) ((n + 1 : ℕ) : ℤ)) :
    ∃ (Tst : BigFppfOver B S hS) (j : Tst ⟶ pullback t t),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Tst) ∧
      Etale ((BigFppfOver.toScheme B S hS).map (j ≫ pullback.fst t t)) ∧
      BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map (j ≫ pullback.fst t t)) (n : ℤ) ∧
      ∀ z : ((BigFppfOver.toScheme B S hS).obj (pullback t t) : Scheme.{u}),
        z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (pullback.diagonal t)) ∨
        z ∈ Set.range ((BigFppfOver.toScheme B S hS).map j) := by
  have _ : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  let m := (BigFppfOver.toScheme B S hS).map t
  have hsq := (IsPullback.of_hasPullback t t).map (BigFppfOver.toScheme B S hS)
  let e : (BigFppfOver.toScheme B S hS).obj (pullback t t) ≅ pullback m m := hsq.isoPullback
  have he : (BigFppfOver.toScheme B S hS).map (pullback.diagonal t) ≫ e.hom =
      pullback.diagonal m := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hsq.isoPullback_hom_fst, ← Functor.map_comp, pullback.diagonal_fst,
        CategoryTheory.Functor.map_id, pullback.diagonal_fst]
    · rw [Category.assoc, hsq.isoPullback_hom_snd, ← Functor.map_comp, pullback.diagonal_snd,
        CategoryTheory.Functor.map_id, pullback.diagonal_snd]
  obtain ⟨k, hk⟩ := exists_iso_preimage e (offDiagonal m)
  let j := openObjHom B S hS (pullback t t) (e.hom ⁻¹ᵁ offDiagonal m).ι
  have hj : (BigFppfOver.toScheme B S hS).map (j ≫ pullback.fst t t) =
      k.hom ≫ (offDiagonal m).ι ≫ pullback.fst m m := by
    rw [← Category.assoc, hk, Category.assoc, hsq.isoPullback_hom_fst, Functor.map_comp]
    exact congrArg (· ≫ _) (rfl : (BigFppfOver.toScheme B S hS).map j = _)
  refine ⟨_, j, ?_, ?_, ?_, fun z ↦ ?_⟩
  · have _ : IsAffine (offDiagonal m).toScheme := isAffine_offDiagonal m
    exact (IsAffine.of_isIso k.hom : IsAffine (e.hom ⁻¹ᵁ offDiagonal m).toScheme)
  · exact hj ▸ (inferInstance : Etale (k.hom ≫ (offDiagonal m).ι ≫ pullback.fst m m))
  · exact hj ▸ boundsFiberDegrees_iso_hom_comp k _ (boundsFiberDegrees_offDiagonal_fst m n hdeg)
  · by_cases hz : e.hom z ∈ offDiagonal m
    · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
    · rw [← SetLike.mem_coe, coe_offDiagonal, Set.mem_compl_iff, not_not] at hz
      obtain ⟨y, hy⟩ := hz
      refine Or.inl ⟨y, e.hom.homeomorph.injective ?_⟩
      exact ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun k ↦ k y) he)).trans hy

/-! ### Points over the same point of `X` -/

/-- Let `P = T' ×_T X`, and let `j : A ⟶ T' ×_T T'` cover the complement of the diagonal. Two points
of `P` over the same point of `X` agree or come from a point of the base change of `P` to `A`. -/
private theorem eq_or_exists_pointsMap_eq_of_offDiagonal {T' T A : BigFppfOver B S hS} {t : T' ⟶ T}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ yoneda.obj T} {j : A ⟶ pullback t t}
    (hj : ∀ z, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (pullback.diagonal t)) ∨
      z ∈ Set.range ((BigFppfOver.toScheme B S hS).map j))
    {v : pullback (yoneda.map (j ≫ pullback.fst t t)) (pullback.fst (yoneda.map t) f) ⟶
      pullback (yoneda.map t) f}
    (h₁ : v ≫ pullback.fst _ f = pullback.fst _ _ ≫ yoneda.map (j ≫ pullback.snd t t))
    (h₂ : v ≫ pullback.snd _ f = pullback.snd _ _ ≫ pullback.snd _ f)
    (y z : points B S hS (pullback (yoneda.map t) f))
    (h : pointsMap B S hS _ (pullback.snd (yoneda.map t) f) y =
      pointsMap B S hS _ (pullback.snd (yoneda.map t) f) z) :
    y = z ∨ ∃ u, pointsMap B S hS _ v u = y ∧ pointsMap B S hS _ (pullback.snd _ _) u = z := by
  have hP := IsPullback.of_hasPullback (yoneda.map t) f
  have hT := (IsPullback.of_hasPullback t t).map yoneda
  have hQ := IsPullback.of_hasPullback (yoneda.map (pullback.fst t t))
    (pullback.fst (yoneda.map t) f)
  obtain ⟨w, hw₁, hw₂, -⟩ := exists_pullback_comparison (f := f) hT.w
  obtain ⟨d, hd, hd₂, hdw⟩ := exists_isPullback_diagonalSection hP hQ hw₁ hw₂ hT.w
    (δ := yoneda.map (pullback.diagonal t))
    (by rw [← yoneda.map_comp, pullback.diagonal_fst, CategoryTheory.Functor.map_id])
    (by rw [← yoneda.map_comp, pullback.diagonal_snd, CategoryTheory.Functor.map_id])
  rw [yoneda.map_comp j (pullback.snd t t)] at h₁
  obtain ⟨m, hm, hm₂, hmw⟩ := exists_isPullback_comp hP hQ hw₁ hw₂ (j := yoneda.map j)
    (by rw [← yoneda.map_comp]; exact IsPullback.of_hasPullback _ _) h₁ h₂
  obtain ⟨c, rfl, rfl⟩ := exists_points_of_isPullback B S hS
    (isPullback_otherProjection_of_isPullback hP hQ hw₁ hw₂ hT) y z h
  rcases hj (pointsToScheme B S hS _ (pointsMap B S hS _ (pullback.fst _ _) c)) with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨b, rfl⟩ := surjective_pointsToScheme B S hS T' a
    rw [← pointsToScheme_pointsMap_yoneda] at ha
    obtain ⟨e, rfl, -⟩ := exists_points_of_isPullback B S hS hd c b
      (injective_pointsToScheme B S hS _ ha).symm
    exact Or.inl (by rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, hdw, hd₂])
  · obtain ⟨b, rfl⟩ := surjective_pointsToScheme B S hS A a
    rw [← pointsToScheme_pointsMap_yoneda] at ha
    obtain ⟨u, -, rfl⟩ := exists_points_of_isPullback B S hS hm b c
      (injective_pointsToScheme B S hS _ ha)
    exact Or.inr ⟨u, by rw [← pointsMap_comp_apply, hmw], by rw [← pointsMap_comp_apply, hm₂]⟩

/-- Let `C` be a set of points of `P = T' ×_T X`, and let `j : A ⟶ T' ×_T T'` cover the complement
of the diagonal. The points of `P` over the image of `C` in `X` are those of `C` and those that come
from points over `C` of the base change of `P` to `A`. -/
private theorem preimage_image_pointsMap_eq_union {T' T A : BigFppfOver B S hS} {t : T' ⟶ T}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ yoneda.obj T} {j : A ⟶ pullback t t}
    (hj : ∀ z, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (pullback.diagonal t)) ∨
      z ∈ Set.range ((BigFppfOver.toScheme B S hS).map j))
    {v : pullback (yoneda.map (j ≫ pullback.fst t t)) (pullback.fst (yoneda.map t) f) ⟶
      pullback (yoneda.map t) f}
    (h₁ : v ≫ pullback.fst _ f = pullback.fst _ _ ≫ yoneda.map (j ≫ pullback.snd t t))
    (h₂ : v ≫ pullback.snd _ f = pullback.snd _ _ ≫ pullback.snd _ f)
    (C : Set (points B S hS (pullback (yoneda.map t) f))) :
    pointsMap B S hS _ (pullback.snd _ f) ⁻¹' (pointsMap B S hS _ (pullback.snd _ f) '' C) =
      C ∪ pointsMap B S hS _ (pullback.snd _ _) '' (pointsMap B S hS _ v ⁻¹' C) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    obtain rfl | ⟨u, rfl, rfl⟩ := eq_or_exists_pointsMap_eq_of_offDiagonal hj h₁ h₂ y z hyz
    · exact Or.inl hy
    · exact Or.inr ⟨u, hy, rfl⟩
  · rintro (hz | ⟨u, hu, rfl⟩)
    · exact ⟨z, hz, rfl⟩
    · exact ⟨_, hu, by rw [← pointsMap_comp_apply, h₂, pointsMap_comp_apply]⟩

/-! ### Descent to the image -/

/-- Let `f = g ≫ w` with an open immersion `w` of schemes. If `f` is separated and locally
quasi-finite, then so is `g`. -/
private theorem isSeparated_and_isLocallyQuasiFinite_of_comp_yoneda_map {W T : BigFppfOver B S hS}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ yoneda.obj W) {w : W ⟶ T}
    (hw : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map w))
    (hs : IsSeparated B S hS (g ≫ yoneda.map w))
    (hq : IsLocallyQuasiFinite B S hS (g ≫ yoneda.map w)) :
    IsSeparated B S hS g ∧ IsLocallyQuasiFinite B S hS g := by
  have _ : Mono w := inverseImage_isOpenImmersion_le_monomorphisms w hw
  have hE : Etale ((BigFppfOver.toScheme B S hS).map w) := inferInstance
  exact ⟨isSeparated_of_comp_mono g (yoneda.map w) inferInstance hs,
    holdsOnEveryEtaleChart_of_comp_etale g (yoneda.map w)
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ w).2 hE) hq⟩

/-- Let `t : T' ⟶ T` be étale, let `X ⟶ T` be separated and locally quasi-finite, and let `V` be an
open subspace of `T' ×_T X` with image `U` in `X`. If `T' ×_T U` is representable, then so is `U`.
-/
theorem isRepresentable_image_of_isRepresentable_pullback_image
    {T' T : BigFppfOver B S hS} {t : T' ⟶ T}
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {f : X ⟶ yoneda.obj T} (hsep : IsSeparated B S hS f)
    (hlqf : IsLocallyQuasiFinite B S hS f)
    (V : Subfunctor (pullback (yoneda.map t) f)) (hV : IsOpenSubspace B S hS V)
    (hrep : (pullback ((openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).ι ≫ f) (yoneda.map t)).IsRepresentable) :
    (openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor
        (V.ι ≫ pullback.snd (yoneda.map t) f)))).toFunctor.IsRepresentable := by
  obtain ⟨W, q, w, hqw, hwoi, hwrange, hqsurj, hqet, hwfac⟩ :=
    exists_openImage_surjective_etale t ht
  set U := openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS V.toFunctor
    (V.ι ≫ pullback.snd (yoneda.map t) f))) with hUdef
  have hUopen : IsOpenSubspace B S hS U :=
    isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale
      (isAlgebraicSpace_pullback B S hS (yoneda.map t) f (isAlgebraicSpace_yoneda B S hS T') hX
        (isAlgebraicSpace_yoneda B S hS T)) hX (isEtale_pullback_snd_yoneda_map ht f) hV
  have hmw : Mono w := inverseImage_isOpenImmersion_le_monomorphisms w hwoi
  obtain ⟨g, hg⟩ := exists_lift_yoneda_of_forall_exists_factor (f := U.ι ≫ f) hmw fun a x ↦
    hwfac (f.app a x.1) (range_map_app_subset_range_map_of_mem_image f V a x)
  obtain ⟨hsepg, hlqfg⟩ := isSeparated_and_isLocallyQuasiFinite_of_comp_yoneda_map g hwoi
    (hg.symm ▸ isSeparated_comp B S hS U.ι f (isSeparated_of_mono B S hS U.ι inferInstance) hsep)
    (hg.symm ▸ holdsOnEveryEtaleChart_etale_comp B S hS U.ι f
      (presheaf_etale_of_isOpenImmersion B S hS hUopen.2) hlqf)
  have sq : IsPullback (pullback.fst g (yoneda.map q)) (pullback.snd g (yoneda.map q))
      (g ≫ yoneda.map w) (yoneda.map q ≫ yoneda.map w) :=
    IsPullback.of_isLimit (pullbackIsPullbackOfCompMono g (yoneda.map q) (yoneda.map w))
  rw [hg, ← Functor.map_comp, hqw] at sq
  have hrep' : (pullback g (yoneda.map q)).IsRepresentable :=
    isRepresentable_of_isPullback_of_isPullback (IsPullback.of_hasPullback (U.ι ≫ f)
      (yoneda.map t)) sq hrep
  exact isRepresentable_of_isRepresentable_pullback_of_surjectiveEtaleChart hUopen.1 g
    hsepg hlqfg hqsurj hqet hrep'

/-! ### The induction -/

/-- An open subspace `K` whose points are those of the subsheaves `V` and `U` is the subsheaf
generated by `V` and `U`. -/
private theorem eq_sheafify_sup_of_range_pointsMap_ι_eq {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {K V U : Subfunctor F} (hK : IsOpenSubspace B S hS K)
    (hVU : IsOpenSubspace B S hS ((V ⊔ U).sheafify (BigFppfOver.topology B S hS)))
    (h : Set.range (pointsMap B S hS _ K.ι) =
      Set.range (pointsMap B S hS _ V.ι) ∪ Set.range (pointsMap B S hS _ U.ι)) :
    K = (V ⊔ U).sheafify (BigFppfOver.topology B S hS) := by
  have hmono {G H : Subfunctor F} (hGH : G ≤ H) :
      Set.range (pointsMap B S hS _ G.ι) ⊆ Set.range (pointsMap B S hS _ H.ι) := by
    rw [← Subfunctor.homOfLe_ι hGH, pointsMap_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  refine le_antisymm (le_of_range_pointsMap_ι_subset B S hS hVU ?_)
    (Subfunctor.sheafify_le (V ⊔ U) K (sup_le ?_ ?_)
      ((isSheaf_iff_isSheaf_of_type _ _).1 hF.isSheaf)
      ((isSheaf_iff_isSheaf_of_type _ _).1 hK.1.isSheaf))
  · exact h.le.trans (Set.union_subset (hmono (le_sup_left.trans ((V ⊔ U).le_sheafify _)))
      (hmono (le_sup_right.trans ((V ⊔ U).le_sheafify _))))
  · exact le_of_range_pointsMap_ι_subset B S hS hK (Set.subset_union_left.trans h.ge)
  · exact le_of_range_pointsMap_ι_subset B S hS hK (Set.subset_union_right.trans h.ge)

/-- The inverse image of the image of `V` in `X` is representable if the image in `P = T' ×_T X` of
the inverse image of `V` over the complement of the diagonal is. -/
private theorem isRepresentable_pullback_image_of_offDiagonal {T' T A : BigFppfOver B S hS}
    (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T')) {t : T' ⟶ T}
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {f : X ⟶ yoneda.obj T} {j : A ⟶ pullback t t}
    (hj : ∀ z, z ∈ Set.range ((BigFppfOver.toScheme B S hS).map (pullback.diagonal t)) ∨
      z ∈ Set.range ((BigFppfOver.toScheme B S hS).map j))
    {v : pullback (yoneda.map (j ≫ pullback.fst t t)) (pullback.fst (yoneda.map t) f) ⟶
      pullback (yoneda.map t) f}
    (h₁ : v ≫ pullback.fst _ f = pullback.fst _ _ ≫ yoneda.map (j ≫ pullback.snd t t))
    (h₂ : v ≫ pullback.snd _ f = pullback.snd _ _ ≫ pullback.snd _ f)
    (V : Subfunctor (pullback (yoneda.map t) f)) (hV : IsOpenSubspace B S hS V)
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f))
    (hU : IsOpenSubspace B S hS (openSubspaceOfPoints B S hS _
      (Set.range (pointsMap B S hS _ ((V.preimage v).ι ≫ pullback.snd _ _)))))
    (hUrep : (openSubspaceOfPoints B S hS _ (Set.range (pointsMap B S hS _
      ((V.preimage v).ι ≫ pullback.snd _ _)))).toFunctor.IsRepresentable) :
    (pullback ((openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor
        (V.ι ≫ pullback.snd (yoneda.map t) f)))).ι ≫ f) (yoneda.map t)).IsRepresentable := by
  have hP := isAlgebraicSpace_pullback B S hS (yoneda.map t) f
    (isAlgebraicSpace_yoneda B S hS T') hX (isAlgebraicSpace_yoneda B S hS T)
  have hVrep := (isRepresentable_of_isQuasiAffineHom_openSubspace hT' t f V hVqa).1
  set U := openSubspaceOfPoints B S hS X
    (Set.range (pointsMap B S hS V.toFunctor (V.ι ≫ pullback.snd (yoneda.map t) f))) with hUdef
  have hK := Subfunctor.isPullback_lift U (pullback.snd (yoneda.map t) f)
    (U.preimage (pullback.snd (yoneda.map t) f)) fun _ _ ↦ Iff.rfl
  have hKopen := isOpenSubspace_of_isPullback hK hX hP
    (isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale hP hX
      (isEtale_pullback_snd_yoneda_map ht f) hV)
  have hKeq := eq_sheafify_sup_of_range_pointsMap_ι_eq hP hKopen
    (isOpenSubspace_sheafify_sup hP.isSheaf hV.2 hU.2 hVrep hUrep) (by
      rw [← preimage_range_pointsMap_of_isPullback B S hS hK, hUdef,
        range_pointsMap_ι_openSubspaceOfPoints, range_pointsMap_ι_openSubspaceOfPoints,
        pointsMap_comp, Set.range_comp, preimage_image_pointsMap_eq_union hj h₁ h₂,
        pointsMap_comp, Set.range_comp,
        preimage_range_pointsMap_of_isPullback B S hS
          (Subfunctor.isPullback_lift V v (V.preimage v) fun _ _ ↦ Iff.rfl)])
  refine isRepresentable_pullback_ι_comp_of_isRepresentable t f U
    (isRepresentable_of_isPullback_of_isPullback hK (IsPullback.of_hasPullback U.ι _) ?_)
  rw [hKeq]
  exact isRepresentable_sheafify_sup hP.isSheaf hV.2 hU.2 hVrep hUrep

/-- Let `t : T' ⟶ T` be an étale morphism of affine schemes whose fibres have degree at most `n +
1`, let `X ⟶ T` be separated and locally quasi-finite, and let `V` be an open subspace of `T' ×_T X`
that is quasi-affine over `T'`, with image `U` in `X`. Then `T' ×_T U` is representable. -/
private theorem isRepresentable_pullback_image_of_boundsFiberDegrees :
    ∀ (n : ℕ) {T' T : BigFppfOver B S hS},
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj T') →
      ∀ {t : T' ⟶ T}, Etale ((BigFppfOver.toScheme B S hS).map t) →
      BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map t) ((n + 1 : ℕ) : ℤ) →
      ∀ {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS X →
      ∀ {f : X ⟶ yoneda.obj T}, IsSeparated B S hS f → IsLocallyQuasiFinite B S hS f →
      ∀ V : Subfunctor (pullback (yoneda.map t) f), IsOpenSubspace B S hS V →
      IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f) →
      (pullback ((openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).ι ≫ f) (yoneda.map t)).IsRepresentable := by
  intro n
  induction n with
  | zero =>
    intro T' T _ hT' t ht hd X _ f _ _ V hV hVqa
    exact isRepresentable_pullback_image_of_boundsFiberDegrees_one hT' ht (mod_cast hd) f V hV hVqa
  | succ n ih =>
    intro T' T hT hT' t ht hdeg X hX f hsep hlqf V hV hVqa
    obtain ⟨A, j, hA, hqE, hqD, hj⟩ := exists_bigFppfOver_offDiagonal t hT hT' ht (n + 1) hdeg
    obtain ⟨v, h₁, h₂, hv⟩ := exists_pullback_comparison (f := f)
      (a := yoneda.map (j ≫ pullback.fst t t)) (b := yoneda.map (j ≫ pullback.snd t t))
      (by rw [← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, Category.assoc,
        pullback.condition])
    have hY {U : BigFppfOver B S hS} := isAlgebraicSpace_yoneda B S hS U
    have hP := isAlgebraicSpace_pullback B S hS (yoneda.map t) f hY hX hY
    have hQ := isAlgebraicSpace_pullback B S hS (yoneda.map (j ≫ pullback.fst t t))
      (pullback.fst (yoneda.map t) f) hY hP hY
    have hs : IsSeparated B S hS (pullback.fst (yoneda.map t) f) := by
      rw [← pullbackSymmetry_hom_comp_snd]
      exact isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS _)
        (isSeparated_pullback B S hS _ (yoneda.map t) hsep)
    have hq : IsLocallyQuasiFinite B S hS (pullback.fst (yoneda.map t) f) :=
      IsLocallyQuasiFinite.of_isPullback B S hS (IsPullback.of_hasPullback _ f) hX hY hlqf
    have hW := Subfunctor.isPullback_lift V v (V.preimage v) fun _ _ ↦ Iff.rfl
    have hWopen := isOpenSubspace_of_isPullback hW hP hQ hV
    exact isRepresentable_pullback_image_of_offDiagonal hT' ht hX hj h₁ h₂ V hV hVqa
      (isOpenSubspace_openSubspaceOfPoints_range_comp_of_isEtale hQ hP
        (isEtale_pullback_snd_yoneda_map hqE _) hWopen)
      (isRepresentable_image_of_isRepresentable_pullback_image hqE hP hs hq _ hWopen
        (ih hT' hA hqE hqD hP hs hq _ hWopen
          (IsQuasiAffineHom.of_isPullback (hW.paste_vert hv) hVqa)))

/-! ### Representability of the image -/

/-- Let `t : T' ⟶ T` be an étale morphism of affine schemes, let `X ⟶ T` be separated and locally
quasi-finite, and let `V` be an open subspace of `T' ×_T X` that is quasi-affine over `T'`. The
image of `V` in `X` is representable. -/
theorem isRepresentable_image_of_isQuasiAffineHom
    {T' T : BigFppfOver B S hS}
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    {t : T' ⟶ T} (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {f : X ⟶ yoneda.obj T} (hsep : IsSeparated B S hS f)
    (hlqf : IsLocallyQuasiFinite B S hS f)
    (V : Subfunctor (pullback (yoneda.map t) f)) (hV : IsOpenSubspace B S hS V)
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f)) :
    (openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS V.toFunctor
        (V.ι ≫ pullback.snd (yoneda.map t) f)))).toFunctor.IsRepresentable := by
  have := hT
  have := hT'
  have := ht
  have hcs : CompactSpace ((BigFppfOver.toScheme B S hS).obj T' : Scheme.{u}) := inferInstance
  have hlft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map t) := inferInstance
  have hlqfs : LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map t) := inferInstance
  obtain ⟨m, hm⟩ :=
    hasUniversallyBoundedFibers_of_locallyQuasiFinite ((BigFppfOver.toScheme B S hS).map t)
  obtain ⟨n, hnm⟩ : ∃ n : ℕ, m ≤ ((n + 1 : ℕ) : ℤ) := ⟨m.toNat, by push_cast; lia⟩
  have hdeg : BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map t) ((n + 1 : ℕ) : ℤ) := by
    intro y
    obtain ⟨r, hr, hrk⟩ := hm y
    exact ⟨r, hr.trans hnm, hrk⟩
  exact isRepresentable_image_of_isRepresentable_pullback_image ht hX hsep hlqf V hV
    (isRepresentable_pullback_image_of_boundsFiberDegrees n hT hT' ht hdeg hX hsep hlqf
      V hV hVqa)

/-- Let `t : T' ⟶ T` be an étale morphism of affine schemes, let `X ⟶ T` be separated and locally
quasi-finite, and let `V` be an open subspace of `T' ×_T X` that is quasi-affine over `T'`. The
image of `V` in `X` is a quasi-compact open subspace and representable. -/
@[stacks 03XW]
theorem isOpenSubspace_isQuasiCompactSpace_isRepresentable_image
    {T' T : BigFppfOver B S hS}
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (hT' : IsAffine ((BigFppfOver.toScheme B S hS).obj T'))
    {t : T' ⟶ T} (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {f : X ⟶ yoneda.obj T} (hsep : IsSeparated B S hS f)
    (hlqf : IsLocallyQuasiFinite B S hS f)
    (V : Subfunctor (pullback (yoneda.map t) f)) (hV : IsOpenSubspace B S hS V)
    (hVqa : IsQuasiAffineHom B S hS (V.ι ≫ pullback.fst (yoneda.map t) f)) :
    IsOpenSubspace B S hS (openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))) ∧
      IsQuasiCompactSpace B S hS (openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).toFunctor ∧
      (openSubspaceOfPoints B S hS X
        (Set.range (pointsMap B S hS V.toFunctor
          (V.ι ≫ pullback.snd (yoneda.map t) f)))).toFunctor.IsRepresentable :=
  ⟨(isOpenSubspace_isQuasiCompactSpace_image_of_isQuasiAffineHom hT' ht hX f V hV hVqa).1,
    (isOpenSubspace_isQuasiCompactSpace_image_of_isQuasiAffineHom hT' ht hX f V hV hVqa).2,
    isRepresentable_image_of_isQuasiAffineHom hT hT' ht hX hsep hlqf V hV hVqa⟩

end AlgebraicGeometry.Space

end

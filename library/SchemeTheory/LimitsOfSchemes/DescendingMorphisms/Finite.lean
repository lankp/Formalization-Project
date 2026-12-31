/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Affine

/-!
# Finite morphisms descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of quasi-compact and quasi-separated schemes with
affine transition morphisms. If a morphism over one stage is locally of finite type and becomes
finite after base change to the limit, then it is already finite after base change to some later
stage.

## Main results

* `AlgebraicGeometry.exists_isFinite_baseChange_of_isLimit` descends finiteness of a morphism from
  the inverse limit to a finite stage.

## References

* [Stacks Project, Tag 01ZO](https://stacks.math.columbia.edu/tag/01ZO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry

/-! ### Finiteness as an affine-target property -/

/-- A morphism of schemes is finite exactly when it is affine and, over every affine open of the
target, the induced map of sections is a finite ring map. -/
private lemma hasAffineProperty_isFinite :
    HasAffineProperty (@IsFinite) (affineAnd RingHom.Finite) :=
  (HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan).mpr
    (fun f ↦ by simp [isFinite_iff])

/-- Finiteness of a morphism of schemes is local at the target. -/
@[ega "II 6.3.10"]
lemma isZariskiLocalAtTarget_isFinite :
    IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hasAffineProperty_isFinite

/-- A morphism with affine target is finite exactly when its source is affine and its map of global
sections is finite. -/
private lemma isFinite_iff_finite_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] :
    IsFinite f ↔ IsAffine X ∧ RingHom.Finite f.appTop.hom :=
  have := hasAffineProperty_isFinite
  HasAffineProperty.iff_of_isAffine (P := (@IsFinite : MorphismProperty Scheme.{u}))

/-- A morphism of affine schemes whose map of global sections is finite is finite. -/
private lemma isFinite_of_finite_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine X] [IsAffine Y]
    (hf : RingHom.Finite f.appTop.hom) : IsFinite f :=
  (isFinite_iff_finite_appTop f).mpr ⟨inferInstance, hf⟩

/-! ### Finiteness in a directed colimit of rings -/

/-- A diagram of rings over a directed preorder, together with a compatible family of maps to a ring
whose elements all come from a stage and whose vanishing is detected at a later stage, is a directed
colimit. -/
private lemma isDirectedColimit_of_maps {α : Type u} [PartialOrder α] [IsDirected α (· ≤ ·)]
    [Nonempty α] (F : α ⥤ CommRingCat.{u}) (R : CommRingCat.{u}) (p : ∀ a, F.obj a ⟶ R)
    (hp : ∀ {a b : α} (h : a ≤ b), F.map (homOfLE h) ≫ p b = p a)
    (hsurj : ∀ z : R, ∃ (a : α) (x : F.obj a), (p a).hom x = z)
    (hzero : ∀ (a : α) (x : F.obj a), (p a).hom x = 0 →
      ∃ (b : α) (h : a ≤ b), (F.map (homOfLE h)).hom x = 0) :
    IsDirectedColimit (R := ℤ) (fun a ↦ (F.obj a : Type u))
      (fun _ _ h ↦ (F.map (homOfLE h)).hom.toIntAlgHom) (R : Type u)
      (fun a ↦ (p a).hom.toIntAlgHom) := by
  refine ⟨?_, ?_, ?_, hsurj, hzero⟩
  · intro i j k hij hjk x
    change (F.map (homOfLE hjk)).hom ((F.map (homOfLE hij)).hom x) = (F.map (homOfLE _)).hom x
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, homOfLE_comp]
  · intro a x
    change (F.map (homOfLE le_rfl)).hom x = x
    simp
  · intro i j hij x
    change (p j).hom ((F.map (homOfLE hij)).hom x) = (p i).hom x
    rw [← ConcreteCategory.comp_apply, hp hij]

/-- Finiteness descends along a filtered colimit of diagrams of rings: a morphism of diagrams of
rings over a directed preorder whose colimit map is finite, whose stage maps are of finite type, and
which has a finite generating family at one stage whose images generate at every later stage, is
finite at some stage. -/
private lemma exists_finite_app_of_maps {α : Type u} [PartialOrder α] [IsDirected α (· ≤ ·)]
    [Nonempty α] (F G : α ⥤ CommRingCat.{u}) (η : F ⟶ G) (RF RG : CommRingCat.{u})
    (pF : ∀ a, F.obj a ⟶ RF) (pG : ∀ a, G.obj a ⟶ RG) (φ : RF ⟶ RG)
    (hpF : ∀ {a b : α} (h : a ≤ b), F.map (homOfLE h) ≫ pF b = pF a)
    (hpG : ∀ {a b : α} (h : a ≤ b), G.map (homOfLE h) ≫ pG b = pG a)
    (hsurjF : ∀ z : RF, ∃ (a : α) (x : F.obj a), (pF a).hom x = z)
    (hzeroF : ∀ (a : α) (x : F.obj a), (pF a).hom x = 0 →
      ∃ (b : α) (h : a ≤ b), (F.map (homOfLE h)).hom x = 0)
    (hsurjG : ∀ z : RG, ∃ (a : α) (x : G.obj a), (pG a).hom x = z)
    (hzeroG : ∀ (a : α) (x : G.obj a), (pG a).hom x = 0 →
      ∃ (b : α) (h : a ≤ b), (G.map (homOfLE h)).hom x = 0)
    (hcompat : ∀ a, η.app a ≫ pG a = pF a ≫ φ)
    (hφ : φ.hom.Finite) (hft : ∀ a, (η.app a).hom.FiniteType)
    (a₀ : α) (gen : Finset (G.obj a₀))
    (hgen : ∀ (a : α) (h : a₀ ≤ a),
      letI := (η.app a).hom.toAlgebra
      Algebra.adjoin (F.obj a) ((G.map (homOfLE h)).hom '' (gen : Set (G.obj a₀))) = ⊤) :
    ∃ a, (η.app a).hom.Finite :=
  DCAG.DirectLimit.FiniteDescent.finite_descend_of_colimit
    (isDirectedColimit_of_maps F RF pF hpF hsurjF hzeroF)
    (isDirectedColimit_of_maps G RG pG hpG hsurjG hzeroG)
    (fun a ↦ (η.app a).hom.toIntAlgHom) φ.hom.toIntAlgHom
    (by
      intro i j hij x
      change (η.app j).hom ((F.map (homOfLE hij)).hom x) =
        (G.map (homOfLE hij)).hom ((η.app i).hom x)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, η.naturality])
    (by
      intro a x
      change φ.hom ((pF a).hom x) = (pG a).hom ((η.app a).hom x)
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hcompat a])
    hft hφ a₀ gen hgen

/-- Finiteness descends along filtered colimits of rings: a morphism of diagrams of rings over a
directed preorder whose colimit map is finite, whose stage maps are of finite type, and whose
naturality squares are pushouts, is finite at some stage. -/
private lemma exists_finite_app_of_isColimit {α : Type u} [PartialOrder α] [IsDirected α (· ≤ ·)]
    [Nonempty α] (F G : α ⥤ CommRingCat.{u}) (η : F ⟶ G) (rF : Cocone F) (rG : Cocone G)
    (hrF : IsColimit rF) (hrG : IsColimit rG) (φ : rF.pt ⟶ rG.pt)
    (hcompat : ∀ a, η.app a ≫ rG.ι.app a = rF.ι.app a ≫ φ)
    (hφ : φ.hom.Finite) (hft : ∀ a, (η.app a).hom.FiniteType)
    (hpush : ∀ (a b : α) (h : a ≤ b),
      IsPushout (F.map (homOfLE h)) (η.app a) (η.app b) (G.map (homOfLE h))) :
    ∃ a, (η.app a).hom.Finite := by
  obtain ⟨a₀⟩ : Nonempty α := inferInstance
  let : Algebra (F.obj a₀) (G.obj a₀) := (η.app a₀).hom.toAlgebra
  have hFT : Algebra.FiniteType (F.obj a₀) (G.obj a₀) := hft a₀
  obtain ⟨gen, hgen₀⟩ := hFT.out
  have hgen : ∀ (a : α) (h : a₀ ≤ a),
      let := (η.app a).hom.toAlgebra
      Algebra.adjoin (F.obj a) ((G.map (homOfLE h)).hom '' (gen : Set (G.obj a₀))) = ⊤ :=
    fun a h ↦ adjoin_image_eq_top_of_isPushout (hpush a₀ a h).flip gen hgen₀
  exact exists_finite_app_of_maps F G η rF.pt rG.pt (fun a ↦ rF.ι.app a)
    (fun a ↦ rG.ι.app a) φ (fun h ↦ rF.w (homOfLE h)) (fun h ↦ rG.w (homOfLE h))
    (ring_colimit_surjective F rF hrF) (ring_colimit_eventually_zero F rF hrF)
    (ring_colimit_surjective G rG hrG) (ring_colimit_eventually_zero G rG hrG)
    hcompat hφ hft a₀ gen hgen

/-! ### The affine case -/

/-- A morphism of affine schemes over a stage which is locally of finite type and becomes finite
over the limit is finite at some later stage. -/
private lemma exists_isFinite_affine_baseChange {I : Type v} [Category.{w} I]
    [IsCofiltered I] [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    (i₀ : I) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (X Y : Over (D.obj i₀)) [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y)
    [LocallyOfFiniteType f.left]
    [IsFinite ((Over.pullback (c.π.app i₀)).map f).left] :
    ∃ (i : I) (g : i ⟶ i₀), IsFinite ((Over.pullback (D.map g)).map f).left := by
  obtain ⟨α, _, _, _, e, he⟩ := exists_directed_cofinal_over (I := I) i₀
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsAffineHom (c.π.app i₀) := EventualLimit.isAffineHom_π_app D c hc i₀
  obtain ⟨hX⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i₀ X e
  obtain ⟨hY⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i₀ Y e
  have hlim : IsFinite (baseChangeMap (c.π.app i₀) X Y f) :=
    (baseChangeMap_prop_iff @IsFinite (c.π.app i₀) X Y f).2 inferInstance
  obtain ⟨a, ha⟩ := exists_finite_app_of_isColimit _ _
    (Functor.whiskerLeft e
      (Functor.whiskerRight (NatTrans.op (baseChangeDiagramMap D i₀ f)) Scheme.Γ)) _ _ hY hX
    (baseChangeMap (c.π.app i₀) X Y f).appTop
    (fun a ↦ congrArg (fun q : (baseChangeCone D c i₀ X).pt ⟶
        (baseChangeDiagram D i₀ Y).obj (e.obj a).unop ↦ q.appTop)
      (baseChangeCone_π_isPullback D i₀ f c (e.obj a).unop).w)
    ((isFinite_iff_finite_appTop _).1 hlim).2
    (fun a ↦ finiteType_appTop_baseChangeMap (D.map (e.obj a).unop.hom) f)
    (fun a b h ↦ isPushout_sections_baseChangeDiagramMap D i₀ f (e.map (homOfLE h)))
  exact ⟨_, (e.obj a).unop.hom, (baseChangeMap_prop_iff @IsFinite _ X Y f).1
    (isFinite_of_finite_appTop _ ha)⟩

/-! ### Descending finiteness -/

/-- If a morphism over a stage of a cofiltered inverse system is locally of finite type and its base
change to the limit is finite, then its base change to some later stage is finite. -/
@[stacks 01ZO]
theorem exists_isFinite_baseChange_of_isLimit
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u})
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [IsFinite ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (hi : i ⟶ i₀), IsFinite ((Over.pullback (D.map hi)).map f₀).left := by
  have := isZariskiLocalAtTarget_isFinite.{u}
  exact exists_prop_overPullback_of_le_isAffineHom @IsFinite @LocallyOfFiniteType
    (fun _ _ _ _ ↦ inferInstance) D c hc
    (fun i X Y f _ _ _ _ ↦ exists_isFinite_affine_baseChange D c hc i X Y f) i₀ X₀ Y₀ f₀
    inferInstance inferInstance

end AlgebraicGeometry

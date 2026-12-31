/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Coproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Coproducts in the big fppf site

Let `V` be the coproduct of a family of objects `U i` of the big fppf site over a scheme `S`. Then
the `U i` are pairwise disjoint open subschemes of `V` which cover `V`.

## Main results

* `AlgebraicGeometry.isOpenImmersion_toScheme_map_cofan`: each `U i ⟶ V` is an open immersion.
* `AlgebraicGeometry.ne_toScheme_map_cofan`: the images are pairwise disjoint.
* `AlgebraicGeometry.iUnion_range_toScheme_map_cofan`: the images cover `V`.
* `AlgebraicGeometry.exists_restrict_bigFppfOver`: an open subscheme of an object of the site is an
  object of the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v

namespace AlgebraicGeometry

variable {κ : Cardinal.{u}}

/-- Schemes of size below a cutoff are closed under at most countable coproducts. -/
lemma schemeSizeBelow_isClosedUnderColimitsOfShape_discrete (hκ : ℵ₀ < κ)
    (hcof : ℵ₀ < κ.ord.cof) {ι : Type u} (hι : #ι ≤ ℵ₀) :
    (schemeSizeBelow κ).IsClosedUnderColimitsOfShape (Discrete ι) := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  intro X hX
  rcases hX with ⟨F, hF⟩
  change (colimit F).size < κ
  rw [Scheme.size_congr (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := F)))]
  exact Scheme.size_sigmaObj_lt hκ hcof hι _ fun i ↦ hF ⟨i⟩

/-- The objects of a big fppf site are closed under binary coproducts. -/
instance schemeSizeBelow_isClosedUnderColimitsOfShape_walkingPair (B : BigFppfSite.{u}) :
    (schemeSizeBelow B.cutoff).IsClosedUnderColimitsOfShape (Discrete WalkingPair) :=
  haveI := schemeSizeBelow_isClosedUnderColimitsOfShape_discrete
    B.aleph0_lt_cutoff B.aleph0_lt_cutoff_cof
    (ι := ULift.{u} WalkingPair) (by simp)
  ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
    (Discrete.equivalence Equiv.ulift)

/-- The objects of a big fppf site are closed under the empty coproduct, that is, they
contain an initial object. -/
instance schemeSizeBelow_isClosedUnderColimitsOfShape_pempty (B : BigFppfSite.{u}) :
    (schemeSizeBelow B.cutoff).IsClosedUnderColimitsOfShape (Discrete PEmpty.{1}) :=
  haveI := schemeSizeBelow_isClosedUnderColimitsOfShape_discrete
    B.aleph0_lt_cutoff B.aleph0_lt_cutoff_cof
    (ι := ULift.{u} PEmpty.{1}) (by simp)
  ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
    (Discrete.equivalence Equiv.ulift)

/-! ### Binary coproducts of schemes as clopen decompositions -/

/-- A binary coproduct cocone of schemes is, up to isomorphism, the standard one. -/
lemma exists_iso_of_isColimit_binaryCofan {X Y P : Scheme.{u}} {f : X ⟶ P} {g : Y ⟶ P}
    (hc : IsColimit (BinaryCofan.mk f g)) :
    ∃ e : (X ⨿ Y : Scheme.{u}) ≅ P,
      Limits.coprod.inl ≫ e.hom = f ∧ Limits.coprod.inr ≫ e.hom = g :=
  ⟨(coprodIsCoprod X Y).coconePointUniqueUpToIso hc,
    (coprodIsCoprod X Y).comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩,
    (coprodIsCoprod X Y).comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩⟩

/-- In any binary coproduct cocone of schemes the left injection is an open immersion. -/
lemma isOpenImmersion_left_of_isColimit_binaryCofan {X Y P : Scheme.{u}} {f : X ⟶ P} {g : Y ⟶ P}
    (hc : IsColimit (BinaryCofan.mk f g)) : IsOpenImmersion f := by
  obtain ⟨e, hl, -⟩ := exists_iso_of_isColimit_binaryCofan hc
  exact hl ▸ inferInstance

/-- The two injections of a binary coproduct cocone of schemes never take the same value. -/
lemma ne_of_isColimit_binaryCofan {X Y P : Scheme.{u}} {f : X ⟶ P} {g : Y ⟶ P}
    (hc : IsColimit (BinaryCofan.mk f g)) (a : X) (b : Y) : f a ≠ g b := by
  obtain ⟨e, hl, hr⟩ := exists_iso_of_isColimit_binaryCofan hc
  intro h
  rw [← hl, ← hr, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  exact inl_ne_inr X Y a b (e.hom.homeomorph.injective h)

section Over

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big fppf site over `S` has a final object. -/
instance hasTerminal_bigFppfOver : HasTerminal (BigFppfOver B S hS) :=
  Over.mkIdTerminal.hasTerminal

end Over

/-! ### Open subobjects of the big fppf site -/

section Restrict

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An open subscheme of an object of the big fppf site over `S` is again an object of that
site, and its inclusion is a morphism of the site. Any morphism of the site into `X` whose image
lies in the open subscheme factors through the inclusion. -/
lemma exists_restrict_bigFppfOver (X : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj X).Opens) :
    ∃ (Y : BigFppfOver B S hS) (f : Y ⟶ X),
      IsOpenImmersion ((BigFppfOver.toScheme B S hS).map f) ∧
        Set.range ((BigFppfOver.toScheme B S hS).map f) = (W : Set _) ∧
        ∀ {X' : BigFppfOver B S hS} (g : X' ⟶ X),
          Set.range ((BigFppfOver.toScheme B S hS).map g) ⊆ (W : Set _) →
            ∃ h : X' ⟶ Y, h ≫ f = g := by
  refine ⟨Over.mk (show (⟨W.toScheme,
      Scheme.size_lt_of_isOpenImmersion W.ι X.left.property⟩ : B.Schemes) ⟶ B.obj hS from
      ObjectProperty.homMk W.ι ≫ X.hom), Over.homMk (ObjectProperty.homMk W.ι) rfl, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion W.ι)
  · exact W.range_ι
  · intro X' g hg
    have hr : Set.range ((BigFppfOver.toScheme B S hS).map g) ⊆ Set.range W.ι := by
      rwa [W.range_ι]
    refine ⟨Over.homMk (ObjectProperty.homMk
      (IsOpenImmersion.lift W.ι ((BigFppfOver.toScheme B S hS).map g) hr)) ?_, ?_⟩
    · refine B.inclusion.map_injective ?_
      have hw := congrArg B.inclusion.map (Over.w g)
      simp only [Functor.map_comp] at hw ⊢
      change (IsOpenImmersion.lift W.ι ((BigFppfOver.toScheme B S hS).map g) hr ≫ W.ι) ≫
        B.inclusion.map X.hom = B.inclusion.map X'.hom
      rw [IsOpenImmersion.lift_fac]
      exact hw
    · refine (BigFppfOver.toScheme B S hS).map_injective ?_
      rw [Functor.map_comp]
      change IsOpenImmersion.lift W.ι ((BigFppfOver.toScheme B S hS).map g) hr ≫ W.ι = _
      exact IsOpenImmersion.lift_fac _ _ hr

end Restrict

/-! ### A coproduct in the big fppf site is a disjoint open cover -/

section Colimit

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type v} {U : I → BigFppfOver B S hS} {V : BigFppfOver B S hS}
  {j : ∀ i, U i ⟶ V}

/-- The image in schemes of a binary coproduct of the big fppf site over `S` is a binary
coproduct of schemes. -/
noncomputable def isColimitBinaryCofanToSchemeMap (X Y : BigFppfOver B S hS) :
    IsColimit (BinaryCofan.mk
      ((BigFppfOver.toScheme B S hS).map (Limits.coprod.inl : X ⟶ X ⨿ Y))
      ((BigFppfOver.toScheme B S hS).map (Limits.coprod.inr : Y ⟶ X ⨿ Y))) :=
  isColimitOfHasBinaryCoproductOfPreservesColimit _ X Y

section Split

variable [DecidableEq I]

/-- For a coproduct `V` of the family `U` and an index `i₀`, the morphism `V ⟶ U i₀ ⨿ V` which is
the first inclusion on `U i₀` and `U i ⟶ V` followed by the second inclusion for `i ≠ i₀`. -/
private noncomputable def split (hV : IsColimit (Cofan.mk V j)) (i₀ : I) : V ⟶ U i₀ ⨿ V :=
  Cofan.IsColimit.desc hV fun i ↦
    if h : i = i₀ then eqToHom (congrArg U h) ≫ coprod.inl else j i ≫ coprod.inr

private lemma comp_split_self (hV : IsColimit (Cofan.mk V j)) (i₀ : I) :
    j i₀ ≫ split hV i₀ = coprod.inl :=
  (Cofan.IsColimit.fac hV _ i₀).trans (by simp)

private lemma comp_split_of_ne (hV : IsColimit (Cofan.mk V j)) {i i₀ : I} (hi : i ≠ i₀) :
    j i ≫ split hV i₀ = j i ≫ coprod.inr :=
  (Cofan.IsColimit.fac hV _ i).trans (by simp [hi])

private lemma split_desc (hV : IsColimit (Cofan.mk V j)) (i₀ : I) :
    split hV i₀ ≫ coprod.desc (j i₀) (𝟙 V) = 𝟙 V := by
  refine Cofan.IsColimit.hom_ext hV _ _ fun i ↦ ?_
  change j i ≫ split hV i₀ ≫ _ = j i ≫ 𝟙 V
  rw [← Category.assoc]
  by_cases h : i = i₀
  · subst h
    simp [comp_split_self]
  · simp [comp_split_of_ne hV h]

/-- The member `U i₀ ⟶ V` is the base change of `U i₀ ⟶ U i₀ ⨿ V` along `split`. -/
private lemma isPullback_split (hV : IsColimit (Cofan.mk V j)) (i₀ : I) :
    IsPullback (𝟙 (U i₀)) (j i₀) coprod.inl (split hV i₀) := by
  refine ⟨⟨by rw [Category.id_comp, comp_split_self]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ s.fst) (fun s ↦ Category.comp_id _) (fun s ↦ ?_) fun s m hm _ ↦ ?_⟩⟩
  · have h := congrArg (· ≫ coprod.desc (j i₀) (𝟙 V)) s.condition
    simpa [split_desc] using h
  · simpa using hm

end Split

/-- Distinct members of a coproduct in the big fppf site over `S` have disjoint images. -/
lemma ne_toScheme_map_cofan (hV : IsColimit (Cofan.mk V j)) {i i' : I} (hii' : i ≠ i')
    (z : (BigFppfOver.toScheme B S hS).obj (U i))
    (z' : (BigFppfOver.toScheme B S hS).obj (U i')) :
    (BigFppfOver.toScheme B S hS).map (j i) z ≠
      (BigFppfOver.toScheme B S hS).map (j i') z' := by
  classical
  intro h
  have h₁ := congrArg ((BigFppfOver.toScheme B S hS).map (split hV i')) h
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    comp_split_self, comp_split_of_ne hV hii', Functor.map_comp, Scheme.Hom.comp_apply] at h₁
  exact ne_of_isColimit_binaryCofan (isColimitBinaryCofanToSchemeMap (U i') V) _ _ h₁.symm

/-- Each member of a coproduct in the big fppf site over `S` is an open immersion. -/
lemma isOpenImmersion_toScheme_map_cofan (hV : IsColimit (Cofan.mk V j)) (i₀ : I) :
    IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i₀)) := by
  classical
  exact MorphismProperty.of_isPullback
    ((isPullback_split hV i₀).map (BigFppfOver.toScheme B S hS))
    (isOpenImmersion_left_of_isColimit_binaryCofan (isColimitBinaryCofanToSchemeMap (U i₀) V))

/-- The members of a coproduct in the big fppf site over `S` cover it. -/
lemma iUnion_range_toScheme_map_cofan (hV : IsColimit (Cofan.mk V j)) :
    (⋃ i, Set.range ((BigFppfOver.toScheme B S hS).map (j i))) = Set.univ := by
  classical
  have hoi : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (j i)) := fun i ↦
    isOpenImmersion_toScheme_map_cofan hV i
  have hopen : IsOpen (⋃ i, Set.range ((BigFppfOver.toScheme B S hS).map (j i))) :=
    isOpen_iUnion fun i ↦ (hoi i).base_open.isOpen_range
  obtain ⟨Y, f, hf, hfr, huniv⟩ := exists_restrict_bigFppfOver V
    ⟨⋃ i, Set.range ((BigFppfOver.toScheme B S hS).map (j i)), hopen⟩
  choose k hk using fun i ↦ huniv (j i)
    (Set.subset_iUnion
      (fun i ↦ Set.range ((BigFppfOver.toScheme B S hS).map (j i))) i)
  have hsec : Cofan.IsColimit.desc hV k ≫ f = 𝟙 V := by
    refine Cofan.IsColimit.hom_ext hV _ _ fun i ↦ ?_
    rw [← Category.assoc, Cofan.IsColimit.fac hV k i, hk i]
    simp
  have hsurj : Set.range ((BigFppfOver.toScheme B S hS).map f) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    refine ⟨(BigFppfOver.toScheme B S hS).map (Cofan.IsColimit.desc hV k) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, hsec]
    simp
  exact hfr.symm.trans hsurj

end Colimit

end AlgebraicGeometry

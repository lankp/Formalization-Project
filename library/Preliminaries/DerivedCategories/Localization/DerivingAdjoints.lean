/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.DerivedCategories.DefinedAt

/-!
# Derived functors of adjoint functors

An adjunction of additive functors induces adjunctions between categories of complexes and between
homotopy categories. If the derived functors of an adjoint pair are defined everywhere, they are
adjoint.

## Main definitions

* `CategoryTheory.Adjunction.mapHomologicalComplexAdjunction`: the adjunction between categories of
  complexes.
* `CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction`: the adjunction between homotopy
  categories.

## Main results

* `CategoryTheory.Adjunction.exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt`: the
  left derived functor of the left adjoint is left adjoint to the right derived functor of the right
  adjoint.

## References

* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public section

universe w₁ w₂ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

/-! ### Adjunctions between categories of complexes -/

variable {ι : Type*} {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]

/-- The adjunction between categories of complexes that an adjunction of additive functors induces
degreewise. -/
def mapHomologicalComplexAdjunction (adj : G ⊣ F) (c : ComplexShape ι) :
    G.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c where
  unit :=
    { app := fun X ↦
        { f := fun n ↦ adj.unit.app (X.X n)
          comm' := fun i j _ ↦ by simp }
      naturality := fun X Y f ↦ by ext n; simp }
  counit :=
    { app := fun Y ↦
        { f := fun n ↦ adj.counit.app (Y.X n)
          comm' := fun i j _ ↦ by simp }
      naturality := fun X Y f ↦ by ext n; simp }
  left_triangle_components := by intro X; ext n; simp
  right_triangle_components := by intro Y; ext n; simp

/-- The unit of the adjunction between categories of complexes is the given unit in each degree. -/
lemma mapHomologicalComplexAdjunction_unit_app_f (adj : G ⊣ F) (c : ComplexShape ι)
    (X : HomologicalComplex B c) (n : ι) :
    ((mapHomologicalComplexAdjunction adj c).unit.app X).f n = adj.unit.app (X.X n) := rfl

/-- The adjunction between homotopy categories that an adjunction of additive functors induces. -/
noncomputable def mapHomotopyCategoryAdjunction (adj : G ⊣ F) (c : ComplexShape ι) :
    G.mapHomotopyCategory c ⊣ F.mapHomotopyCategory c where
  unit := Quotient.natTransLift _
    (Functor.whiskerRight (mapHomologicalComplexAdjunction adj c).unit
      (HomotopyCategory.quotient B c))
  counit := Quotient.natTransLift _
    (Functor.whiskerRight (mapHomologicalComplexAdjunction adj c).counit
      (HomotopyCategory.quotient A c))
  left_triangle_components := by
    rintro ⟨X⟩
    exact ((HomotopyCategory.quotient A c).map_comp _ _).symm.trans
      ((congrArg _ ((mapHomologicalComplexAdjunction adj c).left_triangle_components X)).trans
        ((HomotopyCategory.quotient A c).map_id _))
  right_triangle_components := by
    rintro ⟨Y⟩
    exact ((HomotopyCategory.quotient B c).map_comp _ _).symm.trans
      ((congrArg _ ((mapHomologicalComplexAdjunction adj c).right_triangle_components Y)).trans
        ((HomotopyCategory.quotient B c).map_id _))

/-! ### Derived functors as Kan extensions -/

section Global

open Category Limits CategoryTheory.Functor

section Left

variable {D : Type u₁} [Category.{v₁} D] {SD : Type u₂} [Category.{v₂} SD]
  {E : Type u₃} [Category.{v₃} E] {S : MorphismProperty D}

/-- A functor maps values of the left derived functor of `Φ` to values of that of `Φ ⋙ H`. -/
private lemma isLeftDerivedValueAt_mapCone {Φ : D ⥤ E} {X : D}
    {d : Cone (MorphismProperty.Over.forget S ⊤ X ⋙ CategoryTheory.Over.forget X ⋙ Φ)}
    (hd : Φ.IsLeftDerivedValueAt S X d) {E' : Type u₄} [Category.{v₄} E'] (H : E ⥤ E') :
    (Φ ⋙ H).IsLeftDerivedValueAt S X (H.mapCone d) := by
  obtain ⟨t₀, r, hr, hb⟩ := hd
  refine ⟨t₀, H.map r,
    (H.map_comp _ _).symm.trans (congr(H.map $hr).trans (H.map_id _)), fun t ↦ ?_⟩
  obtain ⟨t', u, v, h⟩ := hb t
  exact ⟨t', u, v, congr(H.map $h).trans ((H.map_comp _ _).trans congr(_ ≫ $(H.map_comp _ _)))⟩

/-- The value of an essentially constant pro-object is its limit. -/
private def isLimitOfIsEssentiallyConstantWith {J : Type*} [Category* J] {M : J ⥤ E} {c : Cone M}
    {i : J} {r : M.obj i ⟶ c.pt} (h : EssentiallyConstantPro.IsEssentiallyConstantWith M c i r) :
    IsLimit c where
  lift s := s.π.app i ≫ r
  fac s j := by
    obtain ⟨k, u, v, hk⟩ := h.cofinal j
    rw [← s.w u, ← s.w v, hk]
    simp only [assoc]
  uniq s m hm := by rw [← hm, assoc, h.retraction, comp_id]

variable [S.HasRightCalculusOfFractions]

private lemma isCofiltered_over (X : D) : IsCofiltered (S.Over ⊤ X) := by
  have : IsCofilteredOrEmpty (S.Over ⊤ X) := by
    refine ⟨fun A B ↦ ?_, fun A B a b ↦ ?_⟩
    · obtain ⟨q, hq⟩ := (MorphismProperty.LeftFraction.mk A.hom B.hom B.prop).exists_rightFraction
      exact ⟨.mk ⊤ (q.s ≫ A.hom) (S.comp_mem _ _ q.hs A.prop), MorphismProperty.Over.homMk q.s rfl,
        MorphismProperty.Over.homMk q.f hq.symm, trivial⟩
    · obtain ⟨V, t, ht, h⟩ := MorphismProperty.HasRightCalculusOfFractions.ext a.left b.left B.hom
        B.prop (by rw [MorphismProperty.Over.w a, MorphismProperty.Over.w b])
      exact ⟨.mk ⊤ (t ≫ A.hom) (S.comp_mem _ _ ht A.prop), MorphismProperty.Over.homMk t rfl,
        MorphismProperty.Over.Hom.ext h⟩
  exact { nonempty := ⟨.mk ⊤ (𝟙 X) (S.id_mem X)⟩ }

variable (S) (Q : D ⥤ SD) [Q.IsLocalization S]

/-- The functor that takes a morphism `s : P ⟶ X` in `S` to the inverse of `Q.map s`. -/
private noncomputable def overToStructuredArrow (X : D) :
    S.Over ⊤ X ⥤ StructuredArrow (Q.obj X) Q where
  obj s := .mk (Localization.isoOfHom Q S s.hom s.prop).inv
  map {s t} f := StructuredArrow.homMk f.left (by
    dsimp
    rw [Iso.inv_comp_eq, Localization.isoOfHom_hom, ← MorphismProperty.Over.w f, Q.map_comp, assoc,
      Localization.isoOfHom_hom_inv_id, comp_id])

private lemma initial_overToStructuredArrow (X : D) : (overToStructuredArrow S Q X).Initial := by
  have := isCofiltered_over (S := S) X
  refine Functor.initial_of_exists_of_isCofiltered _ (fun d ↦ ?_) (fun {d c} f g ↦ ?_)
  · obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q S d.hom
    exact ⟨.mk ⊤ φ.s φ.hs, ⟨StructuredArrow.homMk φ.f (by
      rw [hφ]
      exact (Iso.inv_comp_eq _).2 (φ.map_s_comp_map Q (Localization.inverts Q S)).symm)⟩⟩
  · have h : Q.map f.right = Q.map g.right :=
      (cancel_epi (Localization.isoOfHom Q S c.hom c.prop).inv).1
        ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)
    obtain ⟨Y, t, ht, h'⟩ := (MorphismProperty.map_eq_iff_precomp Q S _ _).1 h
    exact ⟨.mk ⊤ (t ≫ c.hom) (S.comp_mem _ _ ht c.prop), MorphismProperty.Over.homMk t rfl,
      StructuredArrow.hom_ext _ _ h'⟩

/-- If the values of the left derived functor of `Φ` are those of `LΦ`, compatibly with `α`, then
`LΦ` is the left derived functor of `Φ`. -/
private lemma isLeftDerivedFunctor_of_forall_isLeftDerivedValueAt {Φ : D ⥤ E} {LΦ : SD ⥤ E}
    (α : Q ⋙ LΦ ⟶ Φ)
    (h : ∀ X : D, ∃ (d : Cone (MorphismProperty.Over.forget S ⊤ X ⋙
          CategoryTheory.Over.forget X ⋙ Φ))
        (_ : Φ.IsLeftDerivedValueAt S X d) (e : LΦ.obj (Q.obj X) ≅ d.pt),
        ∀ t : S.Over ⊤ X, LΦ.map (Q.map t.hom) ≫ e.hom ≫ d.π.app t = α.app t.left) :
    LΦ.IsLeftDerivedFunctor α S := by
  have := Localization.essSurj Q S
  have hp (Y : SD) : Nonempty ((RightExtension.mk LΦ α).IsPointwiseRightKanExtensionAt Y) := by
    obtain ⟨d, ⟨t₀, r, hr, hb⟩, e, he⟩ := h (Q.objPreimage Y)
    have := initial_overToStructuredArrow S Q (Q.objPreimage Y)
    have hd : IsLimit d :=
      isLimitOfIsEssentiallyConstantWith ⟨hr, fun t ↦ (hb t).imp fun _ ↦ exists_comm.1⟩
    refine ⟨(RightExtension.mk LΦ α).isPointwiseRightKanExtensionAtEquivOfIso'
      (Q.objObjPreimageIso Y)
      ((Initial.isLimitWhiskerEquiv (overToStructuredArrow S Q _) _)
        (hd.ofIsoLimit (Cone.ext e.symm fun t ↦ ?_)))⟩
    exact ((e.inv_comp_eq).2 (((LΦ.mapIso (Localization.isoOfHom Q S t.hom t.prop)).inv_comp_eq).2
      (he t).symm)).symm
  exact ⟨RightExtension.IsPointwiseRightKanExtension.isRightKanExtension fun Y ↦ (hp Y).some⟩

end Left

section Right

variable {D : Type u₁} [Category.{v₁} D] {SD : Type u₂} [Category.{v₂} SD]
  {E : Type u₃} [Category.{v₃} E] {S : MorphismProperty D}

/-- A functor maps values of the right derived functor of `Φ` to values of that of `Φ ⋙ H`. -/
private lemma isRightDerivedValueAt_mapCocone {Φ : D ⥤ E} {X : D}
    {c : Cocone (MorphismProperty.Under.forget S ⊤ X ⋙ CategoryTheory.Under.forget X ⋙ Φ)}
    (hc : Φ.IsRightDerivedValueAt S X c) {E' : Type u₄} [Category.{v₄} E'] (H : E ⥤ E') :
    (Φ ⋙ H).IsRightDerivedValueAt S X (H.mapCocone c) := by
  obtain ⟨s₀, r, hr, hb⟩ := hc
  refine ⟨s₀, H.map r,
    (H.map_comp _ _).symm.trans (congr(H.map $hr).trans (H.map_id _)), fun s ↦ ?_⟩
  obtain ⟨s', u, v, h⟩ := hb s
  exact ⟨s', u, v, congr(H.map $h).trans ((H.map_comp _ _).trans congr(_ ≫ $(H.map_comp _ _)))⟩

variable [S.HasLeftCalculusOfFractions] (S) (Q : D ⥤ SD) [Q.IsLocalization S]

/-- The functor that takes a morphism `s : X ⟶ I` in `S` to the inverse of `Q.map s`. -/
private noncomputable def underToCostructuredArrow (X : D) :
    S.Under ⊤ X ⥤ CostructuredArrow Q (Q.obj X) where
  obj s := .mk (Localization.isoOfHom Q S s.hom s.prop).inv
  map {s t} f := CostructuredArrow.homMk f.right (by
    dsimp
    rw [Iso.comp_inv_eq, Localization.isoOfHom_hom, ← MorphismProperty.Under.w f, Q.map_comp,
      Localization.isoOfHom_inv_hom_id_assoc])

private lemma final_underToCostructuredArrow (X : D) :
    (underToCostructuredArrow S Q X).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun d ↦ ?_) (fun {d c} f g ↦ ?_)
  · obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction Q S d.hom
    exact ⟨.mk ⊤ φ.s φ.hs, ⟨CostructuredArrow.homMk φ.f (by
      rw [hφ]
      exact (φ.map_eq Q).symm)⟩⟩
  · have h : Q.map f.left = Q.map g.left :=
      (cancel_mono (Localization.isoOfHom Q S c.hom c.prop).inv).1
        ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)
    obtain ⟨Y, t, ht, h'⟩ := (MorphismProperty.map_eq_iff_postcomp Q S _ _).1 h
    exact ⟨.mk ⊤ (c.hom ≫ t) (S.comp_mem _ _ c.prop ht), MorphismProperty.Under.homMk t rfl,
      CostructuredArrow.hom_ext _ _ h'⟩

/-- If the values of the right derived functor of `Φ` are those of `RΦ`, compatibly with `β`, then
`RΦ` is the right derived functor of `Φ`. -/
private lemma isRightDerivedFunctor_of_forall_isRightDerivedValueAt {Φ : D ⥤ E} {RΦ : SD ⥤ E}
    (β : Φ ⟶ Q ⋙ RΦ)
    (h : ∀ X : D, ∃ (c : Cocone (MorphismProperty.Under.forget S ⊤ X ⋙
          CategoryTheory.Under.forget X ⋙ Φ))
        (_ : Φ.IsRightDerivedValueAt S X c) (e : c.pt ≅ RΦ.obj (Q.obj X)),
        ∀ s : S.Under ⊤ X, c.ι.app s ≫ e.hom ≫ RΦ.map (Q.map s.hom) = β.app s.right) :
    RΦ.IsRightDerivedFunctor β S := by
  have := Localization.essSurj Q S
  have hp (Y : SD) : Nonempty ((LeftExtension.mk RΦ β).IsPointwiseLeftKanExtensionAt Y) := by
    obtain ⟨c, hc, e, he⟩ := h (Q.objPreimage Y)
    have := final_underToCostructuredArrow S Q (Q.objPreimage Y)
    refine ⟨(LeftExtension.mk RΦ β).isPointwiseLeftKanExtensionAtEquivOfIso'
      (Q.objObjPreimageIso Y) ((Final.isColimitWhiskerEquiv (underToCostructuredArrow S Q _) _)
        (hc.isColimit.ofIsoColimit (Cocone.ext e fun s ↦ ?_)))⟩
    exact ((RΦ.mapIso (Localization.isoOfHom Q S s.hom s.prop)).eq_comp_inv).2
      ((assoc _ _ _).trans (he s))
  exact ⟨LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension fun Y ↦ (hp Y).some⟩

end Right

/-! ### The derived functors of an adjoint pair are adjoint -/

/-- Let `G ⊣ F` be an adjunction, let `S` have a left and
`S'` a right calculus of fractions, and let `Q` and `Q'` be localization functors for them. Let the
right derived functor of `F ⋙ Q'` be defined everywhere, with values `RF` and structure map `β`, and
the left derived functor of `G ⋙ Q`, with values `LG` and structure map `α`. Then `LG` is left
adjoint to `RF`, by an adjunction whose unit and counit are compatible with those given. -/
@[stacks 09T5]
theorem exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt
    {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
    {SD : Type u₃} [Category.{v₃} SD] {SD' : Type u₄} [Category.{v₄} SD']
    {F : D ⥤ D'} {G : D' ⥤ D} (adj : G ⊣ F)
    (S : MorphismProperty D) (S' : MorphismProperty D')
    [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions]
    (Q : D ⥤ SD) [Q.IsLocalization S] (Q' : D' ⥤ SD') [Q'.IsLocalization S']
    (RF : SD ⥤ SD') (β : F ⋙ Q' ⟶ Q ⋙ RF)
    (LG : SD' ⥤ SD) (α : Q' ⋙ LG ⟶ G ⋙ Q)
    (hRF : ∀ K : D, ∃ (c : Cocone (MorphismProperty.Under.forget S ⊤ K ⋙
          Under.forget K ⋙ F ⋙ Q'))
        (_ : (F ⋙ Q').IsRightDerivedValueAt S K c) (e : c.pt ≅ RF.obj (Q.obj K)),
        ∀ s : S.Under ⊤ K, c.ι.app s ≫ e.hom ≫ RF.map (Q.map s.hom) = β.app s.right)
    (hLG : ∀ M : D', ∃ (d : Cone (MorphismProperty.Over.forget S' ⊤ M ⋙
          Over.forget M ⋙ G ⋙ Q))
        (_ : (G ⋙ Q).IsLeftDerivedValueAt S' M d) (e : LG.obj (Q'.obj M) ≅ d.pt),
        ∀ t : S'.Over ⊤ M, LG.map (Q'.map t.hom) ≫ e.hom ≫ d.π.app t = α.app t.left) :
    ∃ adj' : LG ⊣ RF,
      (∀ M : D', adj'.unit.app (Q'.obj M) ≫ RF.map (α.app M) =
          Q'.map (adj.unit.app M) ≫ β.app (G.obj M)) ∧
        (∀ K : D, LG.map (β.app K) ≫ adj'.counit.app (Q.obj K) =
          α.app (F.obj K) ≫ Q.map (adj.counit.app K)) := by
  have h₁ : LG.IsLeftDerivedFunctor α S' :=
    isLeftDerivedFunctor_of_forall_isLeftDerivedValueAt S' Q' α hLG
  have h₂ : RF.IsRightDerivedFunctor β S :=
    isRightDerivedFunctor_of_forall_isRightDerivedValueAt S Q β hRF
  have h₃ : (LG ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator Q' LG RF).inv ≫ whiskerRight α RF) S' := by
    refine isLeftDerivedFunctor_of_forall_isLeftDerivedValueAt S' Q' _ fun M ↦ ?_
    obtain ⟨d, hd, e, he⟩ := hLG M
    refine ⟨RF.mapCone d, isLeftDerivedValueAt_mapCone hd RF, RF.mapIso e, fun t ↦ ?_⟩
    have h := congr(RF.map $(he t))
    rw [RF.map_comp, RF.map_comp] at h
    simpa using h
  have h₄ : (RF ⋙ LG).IsRightDerivedFunctor
      (whiskerRight β LG ≫ (Functor.associator Q RF LG).hom) S := by
    refine isRightDerivedFunctor_of_forall_isRightDerivedValueAt S Q _ fun K ↦ ?_
    obtain ⟨c, hc, e, he⟩ := hRF K
    refine ⟨LG.mapCocone c, isRightDerivedValueAt_mapCocone hc LG, LG.mapIso e, fun s ↦ ?_⟩
    have h := (congr(_ ≫ $(LG.map_comp _ _)).symm.trans (LG.map_comp _ _).symm).trans
      congr(LG.map $(he s))
    simpa using h
  refine ⟨adj.derived S' S α β, fun M ↦ ?_, fun K ↦ ?_⟩
  · exact adj.derivedη_fac_app S' α β M
  · exact adj.derivedε_fac_app S α β K

end Global

end CategoryTheory.Adjunction

end

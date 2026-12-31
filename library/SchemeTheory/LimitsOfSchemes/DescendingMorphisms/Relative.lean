/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit

/-!
# Descending morphisms between relative schemes of finite presentation

Let a scheme be the limit of a cofiltered system of quasi-compact and quasi-separated schemes with
affine transition morphisms. A morphism over the limit between the base changes of two schemes of
finite presentation over one stage comes from a later stage, uniquely up to passing to a still later
one.

## Main results

* `AlgebraicGeometry.exists_morphism_after_baseChange`: existence.
* `AlgebraicGeometry.eventually_eq_of_baseChange_eq`: uniqueness.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry

/-! ### Comparing iterated base change with direct base change -/

section Comparison

variable {S S' T : Scheme.{u}}

/-- The comparison isomorphism followed by the transition morphism to the base change along `p` is
the first projection, up to the symmetry of the fibre product. -/
@[reassoc]
private lemma overPullbackCompIso_baseChangeTransition (p : S ⟶ T) (q : S' ⟶ S) (r : S' ⟶ T)
    (h : q ≫ p = r) (X : Over T) :
    (overPullbackCompIso p q r h X).hom.left ≫ (pullbackSymmetry X.hom r).hom ≫
        baseChangeTransition p r q h X =
      pullback.fst (pullback.snd X.hom p) q ≫ (pullbackSymmetry X.hom p).hom := by
  apply pullback.hom_ext
  · have hw : (overPullbackCompIso p q r h X).hom.left ≫ pullback.snd X.hom r =
        pullback.snd (pullback.snd X.hom p) q := Over.w (overPullbackCompIso p q r h X).hom
    simp only [Category.assoc, baseChangeTransition_fst, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSymmetry_hom_comp_fst, reassoc_of% hw]
    exact pullback.condition.symm
  · simp only [Category.assoc, baseChangeTransition_snd, pullbackSymmetry_hom_comp_snd]
    exact overPullbackCompIso_fst p q r h X

/-- The symmetry of the fibre product is an involution. -/
@[reassoc]
private lemma pullbackSymmetry_hom_comp_pullbackSymmetry_hom {X : Scheme.{u}} (f : X ⟶ S)
    (g : T ⟶ S) : (pullbackSymmetry f g).hom ≫ (pullbackSymmetry g f).hom = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- The base changes of two morphisms agree if and only if the morphisms agree on the base change of
their source. -/
private lemma overPullback_map_eq_iff (p : S ⟶ T) {X Y : Over T} (f g : X ⟶ Y) :
    (Over.pullback p).map f = (Over.pullback p).map g ↔
      pullback.snd p X.hom ≫ f.left = pullback.snd p X.hom ≫ g.left := by
  refine ⟨fun h ↦ ?_, fun h ↦ over_pullback_hom_ext p _ _ ?_⟩
  · simpa only [overPullback_map_left_fst, pullbackSymmetry_hom_comp_fst_assoc] using
      congrArg (fun k ↦ (pullbackSymmetry p X.hom).hom ≫ k.left ≫ pullback.fst Y.hom p) h
  · rw [overPullback_map_left_fst, overPullback_map_left_fst]
    simpa only [pullbackSymmetry_hom_comp_snd_assoc] using
      congrArg (fun k ↦ (pullbackSymmetry X.hom p).hom ≫ k) h

end Comparison

/-! ### Descending morphisms and equalities of morphisms -/

section Descent

variable {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
  (D : I ⥤ Scheme.{u}) (c : Cone D)

/-- Two morphisms out of a stage of a cofiltered system into a scheme locally of finite type over
the base, which agree after base change to the limit, agree at some later stage. -/
private lemma exists_hom_comp_eq_comp_of_locallyOfFiniteType_of_essentiallySmall (hc : IsLimit c)
    {S X : Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (f : X ⟶ S) [LocallyOfFiniteType f]
    [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i : I, CompactSpace (D.obj i)]
    {i : I} (a b : D.obj i ⟶ X) (ha : t.app i = a ≫ f) (hb : t.app i = b ≫ f)
    (hab : c.π.app i ≫ a = c.π.app i ≫ b) :
    ∃ (j : I) (e : j ⟶ i), D.map e ≫ a = D.map e ≫ b := by
  let e := equivSmallModel.{u} I
  have : IsCofiltered (SmallModel.{u} I) := IsCofiltered.of_equivalence e
  have (j : SmallModel.{u} I) : CompactSpace ((e.inverse ⋙ D).obj j) := by dsimp; infer_instance
  have {j k} (h : j ⟶ k) : IsAffineHom ((e.inverse ⋙ D).map h) := by dsimp; infer_instance
  let q := e.unitIso.inv.app i
  obtain ⟨j, h, hh⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (e.inverse ⋙ D) (Functor.whiskerLeft e.inverse t) f (c.whisker e.inverse)
    ((Functor.Initial.isLimitWhiskerEquiv e.inverse c).symm hc)
    (D.map q ≫ a) (D.map q ≫ b)
    (by simpa [q, ha] using (t.naturality q).symm)
    (by simpa [q, hb] using (t.naturality q).symm)
    (by simpa using hab)
  exact ⟨e.inverse.obj j, e.inverse.map h ≫ q, by simpa using hh⟩

variable [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i : I, CompactSpace (D.obj i)]
  [∀ i : I, QuasiSeparatedSpace (D.obj i)]

/-- A morphism `f` between the base changes to the limit comes from a morphism from the base change
of the source at some stage to the target over that stage. -/
private lemma exists_baseChangeTransition_comp_eq (hc : IsLimit c) (i : I) (X Y : Over (D.obj i))
    [QuasiCompact X.hom] [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom]
    (f : (Over.pullback (c.π.app i)).obj X ⟶ (Over.pullback (c.π.app i)).obj Y) :
    ∃ (j : Over i) (u : pullback (D.map j.hom) X.hom ⟶ Y.left),
      baseChangeTransition (D.map j.hom) (c.π.app i) (c.π.app j.left) (by simp) X ≫ u =
        (pullbackSymmetry (c.π.app i) X.hom).hom ≫ f.left ≫ pullback.fst Y.hom (c.π.app i) ∧
      u ≫ Y.hom = pullback.snd (D.map j.hom) X.hom ≫ X.hom := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : InitiallySmall.{u} (Over i) := initiallySmall_of_essentiallySmall _
  have {j k : Over i} (e : j ⟶ k) : IsAffineHom ((baseChangeDiagram D i X).map e) :=
    isAffineHom_baseChangeDiagram_map D i X e
  have := compactSpace_baseChangeDiagram_obj D i X
  have := quasiSeparatedSpace_baseChangeDiagram_obj D i X
  have hf : f.left ≫ pullback.snd Y.hom (c.π.app i) = pullback.snd X.hom (c.π.app i) := Over.w f
  refine Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall
    (baseChangeDiagram D i X) (baseChangeCone D c i X) (baseChangeStructureMap D i X) Y.hom
    (baseChangeConeIsLimit D hc i X)
    ((pullbackSymmetry (c.π.app i) X.hom).hom ≫ f.left ≫ pullback.fst Y.hom (c.π.app i)) ?_
  ext j
  change baseChangeTransition (D.map j.hom) (c.π.app i) (c.π.app j.left) (by simp) X ≫
    (pullback.snd (D.map j.hom) X.hom ≫ X.hom) = (_ ≫ f.left ≫ _) ≫ Y.hom
  rw [baseChangeTransition_snd_assoc, Category.assoc, Category.assoc, pullback.condition,
    reassoc_of% hf, ← Category.assoc, pullbackSymmetry_hom_comp_snd]
  exact pullback.condition.symm

/-- `AlgebraicGeometry.exists_morphism_after_baseChange` for a source quasi-compact and
quasi-separated over the stage. -/
private theorem exists_morphism_after_baseChange_of_quasiCompact (hc : IsLimit c) (i : I)
    (X Y : Over (D.obj i)) (hX : QuasiCompact X.hom) (hXqs : QuasiSeparated X.hom)
    (hY : LocallyOfFinitePresentation Y.hom)
    (f : (Over.pullback (c.π.app i)).obj X ⟶ (Over.pullback (c.π.app i)).obj Y) :
    ∃ (j : I) (e : j ⟶ i)
      (g : (Over.pullback (D.map e)).obj X ⟶ (Over.pullback (D.map e)).obj Y)
      (α : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map e)).obj X) ≅
        (Over.pullback (c.π.app i)).obj X)
      (β : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map e)).obj Y) ≅
        (Over.pullback (c.π.app i)).obj Y),
      α.hom.left ≫ pullback.fst X.hom (c.π.app i) =
          pullback.fst ((Over.pullback (D.map e)).obj X).hom (c.π.app j) ≫
            pullback.fst X.hom (D.map e) ∧
        β.hom.left ≫ pullback.fst Y.hom (c.π.app i) =
          pullback.fst ((Over.pullback (D.map e)).obj Y).hom (c.π.app j) ≫
            pullback.fst Y.hom (D.map e) ∧
        α.hom ≫ f = (Over.pullback (c.π.app j)).map g ≫ β.hom := by
  have : LocallyOfFinitePresentation Y.hom := hY
  have : QuasiCompact X.hom := hX
  have : QuasiSeparated X.hom := hXqs
  obtain ⟨j, u, hu, hu'⟩ := exists_baseChangeTransition_comp_eq D c hc i X Y f
  let g : (Over.pullback (D.map j.hom)).obj X ⟶ (Over.pullback (D.map j.hom)).obj Y :=
    Over.homMk (pullback.lift ((pullbackSymmetry X.hom (D.map j.hom)).hom ≫ u)
      (pullback.snd X.hom (D.map j.hom)) (by
        rw [Category.assoc, hu', ← Category.assoc, pullbackSymmetry_hom_comp_snd]
        exact pullback.condition)) (pullback.lift_snd _ _ _)
  have hg : g.left ≫ pullback.fst Y.hom (D.map j.hom) =
      (pullbackSymmetry X.hom (D.map j.hom)).hom ≫ u := pullback.lift_fst _ _ _
  refine ⟨j.left, j.hom, g, overPullbackCompIso (D.map j.hom) (c.π.app j.left) _ (c.w j.hom) X,
    overPullbackCompIso (D.map j.hom) (c.π.app j.left) _ (c.w j.hom) Y,
    overPullbackCompIso_fst _ _ _ _ _, overPullbackCompIso_fst _ _ _ _ _, ?_⟩
  apply over_pullback_hom_ext
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, overPullbackCompIso_fst,
    reassoc_of% overPullback_map_left_fst, hg]
  refine Eq.trans ?_ (overPullbackCompIso_baseChangeTransition_assoc (D.map j.hom)
    (c.π.app j.left) (c.π.app i) (c.w j.hom) X u)
  rw [hu, pullbackSymmetry_hom_comp_pullbackSymmetry_hom_assoc]

omit [∀ i : I, QuasiSeparatedSpace (D.obj i)] in
/-- `AlgebraicGeometry.eventually_eq_of_baseChange_eq` for a source quasi-compact over the stage and
a target locally of finite type. -/
private theorem eventually_eq_of_baseChange_eq_of_locallyOfFiniteType (hc : IsLimit c) (i : I)
    (X Y : Over (D.obj i)) (hX : QuasiCompact X.hom) (hY : LocallyOfFiniteType Y.hom)
    (f g : X ⟶ Y)
    (hfg : (Over.pullback (c.π.app i)).map f = (Over.pullback (c.π.app i)).map g) :
    ∃ (j : I) (e : j ⟶ i),
      (Over.pullback (D.map e)).map f = (Over.pullback (D.map e)).map g := by
  have : LocallyOfFiniteType Y.hom := hY
  have : QuasiCompact X.hom := hX
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have {j k : Over i} (e : j ⟶ k) : IsAffineHom ((baseChangeDiagram D i X).map e) :=
    isAffineHom_baseChangeDiagram_map D i X e
  have := compactSpace_baseChangeDiagram_obj D i X
  let a (k : X ⟶ Y) : (baseChangeDiagram D i X).obj (Over.mk (𝟙 i)) ⟶ Y.left :=
    pullback.snd (D.map (𝟙 i)) X.hom ≫ k.left
  have ht (k : X ⟶ Y) : (baseChangeStructureMap D i X).app (Over.mk (𝟙 i)) = a k ≫ Y.hom :=
    (baseChangeStructureMap_app D i X _).trans
      ((congrArg (pullback.snd (D.map (𝟙 i)) X.hom ≫ ·) (Over.w k).symm).trans
        (Category.assoc _ _ _).symm)
  have hπ (k : X ⟶ Y) : (baseChangeCone D c i X).π.app (Over.mk (𝟙 i)) ≫ a k =
      pullback.snd (c.π.app i) X.hom ≫ k.left := by
    rw [baseChangeCone_π_app]
    exact baseChangeTransition_snd_assoc _ _ _ _ _ _
  have hmap {j : Over i} (e : j ⟶ Over.mk (𝟙 i)) (k : X ⟶ Y) :
      (baseChangeDiagram D i X).map e ≫ a k = pullback.snd (D.map j.hom) X.hom ≫ k.left := by
    rw [baseChangeDiagram_map]
    exact baseChangeTransition_snd_assoc _ _ _ _ _ _
  obtain ⟨j, e, hj⟩ := exists_hom_comp_eq_comp_of_locallyOfFiniteType_of_essentiallySmall
    (baseChangeDiagram D i X) (baseChangeCone D c i X) (baseChangeConeIsLimit D hc i X)
    (baseChangeStructureMap D i X) Y.hom (a f) (a g) (ht f) (ht g)
    ((hπ f).trans (((overPullback_map_eq_iff _ f g).1 hfg).trans (hπ g).symm))
  exact ⟨j.left, j.hom, (overPullback_map_eq_iff _ f g).2
    ((hmap e f).symm.trans (hj.trans (hmap e g)))⟩

end Descent

/-- A morphism between the base changes of two schemes of finite presentation descends after passing
to a later stage of a cofiltered inverse system. -/
@[stacks 01ZM "part (2)"]
theorem exists_morphism_after_baseChange
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
    [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (i : I) (X Y : Over (D.obj i))
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom)
    (f : (Over.pullback (c.π.app i)).obj X ⟶ (Over.pullback (c.π.app i)).obj Y) :
    ∃ (j : I) (e : j ⟶ i)
      (g : (Over.pullback (D.map e)).obj X ⟶ (Over.pullback (D.map e)).obj Y)
      (α : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map e)).obj X) ≅
        (Over.pullback (c.π.app i)).obj X)
      (β : (Over.pullback (c.π.app j)).obj ((Over.pullback (D.map e)).obj Y) ≅
        (Over.pullback (c.π.app i)).obj Y),
      α.hom.left ≫ pullback.fst X.hom (c.π.app i) =
          pullback.fst ((Over.pullback (D.map e)).obj X).hom (c.π.app j) ≫
            pullback.fst X.hom (D.map e) ∧
        β.hom.left ≫ pullback.fst Y.hom (c.π.app i) =
          pullback.fst ((Over.pullback (D.map e)).obj Y).hom (c.π.app j) ≫
            pullback.fst Y.hom (D.map e) ∧
        α.hom ≫ f = (Over.pullback (c.π.app j)).map g ≫ β.hom :=
  exists_morphism_after_baseChange_of_quasiCompact D c hc i X Y hX.2.1 hX.2.2 hY.1 f

/-- Two morphisms at one stage which become equal after base change to the inverse limit are equal
after passing to a later stage. -/
@[stacks 01ZM "part (3)"]
theorem eventually_eq_of_baseChange_eq
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
    [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (i : I) (X Y : Over (D.obj i))
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom) (f g : X ⟶ Y)
    (hfg : (Over.pullback (c.π.app i)).map f = (Over.pullback (c.π.app i)).map g) :
    ∃ (j : I) (e : j ⟶ i),
      (Over.pullback (D.map e)).map f = (Over.pullback (D.map e)).map g := by
  have : LocallyOfFinitePresentation Y.hom := hY.1
  exact eventually_eq_of_baseChange_eq_of_locallyOfFiniteType D c hc i X Y hX.2.1 inferInstance
    f g hfg

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ObjectDescent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import SchemeTheory.LimitsOfSchemes.LimitFPObjectDescent.Approximation
public import SchemeTheory.LimitsOfSchemes.LimitFPObjectDescent.Retract

/-!
# Descending an object of finite presentation along a cofiltered limit

Let a scheme be the limit of a cofiltered system of quasi-compact and quasi-separated schemes whose
transition morphisms are affine. A scheme of finite presentation over the limit is the base change
of a scheme of finite presentation over one of the stages.

## Main definitions

* `AlgebraicGeometry.LimitFPObjectDescent.pullbackArrowDiagram`: the inverse system of base changes,
  over the right-hand limit, of an inverse system of arrows of schemes.

## Main results

* `AlgebraicGeometry.LimitFPObjectDescent.finitePresentation_of_finiteType_over_terminal`: a
  morphism between schemes of finite type over the terminal scheme is of finite presentation.
* `AlgebraicGeometry.LimitFPObjectDescent.exists_isLimit_projections_finiteType_arrow`: a morphism
  of quasi-compact and quasi-separated schemes is a limit of morphisms of schemes of finite type.
* `AlgebraicGeometry.LimitFPObjectDescent.exists_model_of_finitePresentation`: the model over
  a stage.
* `AlgebraicGeometry.LimitFPObjectDescent.exists_isPullback_of_finitePresentation`: the same as a
  cartesian square.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.IntegralFamilyFiniteRange

universe w v u

namespace AlgebraicGeometry.LimitFPObjectDescent

/-! ### Finite presentation over the terminal scheme -/

/-- A morphism between schemes of finite type over the terminal scheme is of finite presentation. -/
@[sga "3 VIB 10.8" "special case"]
theorem finitePresentation_of_finiteType_over_terminal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType (terminal.from X)] [QuasiCompact (terminal.from X)]
    [LocallyOfFiniteType (terminal.from Y)] [QuasiCompact (terminal.from Y)] :
    FinitePresentation f := by
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_finiteType X
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_of_finiteType Y
  have : LocallyOfFinitePresentation (terminal.from X) :=
    finiteTypeStage_locallyFinitePresentation X
  have hX : FinitePresentation (f ≫ terminal.from Y) := by
    rw [terminal.comp_from]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  exact finitePresentation_of_comp f (terminal.from Y) hX

/-! ### The two projections of a limiting cone of arrows -/

/-- The source and target cones of a limiting cone in the arrow category are limiting. -/
def arrowConeProjectionsIsLimit {J : Type u} [Category.{u} J] (A : J ⥤ Arrow Scheme.{u})
    (c : Cone A) (hc : IsLimit c) [HasLimit (A ⋙ Arrow.leftFunc)]
    [HasLimit (A ⋙ Arrow.rightFunc)] :
    IsLimit (Arrow.leftFunc.mapCone c) × IsLimit (Arrow.rightFunc.mapCone c) := by
  have hd := Comma.coneOfPreservesIsLimit A
    (limit.isLimit (A ⋙ Arrow.leftFunc)) (limit.isLimit (A ⋙ Arrow.rightFunc))
  have : PreservesLimit A Arrow.leftFunc :=
    preservesLimit_of_preserves_limit_cone hd (limit.isLimit (A ⋙ Arrow.leftFunc))
  have : PreservesLimit A Arrow.rightFunc :=
    preservesLimit_of_preserves_limit_cone hd (limit.isLimit (A ⋙ Arrow.rightFunc))
  exact ⟨isLimitOfPreserves _ hc, isLimitOfPreserves _ hc⟩

/-- A morphism of quasi-compact and quasi-separated schemes is the limit of a directed system of
morphisms between schemes of finite type over the terminal scheme, with affine transition morphisms;
sources and targets are the limits of theirs. -/
theorem exists_isLimit_projections_finiteType_arrow {X S : Scheme.{u}} (f : X ⟶ S) [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace S] [QuasiSeparatedSpace S] :
    ∃ (J : Type u) (_ : Preorder J) (_ : Nonempty J) (_ : IsDirectedOrder J)
      (A : Jᵒᵖ ⥤ Arrow Scheme.{u}) (p : (Functor.const Jᵒᵖ).obj (Arrow.mk f) ⟶ A),
      (∀ j, LocallyOfFiniteType (terminal.from (A.obj j).left) ∧
        QuasiCompact (terminal.from (A.obj j).left)) ∧
      (∀ j, LocallyOfFiniteType (terminal.from (A.obj j).right) ∧
        QuasiCompact (terminal.from (A.obj j).right)) ∧
      (∀ {j k : Jᵒᵖ} (e : j ⟶ k), IsAffineHom (A.map e).left ∧ IsAffineHom (A.map e).right) ∧
      Nonempty (IsLimit (Arrow.leftFunc.mapCone (Cone.mk _ p))) ∧
      Nonempty (IsLimit (Arrow.rightFunc.mapCone (Cone.mk _ p))) := by
  obtain ⟨J, hJ, hJn, hJd, A, d, hl, hr, haff, ⟨hd⟩, ⟨ε⟩⟩ := exists_isLimit_finiteType_arrow f
  have hd' : IsLimit (d.extend ε.inv) := hd.ofIsoLimit (Cone.ext ε fun j ↦ by simp)
  have (j : Jᵒᵖ) : LocallyOfFiniteType (terminal.from (A.obj j).left) := (hl j).1
  have (j : Jᵒᵖ) : QuasiCompact (terminal.from (A.obj j).left) := (hl j).2
  have (j : Jᵒᵖ) : LocallyOfFiniteType (terminal.from (A.obj j).right) := (hr j).1
  have (j : Jᵒᵖ) : QuasiCompact (terminal.from (A.obj j).right) := (hr j).2
  have {j k : Jᵒᵖ} (e : j ⟶ k) : IsAffineHom ((A ⋙ Arrow.leftFunc).map e) := (haff e).1
  have {j k : Jᵒᵖ} (e : j ⟶ k) : IsAffineHom ((A ⋙ Arrow.rightFunc).map e) := (haff e).2
  have : HasLimit (A ⋙ Arrow.leftFunc) := hasLimit_of_isCofiltered_of_isAffineHom _
  have : HasLimit (A ⋙ Arrow.rightFunc) := hasLimit_of_isCofiltered_of_isAffineHom _
  obtain ⟨h₁, h₂⟩ := arrowConeProjectionsIsLimit A _ hd'
  exact ⟨J, hJ, hJn, hJd, A, (d.extend ε.inv).π, hl, hr, haff, ⟨h₁⟩, ⟨h₂⟩⟩

/-! ### Base changing a system of arrows along its own target cone -/

section Diagram

variable {J : Type u} [Category.{u} J] (A : J ⥤ Arrow Scheme.{u}) (c : Cone A)

/-- The base change of the transition morphism `A.map e` of a system of arrows along the target
components of two cone legs. -/
noncomputable def arrowBaseChangeMap {j k : J} (e : j ⟶ k) :
    pullback (A.obj j).hom (c.π.app j).right ⟶ pullback (A.obj k).hom (c.π.app k).right :=
  pullback.lift (pullback.fst (A.obj j).hom (c.π.app j).right ≫ (A.map e).left)
    (pullback.snd (A.obj j).hom (c.π.app j).right) (by
      rw [Category.assoc, Arrow.w, ← Category.assoc, pullback.condition, Category.assoc,
        ← Arrow.comp_right, c.w])

/-- The first projection of `arrowBaseChangeMap A c e` is the first projection followed by
`(A.map e).left`. -/
@[simp, reassoc (attr := simp)]
lemma arrowBaseChangeMap_fst {j k : J} (e : j ⟶ k) :
    arrowBaseChangeMap A c e ≫ pullback.fst (A.obj k).hom (c.π.app k).right =
      pullback.fst (A.obj j).hom (c.π.app j).right ≫ (A.map e).left :=
  pullback.lift_fst _ _ _

/-- The morphism `arrowBaseChangeMap A c e` commutes with the second projections. -/
@[simp, reassoc (attr := simp)]
lemma arrowBaseChangeMap_snd {j k : J} (e : j ⟶ k) :
    arrowBaseChangeMap A c e ≫ pullback.snd (A.obj k).hom (c.π.app k).right =
      pullback.snd (A.obj j).hom (c.π.app j).right :=
  pullback.lift_snd _ _ _

/-- The leg at `j` of the cone over the base-changed system. -/
noncomputable def arrowBaseChangeLeg (j : J) :
    c.pt.left ⟶ pullback (A.obj j).hom (c.π.app j).right :=
  pullback.lift (c.π.app j).left c.pt.hom (c.π.app j).w

/-- The first projection of `arrowBaseChangeLeg A c j` is the source component of the cone leg at
`j`. -/
@[simp, reassoc (attr := simp)]
lemma arrowBaseChangeLeg_fst (j : J) :
    arrowBaseChangeLeg A c j ≫ pullback.fst (A.obj j).hom (c.π.app j).right =
      (c.π.app j).left :=
  pullback.lift_fst _ _ _

/-- The second projection of `arrowBaseChangeLeg A c j` is the structure morphism of the cone vertex
`c.pt`. -/
@[simp, reassoc (attr := simp)]
lemma arrowBaseChangeLeg_snd (j : J) :
    arrowBaseChangeLeg A c j ≫ pullback.snd (A.obj j).hom (c.π.app j).right = c.pt.hom :=
  pullback.lift_snd _ _ _

/-- The inverse system over `c.pt.right` whose value at `j` is the base change of `A.obj j` along
the target component of the cone leg at `j`. -/
noncomputable abbrev pullbackArrowDiagram : J ⥤ Over c.pt.right where
  obj j := Over.mk (pullback.snd (A.obj j).hom (c.π.app j).right)
  map {_ _} e := Over.homMk (arrowBaseChangeMap A c e) (arrowBaseChangeMap_snd A c e)
  map_id j := by ext; apply pullback.hom_ext <;> simp
  map_comp e f := by ext; apply pullback.hom_ext <;> simp [Category.assoc]

/-- The cone over the base-changed system whose vertex is the cone's own vertex, viewed as an object
over its target. -/
noncomputable abbrev pullbackArrowCone : Cone (pullbackArrowDiagram A c) where
  pt := Over.mk c.pt.hom
  π.app j := Over.homMk (arrowBaseChangeLeg A c j) (arrowBaseChangeLeg_snd A c j)
  π.naturality j k e := by
    have h : (c.π.app j).left ≫ (A.map e).left = (c.π.app k).left := by
      rw [← Arrow.comp_left, c.w]
    apply Over.OverMorphism.ext
    apply pullback.hom_ext <;> simp [h]

/-- The transition morphisms of the base-changed system are affine when those of the sources and the
target components of the cone legs are. -/
lemma isAffineHom_pullbackArrowDiagram_map [∀ j, IsAffineHom (c.π.app j).right] {j k : J}
    (e : j ⟶ k) [IsAffineHom (A.map e).left] :
    IsAffineHom ((pullbackArrowDiagram A c ⋙ Over.forget c.pt.right).map e) := by
  have (l : J) : IsAffineHom (pullback.fst (A.obj l).hom (c.π.app l).right) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (A.obj l).hom (c.π.app l).right).flip inferInstance
  have : IsAffineHom ((pullbackArrowDiagram A c ⋙ Over.forget c.pt.right).map e ≫
      pullback.fst (A.obj k).hom (c.π.app k).right) := by
    simpa [pullbackArrowDiagram] using inferInstanceAs
      (IsAffineHom (pullback.fst (A.obj j).hom (c.π.app j).right ≫ (A.map e).left))
  exact IsAffineHom.of_comp _ (pullback.fst (A.obj k).hom (c.π.app k).right)

/-! ### Steps of the universal property -/

section Steps

variable {W : Scheme.{u}}

/-- The first projection is natural. -/
lemma arrowBaseChange_fst_naturality {j k : J} (e : j ⟶ k)
    (p : W ⟶ pullback (A.obj j).hom (c.π.app j).right)
    (q : W ⟶ pullback (A.obj k).hom (c.π.app k).right)
    (h : p ≫ arrowBaseChangeMap A c e = q) :
    q ≫ pullback.fst (A.obj k).hom (c.π.app k).right =
      (p ≫ pullback.fst (A.obj j).hom (c.π.app j).right) ≫ (A.map e).left := by
  rw [← h, Category.assoc, arrowBaseChangeMap_fst, Category.assoc]

/-- A morphism into the source of the cone's vertex whose composites with the first projections are
those of `p` is compatible with the structure morphisms. -/
lemma arrowBaseChange_structure {j : J} (p : W ⟶ pullback (A.obj j).hom (c.π.app j).right)
    (L : W ⟶ c.pt.left) (m : W ⟶ c.pt.right)
    (hL : L ≫ (c.π.app j).left = p ≫ pullback.fst (A.obj j).hom (c.π.app j).right)
    (hm : p ≫ pullback.snd (A.obj j).hom (c.π.app j).right = m) :
    (L ≫ c.pt.hom) ≫ (c.π.app j).right = m ≫ (c.π.app j).right := by
  have hcw : (c.π.app j).left ≫ (A.obj j).hom = c.pt.hom ≫ (c.π.app j).right := (c.π.app j).w
  rw [Category.assoc, ← hcw, ← Category.assoc, hL, Category.assoc,
    pullback.condition, ← Category.assoc, hm]

/-- A morphism into the source of the cone's vertex compatible with both projections factors `p`
through the cone's leg. -/
lemma arrowBaseChangeLeg_fac {j : J} (p : W ⟶ pullback (A.obj j).hom (c.π.app j).right)
    (L : W ⟶ c.pt.left) (m : W ⟶ c.pt.right)
    (hL : L ≫ (c.π.app j).left = p ≫ pullback.fst (A.obj j).hom (c.π.app j).right)
    (hm : p ≫ pullback.snd (A.obj j).hom (c.π.app j).right = m) (hLm : L ≫ c.pt.hom = m) :
    L ≫ arrowBaseChangeLeg A c j = p := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrowBaseChangeLeg_fst, hL]
  · rw [Category.assoc, arrowBaseChangeLeg_snd, hLm, ← hm]

/-- Two factorizations of `p` through the cone's leg agree after composing with the first
projection. -/
lemma arrowBaseChangeLeg_uniq {j : J} (p : W ⟶ pullback (A.obj j).hom (c.π.app j).right)
    (L L' : W ⟶ c.pt.left)
    (hL : L ≫ (c.π.app j).left = p ≫ pullback.fst (A.obj j).hom (c.π.app j).right)
    (hL' : L' ≫ arrowBaseChangeLeg A c j = p) :
    L' ≫ (c.π.app j).left = L ≫ (c.π.app j).left := by
  rw [hL, ← arrowBaseChangeLeg_fst A c j, ← Category.assoc, hL']

end Steps

end Diagram

/-- The cone over the base-changed system is limiting if the two projections of the given cone of
arrows are. -/
def pullbackArrowConeIsLimit {J : Type u} [Category.{u} J] (A : J ⥤ Arrow Scheme.{u})
    (c : Cone A) (hl : IsLimit (Arrow.leftFunc.mapCone c))
    (hr : IsLimit (Arrow.rightFunc.mapCone c)) : IsLimit (pullbackArrowCone A c) := by
  -- the two limit hypotheses, with the arrow projections written out
  have extL : ∀ {W : Scheme.{u}} (m₁ m₂ : W ⟶ c.pt.left),
      (∀ j, m₁ ≫ (c.π.app j).left = m₂ ≫ (c.π.app j).left) → m₁ = m₂ :=
    fun _ _ h ↦ hl.hom_ext h
  have extR : ∀ {W : Scheme.{u}} (m₁ m₂ : W ⟶ c.pt.right),
      (∀ j, m₁ ≫ (c.π.app j).right = m₂ ≫ (c.π.app j).right) → m₁ = m₂ :=
    fun _ _ h ↦ hr.hom_ext h
  -- the cone on the sources induced by a test cone
  let sourceCone (s : Cone (pullbackArrowDiagram A c)) : Cone (A ⋙ Arrow.leftFunc) := {
    pt := s.pt.left
    π := {
      app j := (s.π.app j).left ≫ pullback.fst (A.obj j).hom (c.π.app j).right
      naturality := fun j k e ↦ (Category.id_comp _).trans
        (arrowBaseChange_fst_naturality A c e (s.π.app j).left (s.π.app k).left
          (congrArg Over.Hom.left (s.w e))) } }
  have facL : ∀ (s : Cone (pullbackArrowDiagram A c)) (j : J),
      hl.lift (sourceCone s) ≫ (c.π.app j).left =
        (s.π.app j).left ≫ pullback.fst (A.obj j).hom (c.π.app j).right :=
    fun s j ↦ hl.fac (sourceCone s) j
  have hw : ∀ s : Cone (pullbackArrowDiagram A c),
      hl.lift (sourceCone s) ≫ c.pt.hom = s.pt.hom := fun s ↦
    extR _ _ fun j ↦ arrowBaseChange_structure A c (s.π.app j).left (hl.lift (sourceCone s))
      s.pt.hom (facL s j) (Over.w (s.π.app j))
  exact
    { lift s := Over.homMk (hl.lift (sourceCone s)) (hw s)
      fac s j := Over.OverMorphism.ext <| arrowBaseChangeLeg_fac A c (s.π.app j).left
        (hl.lift (sourceCone s)) s.pt.hom (facL s j) (Over.w (s.π.app j)) (hw s)
      uniq s m hm := Over.OverMorphism.ext <| extL _ _ fun j ↦ arrowBaseChangeLeg_uniq A c
        (s.π.app j).left (hl.lift (sourceCone s)) m.left (facL s j)
        (congrArg Over.Hom.left (hm j)) }

/-- The source of the vertex of a cone of arrows with limiting projections is, over the target, a
retract of a stage of the base-changed system, when the arrows of the system are of finite
presentation, the vertex is of finite presentation with quasi-compact quasi-separated target, and
the transition morphisms of the sources and the target legs are affine. -/
theorem exists_retract_pullbackArrowDiagram {J : Type u} [Category.{u} J] [IsCofiltered J]
    [EssentiallySmall.{u} J] (A : J ⥤ Arrow Scheme.{u}) (c : Cone A)
    (hl : IsLimit (Arrow.leftFunc.mapCone c)) (hr : IsLimit (Arrow.rightFunc.mapCone c))
    (hA : ∀ j, FinitePresentation (A.obj j).hom) [LocallyOfFinitePresentation c.pt.hom]
    [CompactSpace c.pt.right] [QuasiSeparatedSpace c.pt.right]
    [∀ j, IsAffineHom (c.π.app j).right] [∀ {j k : J} (e : j ⟶ k), IsAffineHom (A.map e).left] :
    ∃ (j : J) (s : Over.mk c.pt.hom ⟶ (pullbackArrowDiagram A c).obj j)
      (r : (pullbackArrowDiagram A c).obj j ⟶ Over.mk c.pt.hom), s ≫ r = 𝟙 _ := by
  let E := pullbackArrowDiagram A c
  let B := E ⋙ Over.forget c.pt.right
  have hE (j : J) : FinitePresentation (E.obj j).hom :=
    finitePresentation_overPullbackObj (c.π.app j).right (Over.mk (A.obj j).hom) (hA j)
  have hB (j : J) := compactSpace_and_quasiSeparatedSpace_of_hom (E.obj j).hom (hE j).2
  have (j : J) : CompactSpace (B.obj j) := (hB j).1
  have (j : J) : QuasiSeparatedSpace (B.obj j) := (hB j).2
  have {j k : J} (e : j ⟶ k) : IsAffineHom (B.map e) := isAffineHom_pullbackArrowDiagram_map A c e
  have : InitiallySmall.{u} J := initiallySmall_of_essentiallySmall J
  let t : B ⟶ (Functor.const _).obj c.pt.right := {
    app j := (E.obj j).hom
    naturality := fun _ _ e ↦ (Over.w (E.map e)).trans (Category.comp_id _).symm }
  obtain ⟨j, g, hg, hg'⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall B
      ((Over.forget c.pt.right).mapCone (pullbackArrowCone A c)) t c.pt.hom
      (isLimitOfPreserves _ (pullbackArrowConeIsLimit A c hl hr)) (𝟙 c.pt.left)
      (by
        ext k
        exact (arrowBaseChangeLeg_snd A c k).trans (Category.id_comp c.pt.hom).symm)
  exact ⟨j, (pullbackArrowCone A c).π.app j, Over.homMk g hg', Over.OverMorphism.ext hg⟩

/-- A scheme over the limit that is a retract of the base change, along a morphism from the limit,
of a morphism between schemes of finite type over the terminal scheme is the base change of a scheme
of finite presentation over some stage. -/
theorem exists_model_of_retract_of_finiteType {I : Type v} [Category.{w} I] [IsCofiltered I]
    [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)] (X : Over c.pt) {Z T : Scheme.{u}} (h : Z ⟶ T)
    [LocallyOfFiniteType (terminal.from Z)] [QuasiCompact (terminal.from Z)]
    [LocallyOfFiniteType (terminal.from T)] [QuasiCompact (terminal.from T)] (a : c.pt ⟶ T)
    (s : X ⟶ (Over.pullback a).obj (Over.mk h)) (r : (Over.pullback a).obj (Over.mk h) ⟶ X)
    (hsr : s ≫ r = 𝟙 X) :
    ∃ (i : I) (Xᵢ : Over (D.obj i)),
      FinitePresentation Xᵢ.hom ∧ Nonempty (X ≅ (Over.pullback (c.π.app i)).obj Xᵢ) := by
  have : InitiallySmall.{u} I := initiallySmall_of_essentiallySmall I
  have : LocallyOfFinitePresentation (terminal.from T) :=
    finiteTypeStage_locallyFinitePresentation _
  obtain ⟨i, f, hf, -⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall D c
      (NatTrans.mk (fun k ↦ terminal.from (D.obj k))) (terminal.from T) hc a (by ext; simp)
  let η := overPullbackCompIso f (c.π.app i) a hf (Over.mk h)
  exact exists_model_of_retract D c hc X i _
    (finitePresentation_overPullbackObj f _ (finitePresentation_of_finiteType_over_terminal h))
    (s ≫ η.inv) (η.hom ≫ r) (by simpa using hsr)

/-! ### Models over a stage -/

/-- A scheme of finite presentation over the limit of a cofiltered system of quasi-compact and
quasi-separated schemes with affine transition morphisms is the base change of one over some
stage. -/
@[stacks 01ZM "part (1)",
  sga "3 VIB 10.0" "(ii)",
  sga "4 VII 5.2" "(b)",
  sga "4 VII 5.3" "essential surjectivity",
  ega "IV 8.1.1" "more general",
  ega "IV 8.8.2" "(ii)",
  ega "IV 8.8.3" "essential surjectivity"]
theorem exists_model_of_finitePresentation {I : Type v} [Category.{w} I] [IsCofiltered I]
    [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)] (X : Over c.pt) (hX : FinitePresentation X.hom) :
    ∃ (i : I) (Xᵢ : Over (D.obj i)),
      FinitePresentation Xᵢ.hom ∧ Nonempty (X ≅ (Over.pullback (c.π.app i)).obj Xᵢ) := by
  have (i : I) : IsAffineHom (c.π.app i) := EventualLimit.isAffineHom_π_app D c hc i
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨hc₁, hc₂⟩ : CompactSpace c.pt ∧ QuasiSeparatedSpace c.pt :=
    compactSpace_and_quasiSeparatedSpace_of_hom (c.π.app i₀) ⟨inferInstance, inferInstance⟩
  have : LocallyOfFinitePresentation X.hom := hX.1
  obtain ⟨hX₁, hX₂⟩ := compactSpace_and_quasiSeparatedSpace_of_hom X.hom hX.2
  obtain ⟨J, _, _, _, A, p, hlft, hrft, haff, ⟨hl⟩, ⟨hr⟩⟩ :=
    exists_isLimit_projections_finiteType_arrow X.hom
  let d : Cone A := ⟨_, p⟩
  have : CompactSpace d.pt.right := inferInstanceAs (CompactSpace c.pt)
  have : QuasiSeparatedSpace d.pt.right := inferInstanceAs (QuasiSeparatedSpace c.pt)
  have : LocallyOfFinitePresentation d.pt.hom := hX.1
  have (j : Jᵒᵖ) : LocallyOfFiniteType (terminal.from (A.obj j).left) := (hlft j).1
  have (j : Jᵒᵖ) : QuasiCompact (terminal.from (A.obj j).left) := (hlft j).2
  have (j : Jᵒᵖ) : LocallyOfFiniteType (terminal.from (A.obj j).right) := (hrft j).1
  have (j : Jᵒᵖ) : QuasiCompact (terminal.from (A.obj j).right) := (hrft j).2
  have {j k : Jᵒᵖ} (e : j ⟶ k) : IsAffineHom ((A ⋙ Arrow.rightFunc).map e) := (haff e).2
  have (j : Jᵒᵖ) : IsAffineHom (d.π.app j).right :=
    isAffineHom_π_app (A ⋙ Arrow.rightFunc) (Arrow.rightFunc.mapCone d) hr j
  have {j k : Jᵒᵖ} (e : j ⟶ k) : IsAffineHom (A.map e).left := (haff e).1
  -- Finite presentation of `X` factors the identity through a stage: `X` is a retract.
  obtain ⟨j, s, r, hsr⟩ := exists_retract_pullbackArrowDiagram A d hl hr fun j ↦
    finitePresentation_of_finiteType_over_terminal (A.obj j).hom
  -- Move the target stage of the approximating system to a stage of the given system.
  exact exists_model_of_retract_of_finiteType D c hc X (A.obj j).hom (d.π.app j).right s r hsr

/-- A morphism of finite presentation to a cofiltered limit of quasi-compact, quasi-separated
schemes with affine transition morphisms is the base change of one to a stage. -/
theorem exists_isPullback_of_finitePresentation {I : Type v} [Category.{w} I] [IsCofiltered I]
    [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)] {X : Scheme.{u}} (f : X ⟶ c.pt)
    (hf : FinitePresentation f) :
    ∃ (i : I) (Y : Scheme.{u}) (p : Y ⟶ D.obj i) (g : X ⟶ Y),
      FinitePresentation p ∧ IsPullback g f p (c.π.app i) := by
  obtain ⟨i, Y, hY, ⟨e⟩⟩ := exists_model_of_finitePresentation D c hc (Over.mk f) hf
  have hw : e.hom.left ≫ pullback.snd Y.hom (c.π.app i) = f := Over.w e.hom
  refine ⟨i, Y.left, Y.hom, e.hom.left ≫ pullback.fst Y.hom (c.π.app i), hY,
    IsPullback.of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso e) rfl hw⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hw]

end AlgebraicGeometry.LimitFPObjectDescent

end

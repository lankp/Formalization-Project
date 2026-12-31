/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Affine

/-!
# Flat morphisms descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of schemes with affine transition morphisms. A
morphism over one stage which is locally of finite presentation and becomes flat over the limit is
flat after base change to some later stage.

## Main results

* `AlgebraicGeometry.exists_flat_baseChange_of_limitBaseChange`: the statement above.

## References

* [Stacks Project, Tag 04AI](https://stacks.math.columbia.edu/tag/04AI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w v u

namespace AlgebraicGeometry

/-! ### Flatness on affine charts -/

/-- A morphism of affine schemes with flat map on global sections is flat. -/
private lemma flat_of_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine X] [IsAffine Y]
    (hf : f.appTop.hom.Flat) : Flat f :=
  (HasRingHomProperty.iff_of_isAffine (P := @Flat)).2 hf

/-- Local finite presentation passes to the maps in the base-change diagram. -/
@[ega "IV 21.15.9" "partial"]
private lemma locallyOfFinitePresentation_baseChangeMap {S T : Scheme.{u}} (g : T ⟶ S)
    (X Y : Over S) (f : X ⟶ Y) [LocallyOfFinitePresentation f.left] :
    LocallyOfFinitePresentation (baseChangeMap g X Y f) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (baseChangeMap_isPullback g X Y f).flip inferInstance

/-! ### Directed colimits of rings -/

/-- A functor from a preorder to commutative rings gives a directed system. -/
private lemma directedSystem_of_commRingCat_functor {ι : Type v} [Preorder ι]
    (F : ι ⥤ CommRingCat.{u}) :
    DirectedSystem (fun i ↦ (F.obj i : Type u)) (fun _ _ h ↦ (F.map (homOfLE h)).hom) := by
  constructor
  · intro i x
    simp
  · intro k j i hij hjk x
    exact congrArg (fun f : F.obj i ⟶ F.obj k ↦ f.hom x)
      (by simpa using (F.map_comp (homOfLE hij) (homOfLE hjk)).symm)

/-- A directed system of finitely presented ring maps whose squares are pushouts and whose colimit
is flat is eventually flat. -/
private lemma eventually_flat_ring_of_directed {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FinitePresentation R S] [Module.Flat R S]
    {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {A B : ι → Type u} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)] [∀ i, Algebra (A i) (B i)]
    (a : ∀ i j, i ≤ j → A i →+* A j) (b : ∀ i j, i ≤ j → B i →+* B j)
    [DirectedSystem A fun i j h ↦ a i j h] [DirectedSystem B fun i j h ↦ b i j h]
    (hab : ∀ i j (h : i ≤ j),
      (b i j h).comp (algebraMap (A i) (B i)) = (algebraMap (A j) (B j)).comp (a i j h))
    (ρ : ∀ i, A i →+* R) (σ : ∀ i, B i →+* S)
    (hρ : ∀ i j (h : i ≤ j) x, ρ j (a i j h x) = ρ i x)
    (hσ : ∀ i j (h : i ≤ j) x, σ j (b i j h x) = σ i x)
    (hρσ : ∀ i, (σ i).comp (algebraMap (A i) (B i)) = (algebraMap R S).comp (ρ i))
    (hρs : ∀ r, ∃ i x, ρ i x = r)
    (hρz : ∀ i x, ρ i x = 0 → ∃ j, ∃ h : i ≤ j, a i j h x = 0)
    (hσs : ∀ s, ∃ i x, σ i x = s)
    (hσz : ∀ i x, σ i x = 0 → ∃ j, ∃ h : i ≤ j, b i j h x = 0)
    (hpush : ∀ i j (h : i ≤ j),
      IsPushout (CommRingCat.ofHom (a i j h)) (CommRingCat.ofHom (algebraMap (A i) (B i)))
        (CommRingCat.ofHom (algebraMap (A j) (B j))) (CommRingCat.ofHom (b i j h)))
    (hfp : ∀ i, Algebra.FinitePresentation (A i) (B i)) :
    ∃ i, ∀ j, i ≤ j → (algebraMap (A j) (B j)).Flat := by
  let n (i j : ι) (h : i ≤ j) : B i →ₛₗ[b i j h] B j := (b i j h).toSemilinearMap
  have : DirectedSystem B (fun i j h ↦ n i j h) :=
    ⟨fun _ x ↦ DirectedSystem.map_self' b x,
      fun _ _ _ hij hjk x ↦ DirectedSystem.map_map' b hij hjk x⟩
  have hbc : ∀ i j (h : i ≤ j),
      let := Module.Flat.DirectedModel.stageAlgebra b h
      let := Module.compHom (B j) (b i j h)
      have : IsScalarTower (B i) (B j) (B j) := .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange (B j) (Module.Flat.DirectedModel.transLinear b n h) := by
    intro i j h
    let : Algebra (B i) (B j) := (b i j h).toAlgebra
    change IsBaseChange (B j) (Algebra.linearMap (B i) (B j))
    exact IsBaseChange.linearMap (B i) (B j)
  obtain ⟨i, hi⟩ := Module.Flat.eventually_flat_of_directed (R := R) (S := S) S
    a b n hab ρ σ (fun i ↦ (σ i).toSemilinearMap)
    hρ hσ hσ hρσ hρs hρz hσs hσz hσs hσz hpush hbc hfp (fun _ ↦ inferInstance)
  refine ⟨i, fun j hij ↦ ?_⟩
  have hm : Module.compHom (B j) (algebraMap (A j) (B j)) =
      (inferInstance : Module (A j) (B j)) := by
    apply Module.ext'
    intro x y
    change (algebraMap (A j) (B j)) x * y = x • y
    rw [Algebra.smul_def]
  have hj := hi j hij
  rw [hm] at hj
  exact (RingHom.flat_algebraMap_iff).2 hj

/-- A diagram of finitely presented ring maps with pushout transition squares is eventually flat
when its colimit map is flat. -/
private lemma eventually_flat_of_ring_cocones {α : Type u} [PartialOrder α]
    [IsDirected α (· ≤ ·)] [Nonempty α] (A B : α ⥤ CommRingCat.{u}) (τ : A ⟶ B)
    (cA : Cocone A) (cB : Cocone B) (hcA : IsColimit cA) (hcB : IsColimit cB)
    (φ : cA.pt ⟶ cB.pt) (hφ : ∀ i, τ.app i ≫ cB.ι.app i = cA.ι.app i ≫ φ)
    (hfp : φ.hom.FinitePresentation) (hflat : φ.hom.Flat)
    (hfpStage : ∀ i, (τ.app i).hom.FinitePresentation)
    (hpush : ∀ i j (h : i ≤ j),
      IsPushout (A.map (homOfLE h)) (τ.app i) (τ.app j) (B.map (homOfLE h))) :
    ∃ i, ∀ j, i ≤ j → (τ.app j).hom.Flat := by
  let : Algebra cA.pt cB.pt := φ.hom.toAlgebra
  let (i : α) : Algebra (A.obj i) (B.obj i) := (τ.app i).hom.toAlgebra
  have : Algebra.FinitePresentation cA.pt cB.pt := hfp
  have : Module.Flat cA.pt cB.pt := (RingHom.flat_algebraMap_iff).mp hflat
  let a (i j : α) (h : i ≤ j) : A.obj i →+* A.obj j := (A.map (homOfLE h)).hom
  let b (i j : α) (h : i ≤ j) : B.obj i →+* B.obj j := (B.map (homOfLE h)).hom
  have : DirectedSystem (fun i ↦ (A.obj i : Type u)) (fun i j h ↦ a i j h) :=
    directedSystem_of_commRingCat_functor A
  have : DirectedSystem (fun i ↦ (B.obj i : Type u)) (fun i j h ↦ b i j h) :=
    directedSystem_of_commRingCat_functor B
  have hab : ∀ i j (h : i ≤ j),
      (b i j h).comp (algebraMap (A.obj i) (B.obj i)) =
        (algebraMap (A.obj j) (B.obj j)).comp (a i j h) := fun i j h ↦
    congrArg CommRingCat.Hom.hom (τ.naturality (homOfLE h)).symm
  let ρ (i : α) : A.obj i →+* cA.pt := (cA.ι.app i).hom
  let σ (i : α) : B.obj i →+* cB.pt := (cB.ι.app i).hom
  have hρ : ∀ i j (h : i ≤ j) x, ρ j (a i j h x) = ρ i x := by simp [ρ, a]
  have hσ : ∀ i j (h : i ≤ j) x, σ j (b i j h x) = σ i x := by simp [σ, b]
  have hρσ : ∀ i, (σ i).comp (algebraMap (A.obj i) (B.obj i)) =
      (algebraMap cA.pt cB.pt).comp (ρ i) := fun i ↦ congrArg CommRingCat.Hom.hom (hφ i)
  exact eventually_flat_ring_of_directed a b hab ρ σ hρ hσ hρσ
    (ring_colimit_surjective A cA hcA) (ring_colimit_eventually_zero A cA hcA)
    (ring_colimit_surjective B cB hcB) (ring_colimit_eventually_zero B cB hcB) hpush hfpStage

/-! ### The affine case -/

/-- A morphism of affine schemes over a stage, locally of finite presentation, which becomes flat
over the limit is flat at some later stage. -/
private lemma exists_flat_affine_baseChange {I : Type v} [Category.{w} I] [EssentiallySmall.{u} I]
    [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) (i₀ : I)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (X Y : Over (D.obj i₀)) [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y)
    [LocallyOfFinitePresentation f.left]
    [Flat ((Over.pullback (c.π.app i₀)).map f).left] :
    ∃ (i : I) (g : i ⟶ i₀), Flat ((Over.pullback (D.map g)).map f).left := by
  obtain ⟨α, _, _, _, e, he⟩ := exists_directed_cofinal_over (I := I) i₀
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsAffineHom (c.π.app i₀) := EventualLimit.isAffineHom_π_app D c hc i₀
  have hfp {T : Scheme.{u}} (g : T ⟶ D.obj i₀) [IsAffineHom g] :
      (baseChangeMap g X Y f).appTop.hom.FinitePresentation :=
    have := locallyOfFinitePresentation_baseChangeMap g X Y f
    Scheme.Hom.finitePresentation_appTop _
  obtain ⟨hX⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i₀ X e
  obtain ⟨hY⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i₀ Y e
  obtain ⟨a, ha⟩ := eventually_flat_of_ring_cocones _ _
    (Functor.whiskerLeft e
      (Functor.whiskerRight (NatTrans.op (baseChangeDiagramMap D i₀ f)) Scheme.Γ)) _ _ hY hX
    (baseChangeMap (c.π.app i₀) X Y f).appTop
    (fun a ↦ congrArg (fun q : (baseChangeCone D c i₀ X).pt ⟶
        (baseChangeDiagram D i₀ Y).obj (e.obj a).unop ↦ q.appTop)
      (baseChangeCone_π_isPullback D i₀ f c (e.obj a).unop).w)
    (hfp _) ((HasRingHomProperty.iff_of_isAffine (P := @Flat)).1
      ((baseChangeMap_prop_iff @Flat (c.π.app i₀) X Y f).2 inferInstance))
    (fun a ↦ hfp (D.map (e.obj a).unop.hom))
    (fun a b h ↦ isPushout_sections_baseChangeDiagramMap D i₀ f (e.map (homOfLE h)))
  exact ⟨_, (e.obj a).unop.hom, (baseChangeMap_prop_iff @Flat _ X Y f).1
    (flat_of_appTop _ (ha a le_rfl))⟩

/-! ### Descending flatness -/

/-- A morphism locally of finite presentation over a stage which becomes flat over the inverse limit
is flat at some later stage. -/
@[stacks 04AI]
lemma exists_flat_baseChange_of_limitBaseChange
    {I : Type v} [Category.{w} I] [EssentiallySmall.{u} I]
    (D : Functor I Scheme.{u}) (c : Cone D) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [IsCofiltered I]
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFinitePresentation f₀.left]
    (hc : IsLimit c)
    [Flat ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (g : i ⟶ i₀), Flat ((Over.pullback (D.map g)).map f₀).left := by
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.HasOfPostcompProperty
      (@Flat : MorphismProperty Scheme.{u}) @IsOpenImmersion :=
    hasOfPostcompProperty_isOpenImmersion_of_morphismRestrict _
      (fun g _ (_ : Flat g) ↦ inferInstance)
  have : MorphismProperty.HasOfPostcompProperty
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) @IsOpenImmersion :=
    hasOfPostcompProperty_isOpenImmersion_of_morphismRestrict _
      (fun g _ (_ : LocallyOfFinitePresentation g) ↦ inferInstance)
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  exact exists_prop_overPullback_of_affine @Flat @LocallyOfFinitePresentation D c i₀
    (fun X Y f _ _ _ _ ↦ exists_flat_affine_baseChange D c hc i₀ X Y f) f₀ inferInstance
    inferInstance

end AlgebraicGeometry

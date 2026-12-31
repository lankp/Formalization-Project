/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/FunctorialResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Preliminaries.Injectives.KInjective.Criterion
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
import Preliminaries.Injectives.KInjective.Enlargement
import Preliminaries.MoreOnAlgebra.QuasiIsoColimit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Functorial K-injective resolutions

## Main definitions

* `DCAG.Injectives.FunctorialKInjectiveResolution`: a functorial K-injective resolution of complexes
  with injective terms.
* `DCAG.Injectives.kInjectiveResolutionFunctor`, `DCAG.Injectives.kInjectiveResolutionInclusion`: a
  chosen one in a Grothendieck abelian category.

## Main results

* `DCAG.Injectives.exists_functorial_quasiIso_isKInjective`: a Grothendieck abelian category has
  functorial K-injective resolutions.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open CategoryTheory Limits SmallObject
open scoped ZeroObject

universe t w v u

namespace DCAG.Injectives

/-! ### Transfinite iteration of a functor under the identity -/

section Iteration

variable {D : Type*} [Category D] [HasColimitsOfSize.{w, w} D] {F : D ⥤ D} (η : 𝟭 D ⟶ F)
  {A : Type*} [Category A] (E : D ⥤ A) [PreservesColimitsOfSize.{w, w} E]
  (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- If the images under `E` of the morphisms `X ⟶ F(X)` have a property `W`, then the image of the
inclusion into the transfinite iterate of `F` is a transfinite composition of morphisms with `W`. -/
private noncomputable def transfiniteCompositionIteration (W : MorphismProperty A)
    (hη : ∀ X, W (E.map (η.app X))) (X : D) :
    W.TransfiniteCompositionOfShape J (E.map (((SuccStruct.ofNatTrans η).ιIteration J).app X)) :=
  have : PreservesWellOrderContinuousOfShape J E := ⟨fun _ _ ↦ inferInstance⟩
  (((SuccStruct.ofNatTrans η).transfiniteCompositionOfShapeιIteration J).ofLE
    (W' := (W.inverseImage E).inverseImage ((evaluation D D).obj X))
    ((MorphismProperty.ofHoms_le_iff _ _).2 fun G ↦ hη (G.obj X))).map.map

/-- A morphism from an object with fewer than `κ` subobjects to the transfinite iterate of `F` along
a `κ`-filtered order factors through `Z ⟶ F(Z)` for some `Z`. -/
private lemma exists_eq_comp_map_app [Abelian A] [IsGrothendieckAbelian.{w} A] [NoMaxOrder J]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hη : ∀ X, Mono (E.map (η.app X))) {X : D} {B : A} (hB : HasCardinalLT (Subobject B) κ)
    (f : B ⟶ E.obj (((SuccStruct.ofNatTrans η).iteration J).obj X)) :
    ∃ (Z : D) (g : B ⟶ E.obj Z) (r : F.obj Z ⟶ ((SuccStruct.ofNatTrans η).iteration J).obj X),
      f = g ≫ E.map (η.app Z) ≫ E.map r := by
  let S := SuccStruct.ofNatTrans η
  let E' := (evaluation D D).obj X ⋙ E
  let c := E'.mapCocone (S.iterationCocone J)
  let h := transfiniteCompositionIteration η E J (.monomorphisms A) hη X
  have (i j : J) (φ : i ⟶ j) : Mono ((S.iterationFunctor J ⋙ E').map φ) := h.mem_map φ
  obtain ⟨j, g, hg⟩ := IsGrothendieckAbelian.IsPresentable.surjectivity (c := c)
    (isColimitOfPreserves E' (S.isColimitIterationCocone J)) hB f
  let T := S.iterationFunctor J
  let r : F.obj ((T.obj j).obj X) ⟶ (S.iteration J).obj X :=
    ((S.iterationFunctorObjSuccIso j (not_isMax j)).inv ≫
      (S.iterationCocone J).ι.app (Order.succ j)).app X
  have hr : ((S.iterationCocone J).ι.app j).app X = η.app ((T.obj j).obj X) ≫ r := by
    have h₁ := (S.iterationCocone J).w (homOfLE (Order.le_succ j))
    rw [S.iterationFunctor_map_succ j (not_isMax j), Category.assoc] at h₁
    exact (congrArg (NatTrans.app · X) h₁).symm
  exact ⟨_, g, r, hg.trans (congrArg (g ≫ ·) ((congrArg E.map hr).trans (E.map_comp _ _)))⟩

end Iteration

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A functorial K-injective resolution: an endofunctor `F` of the category of complexes and natural
quasi-isomorphisms `M ⟶ F(M)`, monomorphisms in every degree, such that `F(M)` is K-injective with
injective terms. -/
structure FunctorialKInjectiveResolution where
  /-- The functor `F`. -/
  functor : CochainComplex C ℤ ⥤ CochainComplex C ℤ
  /-- The natural morphism `M ⟶ F(M)`. -/
  inclusion : Functor.id (CochainComplex C ℤ) ⟶ functor
  /-- It is a quasi-isomorphism. -/
  quasiIso (M : CochainComplex C ℤ) : QuasiIso (inclusion.app M)
  /-- It is a monomorphism in every degree. -/
  mono_f (M : CochainComplex C ℤ) (n : ℤ) : Mono ((inclusion.app M).f n)
  /-- The terms of `F(M)` are injective. -/
  injective (M : CochainComplex C ℤ) (n : ℤ) : Injective ((functor.obj M).X n)
  /-- The complex `F(M)` is K-injective. -/
  isKInjective (M : CochainComplex C ℤ) : (functor.obj M).IsKInjective

variable [IsGrothendieckAbelian.{w} C]

/-! ### Complexes of bounded size -/

/-- A complex whose terms have at most `κ` subobjects has at most `κ ^ ℤ` subobjects. -/
private lemma mk_subobject_le (K : CochainComplex C ℤ) (κ : Cardinal.{w})
    (hK : ∀ n : ℤ, Cardinal.mk (Shrink.{w} (Subobject (K.X n))) ≤ κ) :
    Cardinal.mk (Shrink.{w} (Subobject K)) ≤ Cardinal.prod (fun _ : ℤ ↦ κ) := by
  let φ (S : Subobject K) (n : ℤ) : Subobject (K.X n) := .mk (S.arrow.f n)
  have hle {S T : Subobject K} (h : φ S = φ T) : S ≤ T := by
    have w : S.arrow ≫ cokernel.π T.arrow = 0 := by
      ext n
      have hw : T.arrow.f n ≫ (cokernel.π T.arrow).f n = 0 :=
        congrArg (HomologicalComplex.Hom.f · n) (cokernel.condition T.arrow)
      rw [HomologicalComplex.comp_f, ← Subobject.ofMkLEMk_comp (congrFun h n).le, Category.assoc,
        hw, comp_zero, HomologicalComplex.zero_f]
    exact Subobject.le_of_comm (Abelian.monoLift _ _ w) (Abelian.monoLift_comp _ _ w)
  have hφ : Function.Injective φ := fun S T h ↦ le_antisymm (hle h) (hle h.symm)
  refine (Cardinal.mk_le_of_injective (β := ∀ n, Shrink.{w} (Subobject (K.X n)))
    (f := fun S n ↦ equivShrink _ (φ ((equivShrink _).symm S) n)) fun S T h ↦ ?_).trans
      ((Cardinal.mk_pi _).le.trans (Cardinal.prod_le_prod _ _ hK))
  exact (equivShrink _).symm.injective
    (hφ (funext fun n ↦ (equivShrink _).injective (congrFun h n)))

/-- The complexes whose terms have at most `κ` subobjects form an essentially small class. -/
private lemma essentiallySmall_forall_mk_subobject_le (κ : Cardinal.{w}) :
    ObjectProperty.EssentiallySmall.{w} fun K : CochainComplex C ℤ ↦
      ∀ n : ℤ, Cardinal.mk (Shrink.{w} (Subobject (K.X n))) ≤ κ := by
  have := essentiallySmall_subobject_cardinality_le.{w} (C := CochainComplex C ℤ)
    (Cardinal.prod (fun _ : ℤ ↦ κ))
  refine .of_le (Q := fun K ↦ Cardinal.lift.{w} (Cardinal.mk (Subobject K)) ≤
    Cardinal.lift.{max u v} (Cardinal.prod (fun _ : ℤ ↦ κ))) fun K hK ↦ ?_
  beta_reduce
  rw [← Cardinal.lift_mk_shrink.{max u v, w, 0} (Subobject K)]
  exact Cardinal.lift_le.2 (mk_subobject_le C K κ hK)

/-! ### Attaching cones -/

section Attaching

variable {C} {I : Type*} (K : I → CochainComplex C ℤ)

/-- The morphisms from the complexes `K i` to the mapping cones of their identities. -/
private noncomputable abbrev coneι (i : I) : K i ⟶ CochainComplex.mappingCone (𝟙 (K i)) :=
  CochainComplex.mappingCone.inr (𝟙 (K i))

private instance (i : I) : Mono (coneι K i) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    mono_of_mono_fac (CochainComplex.mappingCone.inr_f_snd_v (𝟙 (K i)) n)

omit [IsGrothendieckAbelian.{w} C] in
private lemma quasiIso_coneι {i : I} (hK : (K i).Acyclic) : QuasiIso (coneι K i) := by
  have h := acyclic_of_homotopy_id_zero _ (CochainComplex.mappingCone.homotopyToZeroOfId (K i))
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 ⟨0, ?_, ?_⟩⟩
  · exact (hK n).isZero_homology.eq_of_src _ _
  · exact (h n).isZero_homology.eq_of_src _ _

variable [Small.{w} I] (X : CochainComplex C ℤ)

private instance {S : CochainComplex C ℤ} (π : X ⟶ S) (A : Type*) [Category A]
    [HasColimitsOfSize.{w, w} A] :
    HasColimitsOfShape (Discrete (FunctorObjIndex (coneι K) π)) A :=
  .of_small _ _

private instance {S : CochainComplex C ℤ} (π : X ⟶ S) (A : Type*) [Category A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    HasExactColimitsOfShape (Discrete (FunctorObjIndex (coneι K) π)) A :=
  have : HasExactColimitsOfShape (Discrete (Shrink.{w} (FunctorObjIndex (coneι K) π))) A :=
    AB4OfSize.ofShape _
  .of_domain_equivalence _ (Discrete.equivalence (equivShrink.{w} _)).symm

variable (C) in
/-- The functor that sends a complex `X` to the morphism `X ⟶ 0`. -/
private noncomputable abbrev toZeroArrow : CochainComplex C ℤ ⥤ Arrow (CochainComplex C ℤ) :=
  FunctorialEmbedding.zeroArrowFunctor _

/-- The functor that attaches to a complex `X` the mapping cone of the identity of `K i` along every
morphism `K i ⟶ X`. -/
private noncomputable def attachCones : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  toZeroArrow C ⋙ SmallObject.functor (coneι K) ⋙ Arrow.leftFunc

/-- The natural morphism from a complex to the complex with the mapping cones attached. -/
private noncomputable def attachConesι : 𝟭 (CochainComplex C ℤ) ⟶ attachCones K where
  app X := ιFunctorObj (coneι K) ((toZeroArrow C).obj X).hom
  naturality _ _ f := (ιFunctorObj_naturality (coneι K) ((toZeroArrow C).map f)).symm

private instance : Mono (functorObjLeft (coneι K) ((toZeroArrow C).obj X).hom) :=
  inferInstance

private instance : Mono ((attachConesι K).app X) :=
  inferInstanceAs (Mono (pushout.inl (functorObjTop (coneι K) ((toZeroArrow C).obj X).hom)
    (functorObjLeft (coneι K) _)))

private lemma quasiIso_attachConesι (hK : ∀ i, (K i).Acyclic) :
    QuasiIso ((attachConesι K).app X) := by
  let l := functorObjLeft (coneι K) ((toZeroArrow C).obj X).hom
  let ι := ιFunctorObj (coneι K) ((toZeroArrow C).obj X).hom
  have : Mono ι := inferInstanceAs (Mono ((attachConesι K).app X))
  have hl : QuasiIso l := HomologyColimit.quasiIso_colimMap _ fun j ↦ quasiIso_coneι K (hK j.as.i)
  have hl' : (cokernel l).Acyclic := ShortComplex.ShortExact.acyclic_X₃
    (S := .mk l (cokernel.π l) (cokernel.condition l))
    (.mk' (ShortComplex.exact_cokernel l) inferInstance inferInstance) hl
  have h := (functorObj_isPushout (coneι K) ((toZeroArrow C).obj X).hom).flip
  have := isIso_cokernel_map_of_isPushout h
  refine quasiIso_of_shortExact_of_acyclic_X₃ (S := .mk ι (cokernel.π ι) (cokernel.condition ι))
    (.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance) fun n ↦ (hl' n).of_iso ?_
  exact asIso (cokernel.map _ _ _ _ h.w)

private lemma nonempty_homotopy_comp_attachConesι {i : I} (f : K i ⟶ X) :
    Nonempty (Homotopy (f ≫ (attachConesι K).app X) 0) := by
  obtain ⟨l, hl, -⟩ := ιFunctorObj_extension (coneι K) (πX := ((toZeroArrow C).obj X).hom) f 0
    ⟨(isZero_zero _).eq_of_tgt _ _⟩
  have h := CochainComplex.mappingCone.homotopyToZeroOfId (K i)
  exact ⟨(Homotopy.ofEq (by rw [Category.comp_id]; exact hl.symm)).trans
    (((h.compLeft (coneι K i)).compRight l).trans
      (.ofEq (by rw [comp_zero, zero_comp]; rfl)))⟩

end Attaching

/-! ### The resolution -/

section Terms

variable {C} {F : CochainComplex C ℤ ⥤ CochainComplex C ℤ} (η : 𝟭 _ ⟶ F)
  (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J]

private instance (n : ℤ) :
    PreservesColimitsOfSize.{w, w} (HomologicalComplex.eval C (ComplexShape.up ℤ) n) :=
  ⟨inferInstance⟩

omit [NoMaxOrder J] in
/-- If every `X ⟶ F X` is a monomorphism, then so is `X ⟶ F^J X` in every degree. -/
private lemma mono_ιIteration_f [∀ X, Mono (η.app X)] (X : CochainComplex C ℤ) (n : ℤ) :
    Mono ((((SuccStruct.ofNatTrans η).ιIteration J).app X).f n) :=
  MorphismProperty.transfiniteCompositionsOfShape_le (.monomorphisms C) J _
    (transfiniteCompositionIteration η (HomologicalComplex.eval C (.up ℤ) n) J (.monomorphisms C)
      (fun X ↦ inferInstanceAs (Mono ((HomologicalComplex.eval C _ n).map (η.app X)))) X).mem

/-- If the morphisms `X ⟶ F(X)` are monomorphisms and factor through injective objects in every
degree, then the terms of the transfinite iterate of `F` along a long order are injective. -/
private lemma injective_iteration_X {κ : Cardinal.{w}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ : HasCardinalLT (Subobject (separator C)) κ) [∀ X, Mono (η.app X)]
    (hη : ∀ X n, ∃ (I : C) (_ : Injective I) (a : X.X n ⟶ I) (b : I ⟶ (F.obj X).X n),
      a ≫ b = (η.app X).f n) (X : CochainComplex C ℤ) (n : ℤ) :
    Injective ((((SuccStruct.ofNatTrans η).iteration J).obj X).X n) := by
  rw [injective_iff_rlp_monomorphisms_zero,
    ← IsGrothendieckAbelian.generatingMonomorphisms_rlp (isSeparator_separator C)]
  rintro _ _ _ ⟨S⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨Z, g, r, rfl⟩ :=
    exists_eq_comp_map_app η (HomologicalComplex.eval C (ComplexShape.up ℤ) n) J κ
    (fun X ↦ inferInstance) (hκ.of_injective _ (Subobject.map_obj_injective S.arrow)) f
  obtain ⟨I, _, a, b, hab⟩ := hη Z n
  refine ⟨⟨Injective.factorThru (g ≫ a) S.arrow ≫ b ≫ r.f n, ?_, (isZero_zero C).eq_of_tgt _ _⟩⟩
  exact (Injective.comp_factorThru_assoc _ _ _).trans
    ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) ((reassoc_of% hab) _)))

omit [NoMaxOrder J] in
/-- The inclusion of a complex into the transfinite iterate of `F` is a quasi-isomorphism if the
morphisms `X ⟶ F(X)` are. -/
private lemma quasiIso_ιIteration (hη : ∀ X, QuasiIso (η.app X)) (X : CochainComplex C ℤ) :
    QuasiIso (((SuccStruct.ofNatTrans η).ιIteration J).app X) := by
  have : (HomologicalComplex.quasiIso C (.up ℤ)).IsStableUnderTransfiniteCompositionOfShape J := by
    refine .of_isStableUnderColimitsOfShape fun J' _ _ _ _ ↦ ?_
    have : HasColimitsOfShape J' C := .of_small.{w, w} C J'
    exact HomologyColimit.isStableUnderColimitsOfShape_quasiIso _
  exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _
    (transfiniteCompositionIteration η (𝟭 _) J (HomologicalComplex.quasiIso C _) hη X).mem

end Terms

/-- For every cardinal `β` there is a regular cardinal `κ` such that the sets with at most `β`
elements have fewer than `κ` elements. -/
private lemma exists_isRegular_hasCardinalLT (β : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ (A : Type t) [Small.{w} A],
      Cardinal.mk (Shrink.{w} A) ≤ β → HasCardinalLT A κ :=
  ⟨Order.succ (max Cardinal.aleph0 β), Cardinal.isRegular_succ (le_max_left _ _), fun A _ h ↦
    (hasCardinalLT_iff_of_equiv (equivShrink.{w} A) _).2 ((hasCardinalLT_iff_cardinal_mk_lt _ _).2
      (Order.lt_succ_of_le (h.trans (le_max_right _ _))))⟩

/-- The morphism from `X` to a functorial injective resolution of the complex obtained from `X` by
attaching cones is a monomorphism. -/
private lemma mono_attachConesι_comp_app {I : Type*} [Small.{w} I] (K : I → CochainComplex C ℤ)
    (N : FunctorialInjectiveResolution C) (X : CochainComplex C ℤ) :
    Mono ((attachConesι K ≫ Functor.whiskerLeft (attachCones K) N.inclusion).app X) :=
  mono_comp' (inferInstanceAs (Mono ((attachConesι K).app X)))
    (HomologicalComplex.mono_of_mono_f _ (N.mono_f _))

/-- The morphism from `X` to a functorial injective resolution of the complex obtained from `X` by
attaching cones factors through an injective object in every degree. -/
private lemma exists_injective_factorization {I : Type*} [Small.{w} I]
    (K : I → CochainComplex C ℤ) (N : FunctorialInjectiveResolution C)
    (X : CochainComplex C ℤ) (n : ℤ) :
    ∃ (E : C) (_ : Injective E) (a : X.X n ⟶ E)
      (b : E ⟶ (N.functor.obj ((attachCones K).obj X)).X n),
      a ≫ b = ((attachConesι K ≫ Functor.whiskerLeft (attachCones K) N.inclusion).app X).f n :=
  have ⟨E, hE, a, b, _, hab⟩ := N.factors_through_injective_subobject ((attachCones K).obj X) n
  ⟨E, hE, ((attachConesι K).app X).f n ≫ a, b,
    (Category.assoc _ _ _).trans (congrArg (((attachConesι K).app X).f n ≫ ·) hab)⟩

/-- Let `F(X)` be a functorial injective resolution of the complex obtained from `X` by attaching
cones along the morphisms from the `K i`. A morphism from a complex isomorphic to `K i` to the
transfinite iterate of `F` is null-homotopic. -/
private lemma nonempty_homotopy_of_iteration {I : Type*} [Small.{w} I]
    {K : I → CochainComplex C ℤ}
    (N : FunctorialInjectiveResolution C) (J : Type w) [LinearOrder J]
    [OrderBot J] [SuccOrder J] [WellFoundedLT J] [NoMaxOrder J] {κ : Cardinal.{w}}
    [Fact κ.IsRegular] [IsCardinalFiltered J κ] {X M : CochainComplex C ℤ} {i : I} (e : M ≅ K i)
    (hi : HasCardinalLT (Subobject (K i)) κ)
    (f : M ⟶ ((SuccStruct.ofNatTrans (attachConesι K ≫
      Functor.whiskerLeft (attachCones K) N.inclusion)).iteration J).obj X) :
    Nonempty (Homotopy f 0) := by
  let η : 𝟭 _ ⟶ attachCones K ⋙ N.functor :=
    attachConesι K ≫ Functor.whiskerLeft (attachCones K) N.inclusion
  have hη := mono_attachConesι_comp_app C K N
  obtain ⟨Z, g, r, hg⟩ := exists_eq_comp_map_app η (𝟭 _) J κ hη hi (e.inv ≫ f)
  obtain ⟨h⟩ := nonempty_homotopy_comp_attachConesι K Z g
  have hf : f = e.hom ≫ (g ≫ (attachConesι K).app Z) ≫ N.inclusion.app _ ≫ r := by
    rw [← cancel_epi e.inv, e.inv_hom_id_assoc, hg, Category.assoc]
    exact congrArg (g ≫ ·) (Category.assoc _ _ _)
  exact ⟨(Homotopy.ofEq hf).trans (((h.compRight _).compLeft e.hom).trans (.ofEq (by simp)))⟩

/-- A Grothendieck abelian category has functorial K-injective resolutions with injective terms. -/
@[stacks 079P "existence and functoriality", sga "2 VIII 1.4" "more general"]
theorem exists_functorial_quasiIso_isKInjective : Nonempty (FunctorialKInjectiveResolution C) := by
  let κ₀ := acyclicComplexSizeBound C
  let P : ObjectProperty (CochainComplex C ℤ) := fun K ↦
    K.Acyclic ∧ ∀ n : ℤ, Cardinal.mk (Shrink.{w} (Subobject (K.X n))) ≤ κ₀
  have := essentiallySmall_forall_mk_subobject_le C κ₀
  have : ObjectProperty.EssentiallySmall.{w} P := .of_le fun K hK ↦ hK.2
  obtain ⟨Q, _, hQP, hPQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  let K : Subtype Q → CochainComplex C ℤ := Subtype.val
  let N := (exists_functorialInjectiveResolution C).some
  let η := attachConesι K ≫ Functor.whiskerLeft (attachCones K) N.inclusion
  have hη := mono_attachConesι_comp_app C K N
  obtain ⟨κ, hκ, hlt⟩ := exists_isRegular_hasCardinalLT.{max u v, w}
    (max (Cardinal.prod (fun _ : ℤ ↦ κ₀)) (Cardinal.mk (Shrink.{w} (Subobject (separator C)))))
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ.ne_zero
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let J := κ.ord.ToType
  have hinj := injective_iteration_X η J (hlt _ (le_max_right _ _))
    (exists_injective_factorization C K N)
  exact ⟨{
    functor := (SuccStruct.ofNatTrans η).iteration J
    inclusion := (SuccStruct.ofNatTrans η).ιIteration J
    quasiIso := quasiIso_ιIteration η J fun X ↦ (HomologicalComplex.quasiIso C _).comp_mem _ _
      (quasiIso_attachConesι K X fun i ↦ (hQP _ i.2).1) (N.quasiIso _)
    mono_f := mono_ιIteration_f η J
    injective := hinj
    isKInjective X := isKInjective_of_small_boundedAbove_acyclic _ (hinj X) fun M hM _ hM' f ↦
      have ⟨M', hQ, ⟨e⟩⟩ := hPQ M ⟨hM, hM'⟩
      nonempty_homotopy_of_iteration C N J (i := ⟨M', hQ⟩) e
        (hlt _ ((mk_subobject_le C M' κ₀ (hQP _ hQ).2).trans (le_max_left _ _))) f }⟩

/-- A functorial K-injective resolution in a Grothendieck abelian category. -/
noncomputable def functorialKInjectiveResolution : FunctorialKInjectiveResolution C :=
  (exists_functorial_quasiIso_isKInjective C).some

/-- The functor that sends a complex to a K-injective resolution. -/
noncomputable def kInjectiveResolutionFunctor : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (functorialKInjectiveResolution C).functor

/-- The natural morphism from a complex to its K-injective resolution. -/
noncomputable def kInjectiveResolutionInclusion :
    Functor.id (CochainComplex C ℤ) ⟶ kInjectiveResolutionFunctor C :=
  (functorialKInjectiveResolution C).inclusion

/-- The morphism from a complex to its K-injective resolution is a quasi-isomorphism. -/
@[stacks 079P "quasi-isomorphism"]
instance kInjectiveResolutionInclusion_quasiIso (M : CochainComplex C ℤ) :
    QuasiIso ((kInjectiveResolutionInclusion C).app M) :=
  (functorialKInjectiveResolution C).quasiIso M

/-- The morphism from a complex to its K-injective resolution is a monomorphism in every degree. -/
@[stacks 079P "termwise monomorphism"]
instance kInjectiveResolutionInclusion_f_mono (M : CochainComplex C ℤ) (n : ℤ) :
    Mono (((kInjectiveResolutionInclusion C).app M).f n) :=
  (functorialKInjectiveResolution C).mono_f M n

/-- The terms of the K-injective resolution are injective. -/
@[stacks 079P "injective terms"]
instance kInjectiveResolutionFunctor_obj_X_injective (M : CochainComplex C ℤ) (n : ℤ) :
    Injective (((kInjectiveResolutionFunctor C).obj M).X n) :=
  (functorialKInjectiveResolution C).injective M n

/-- The K-injective resolution is K-injective. -/
@[stacks 079P "K-injective target"]
instance kInjectiveResolutionFunctor_obj_isKInjective (M : CochainComplex C ℤ) :
    ((kInjectiveResolutionFunctor C).obj M).IsKInjective :=
  (functorialKInjectiveResolution C).isKInjective M

/-- Every complex in a Grothendieck abelian category has a quasi-isomorphism to a K-injective
complex. -/
theorem exists_quasiIso_isKInjective_of_isGrothendieckAbelian (K : CochainComplex C ℤ) :
    ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨(kInjectiveResolutionFunctor C).obj K, (kInjectiveResolutionInclusion C).app K,
    inferInstance, inferInstance⟩

end DCAG.Injectives

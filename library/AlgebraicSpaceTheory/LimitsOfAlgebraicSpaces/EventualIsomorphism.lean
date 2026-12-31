/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/EventualIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# Isomorphisms onto a directed limit of algebraic spaces

Let `X = lim Xᵢ` be a directed limit of quasi-compact algebraic spaces over a base algebraic space,
with closed immersions as transition morphisms and stages locally of finite type over the base. Let
`Y ⟶ X` be an isomorphism with `Y` locally of finite presentation over the base. Then `Y ⟶ Xᵢ` is an
isomorphism for all sufficiently large `i`.

## Main results

* `AlgebraicGeometry.Space.eventually_isIso_comp_limitπ`: let `X = lim Xᵢ` be a directed limit of
  algebraic spaces over an algebraic space `Bspace` and let `f : Y ⟶ X` be an isomorphism. If the
  `Xᵢ` are quasi-compact and locally of finite type over `Bspace`, the transition morphisms are
  closed immersions, and `Y` is locally of finite presentation over `Bspace`, then `Y ⟶ Xᵢ` is an
  isomorphism for all sufficiently large `i`.

## References

* [Stacks Project, Tag 0828](https://stacks.math.columbia.edu/tag/0828)
* [Stacks Project, Tag 081B](https://stacks.math.columbia.edu/tag/081B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe u v w

namespace AlgebraicGeometry

/-! ### Limits of systems of closed subschemes -/

/-- The closed subscheme cut out by the supremum of the ideal sheaves of a system of closed
immersions into a fixed scheme is the vertex of a cone over the system. -/
private lemma exists_cone_of_isClosedImmersion {J : Type v} [Category.{w} J]
    {U : Scheme.{u}} (D : J ⥤ Scheme.{u}) (t : D ⟶ (Functor.const J).obj U)
    (ht : ∀ j, IsClosedImmersion (t.app j)) :
    ∃ (c : Cone D) (r : c.pt ⟶ U), IsClosedImmersion r ∧
      (∀ j, c.π.app j ≫ t.app j = r) ∧ r.ker = ⨆ j, (t.app j).ker := by
  let K : U.IdealSheafData := ⨆ j, (t.app j).ker
  have hker : K.subschemeι.ker = K := Scheme.IdealSheafData.ker_subschemeι K
  have hle (j : J) : (t.app j).ker ≤ K.subschemeι.ker := by
    rw [hker]
    exact le_iSup (α := U.IdealSheafData) (fun j : J ↦ (t.app j).ker) j
  let p (j : J) : K.subscheme ⟶ D.obj j := IsClosedImmersion.lift (t.app j) K.subschemeι (hle j)
  have hp (j : J) : p j ≫ t.app j = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  refine ⟨⟨K.subscheme, ⟨p, fun i j f ↦ (cancel_mono (t.app j)).1 ?_⟩⟩, K.subschemeι,
    inferInstance, hp, hker⟩
  rw [Category.assoc, Category.assoc, t.naturality f, hp j]
  exact (Category.id_comp _).trans
    ((hp i).symm.trans ((congrArg (p i ≫ ·) (Category.comp_id _)).symm))

/-- A connected system of closed immersions into a fixed scheme has a limit, which is a closed
subscheme of that scheme cut out by the supremum of their ideal sheaves. -/
private lemma exists_isLimit_of_isClosedImmersion {J : Type v} [Category.{w} J] [IsConnected J]
    {U : Scheme.{u}} (D : J ⥤ Scheme.{u}) (t : D ⟶ (Functor.const J).obj U)
    (ht : ∀ j, IsClosedImmersion (t.app j)) :
    ∃ (c : Cone D) (r : c.pt ⟶ U),
      Nonempty (IsLimit c) ∧ IsClosedImmersion r ∧
      (∀ j, c.π.app j ≫ t.app j = r) ∧ r.ker = ⨆ j, (t.app j).ker := by
  obtain ⟨c, r, hr, hp, hker⟩ := exists_cone_of_isClosedImmersion D t ht
  let j₀ : J := Classical.arbitrary J
  have hb (s : Cone D) (j : J) : s.π.app j ≫ t.app j = s.π.app j₀ ≫ t.app j₀ :=
    nat_trans_from_is_connected (s.π ≫ t) j j₀
  have hle (s : Cone D) : r.ker ≤ (s.π.app j₀ ≫ t.app j₀).ker := by
    rw [hker]
    exact iSup_le fun j ↦ hb s j ▸ Scheme.Hom.le_ker_comp _ _
  refine ⟨c, r, ⟨{ lift := fun s ↦ IsClosedImmersion.lift r _ (hle s)
                   fac := fun s j ↦ (cancel_mono (t.app j)).1 ?_
                   uniq := fun s m hm ↦ (cancel_mono r).1 ?_ }⟩, hr, hp, hker⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hp j)).trans
      ((IsClosedImmersion.lift_fac _ _ _).trans (hb s j).symm))
  · exact (congrArg (m ≫ ·) (hp j₀).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hm j₀)).trans (IsClosedImmersion.lift_fac _ _ _).symm))

/-- The ideal of global sections cut out by a closed immersion of finite presentation into an affine
scheme is finitely generated. -/
private lemma fg_ker_ideal_top_of_locallyOfFinitePresentation {X U : Scheme.{u}} [IsAffine U]
    (r : X ⟶ U) [IsClosedImmersion r] [LocallyOfFinitePresentation r] :
    (r.ker.ideal ⟨⊤, isAffineOpen_top U⟩).FG := by
  have : IsAffine X := (IsClosedImmersion.isAffine_surjective_of_isAffine r).1
  have hs := (IsClosedImmersion.isAffine_surjective_of_isAffine r).2
  let f := r.appTop.hom
  let _ : Algebra (↑(U.presheaf.obj (op ⊤))) (↑(X.presheaf.obj (op ⊤))) := f.toAlgebra
  have : Algebra.FinitePresentation (↑(U.presheaf.obj (op ⊤))) (↑(X.presheaf.obj (op ⊤))) :=
    r.finitePresentation_appTop
  let g : (↑(U.presheaf.obj (op ⊤))) →ₐ[(↑(U.presheaf.obj (op ⊤)))]
      (↑(X.presheaf.obj (op ⊤))) := { __ := f, commutes' := fun _ ↦ rfl }
  have hf := Algebra.FinitePresentation.ker_fG_of_surjective g hs
  rw [Scheme.ker_of_isAffine]
  simpa [Scheme.IdealSheafData.ofIdealTop_ideal, g, f] using hf

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A connected system of closed subobjects of an object of the site has a limit in the site, which
is a closed subobject cut out by the supremum of their ideal sheaves. -/
private lemma exists_isLimit_site_of_isClosedImmersion {J : Type v} [Category.{w} J]
    [IsConnected J] {U : BigFppfOver B S hS} (D : J ⥤ BigFppfOver B S hS)
    (t : D ⟶ (Functor.const J).obj U)
    (ht : ∀ j, _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (t.app j))) :
    ∃ (c : Cone D) (r : c.pt ⟶ U),
      Nonempty (IsLimit c) ∧
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map r) ∧
      (∀ j, c.π.app j ≫ t.app j = r) ∧
      ((BigFppfOver.toScheme B S hS).map r).ker =
        ⨆ j, ((BigFppfOver.toScheme B S hS).map (t.app j)).ker := by
  classical
  let F := BigFppfOver.toScheme B S hS
  let ts : D ⋙ F ⟶ (Functor.const J).obj (F.obj U) :=
    { app := fun j ↦ F.map (t.app j)
      naturality := by
        intro i j f
        change F.map (D.map f) ≫ F.map (t.app j) = F.map (t.app i) ≫ 𝟙 _
        rw [← F.map_comp, Category.comp_id]
        exact congrArg F.map ((t.naturality f).trans (Category.comp_id _)) }
  obtain ⟨cs, r, ⟨hc⟩, hr, hw, hk⟩ := exists_isLimit_of_isClosedImmersion (D ⋙ F) ts ht
  have := hr
  let V : BigFppfOver B S hS :=
    Over.mk
      (ObjectProperty.homMk (X := ⟨cs.pt, Scheme.size_lt_of_isClosedImmersion r U.left.property⟩)
        (r ≫ U.hom.hom))
  let p (j : J) : V ⟶ D.obj j := Over.homMk (ObjectProperty.homMk (cs.π.app j)) (by
    apply ObjectProperty.hom_ext
    change cs.π.app j ≫ (D.obj j).hom.hom = r ≫ U.hom.hom
    rw [← hw j, Category.assoc]
    exact (congrArg (fun z ↦ cs.π.app j ≫ z.hom) (Over.w (t.app j))).symm)
  let c : Cone D :=
    { pt := V
      π := { app := p, naturality := fun _ _ f ↦ F.map_injective (cs.π.naturality f) } }
  let r' : V ⟶ U := Over.homMk (ObjectProperty.homMk r) (by rfl)
  have hc' : IsLimit (F.mapCone c) := hc
  exact ⟨c, r', ⟨isLimitOfReflects F hc'⟩, hr, fun j ↦ F.map_injective (hw j), hk⟩

/-- A system of closed immersions into a represented presheaf is, up to natural isomorphism, the
Yoneda image of a system in the site. -/
private lemma exists_siteDiagram_of_isClosedImmersion {J : Type v} [Category.{w} J]
    (U : BigFppfOver B S hS) (E : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : E ⟶ (Functor.const J).obj (yoneda.obj U))
    (ht : ∀ j, IsClosedImmersion B S hS (t.app j)) :
    ∃ (D : J ⥤ BigFppfOver B S hS) (e : D ⋙ yoneda ≅ E) (r : D ⟶ (Functor.const J).obj U),
      (∀ j, _root_.AlgebraicGeometry.IsClosedImmersion
        ((BigFppfOver.toScheme B S hS).map (r.app j))) ∧
      ∀ j, e.hom.app j ≫ t.app j = yoneda.map (r.app j) := by
  classical
  have hE (j : J) : yoneda.essImage (E.obj j) := by
    obtain ⟨V, v, a, hpb⟩ := (ht j).1 (𝟙 _)
    have : IsIso a := hpb.isIso_fst_of_isIso
    exact ⟨V, ⟨asIso a⟩⟩
  let D := Functor.essImage.liftFunctor E yoneda hE
  let e : D ⋙ yoneda ≅ E := Functor.essImage.liftFunctorCompIso E yoneda hE
  let r : D ⟶ (Functor.const J).obj U :=
    { app := fun j ↦ yoneda.preimage (e.hom.app j ≫ t.app j)
      naturality := by
        intro i j f
        apply yoneda.map_injective
        simp only [Functor.map_comp, Functor.map_preimage]
        change yoneda.map (D.map f) ≫ (e.hom.app j ≫ t.app j) =
          (e.hom.app i ≫ t.app i) ≫ yoneda.map (𝟙 U)
        rw [yoneda.map_id]
        refine Eq.trans ?_ (Category.comp_id (e.hom.app i ≫ t.app i)).symm
        calc
          _ = (yoneda.map (D.map f) ≫ e.hom.app j) ≫ t.app j := (Category.assoc _ _ _).symm
          _ = (e.hom.app i ≫ E.map f) ≫ t.app j :=
            congrArg (fun z ↦ z ≫ t.app j) (e.hom.naturality f)
          _ = e.hom.app i ≫ (E.map f ≫ t.app j) := Category.assoc _ _ _
          _ = e.hom.app i ≫ t.app i :=
            congrArg (fun z ↦ e.hom.app i ≫ z)
              ((t.naturality f).trans (Category.comp_id _)) }
  have hr (j : J) : e.hom.app j ≫ t.app j = yoneda.map (r.app j) :=
    (yoneda.map_preimage _).symm
  refine ⟨D, e, r, fun j ↦ ?_, hr⟩
  refine (ht j).2 (𝟙 _) (e.hom.app j) (r.app j) (IsPullback.of_horiz_isIso ?_)
  exact ⟨by rw [Category.comp_id]; exact hr j⟩

/-- Over an affine object of the site, a projection from the limit of a cofiltered system of closed
subobjects is an isomorphism at some stage, provided the limit is locally of finite presentation
over that object. -/
private lemma exists_isIso_π_app_of_locallyOfFinitePresentation {J : Type v} [Category.{w} J]
    [IsCofiltered J] {U : BigFppfOver B S hS} (D : J ⥤ BigFppfOver B S hS)
    (t : D ⟶ (Functor.const J).obj U)
    (ht : ∀ j, _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (t.app j)))
    (c : Cone D) (r : c.pt ⟶ U)
    (hr : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map r))
    (hw : ∀ j, c.π.app j ≫ t.app j = r)
    (hk : ((BigFppfOver.toScheme B S hS).map r).ker =
      ⨆ j, ((BigFppfOver.toScheme B S hS).map (t.app j)).ker)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hfp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map r)) :
    ∃ j, IsIso (c.π.app j) := by
  let F := BigFppfOver.toScheme B S hS
  have := hU
  have := hr
  have := hfp
  let topU : (F.obj U).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let K (j : J) : Ideal Γ(F.obj U, ⊤) := (F.map (t.app j)).ker.ideal topU
  have hle {i j : J} (f : i ⟶ j) : K j ≤ K i := by
    have he : F.map (D.map f) ≫ F.map (t.app j) = F.map (t.app i) := by
      rw [← F.map_comp]
      exact congrArg F.map ((t.naturality f).trans (Category.comp_id _))
    exact (he ▸ Scheme.Hom.le_ker_comp (F.map (D.map f)) (F.map (t.app j))) topU
  have hdir : Directed (· ≤ ·) K := fun i j ↦
    ⟨IsCofiltered.min i j, hle (IsCofiltered.minToLeft i j), hle (IsCofiltered.minToRight i j)⟩
  have htop : (F.map r).ker.ideal topU = ⨆ j, K j := by
    rw [hk, Scheme.IdealSheafData.ideal_iSup]
    exact iSup_apply
  have hfg : (⨆ j, K j).FG := htop ▸ fg_ker_ideal_top_of_locallyOfFinitePresentation (F.map r)
  have : Nonempty J := IsCofiltered.nonempty
  obtain ⟨-, ⟨j, rfl⟩, hj⟩ := (Submodule.fg_iff_compact _).mp hfg
    (Set.range K) (⨆ j, K j) (Set.range_nonempty K) hdir.directedOn_range
    (isLUB_iSup (f := K)) le_rfl
  have hj : K j = ⨆ k, K k := le_antisymm (le_iSup K j) hj
  have heq : (F.map r).ker = (F.map (t.app j)).ker :=
    Scheme.IdealSheafData.ext_of_isAffine (htop.trans hj.symm)
  have := ht j
  have : IsIso (F.map (c.π.app j)) :=
    _root_.AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq (F.map r) (F.map (t.app j)) _
      (by rw [← F.map_comp, hw]) heq
  exact ⟨j, isIso_of_reflects_iso (c.π.app j) F⟩

/-! ### Auxiliary categorical and sheaf-theoretic facts -/

/-- If every transition in a cofiltered inverse system is monic, so is each projection from its
limit. -/
private lemma mono_limitπ_of_mono_map {J : Type v} [Category.{w} J] [IsCofiltered J]
    {C : Type*} [Category C] (D : J ⥤ C) (c : Cone D) (hc : IsLimit c)
    (hmono : ∀ ⦃i j : J⦄ (f : i ⟶ j), Mono (D.map f)) (i : J) : Mono (c.π.app i) := by
  constructor
  intro T a b hab
  refine hc.hom_ext fun j ↦ ?_
  have := hmono (IsCofiltered.minToLeft i j)
  have hk : a ≫ c.π.app (IsCofiltered.min i j) = b ≫ c.π.app (IsCofiltered.min i j) := by
    apply (cancel_mono (D.map (IsCofiltered.minToLeft i j))).1
    simpa only [Category.assoc, c.w] using hab
  simpa only [← c.w (IsCofiltered.minToRight i j), Category.assoc] using
    congrArg (fun z ↦ z ≫ D.map (IsCofiltered.minToRight i j)) hk

/-- In a cofiltered inverse system with monic transitions, a projection from a cone is an
isomorphism if it is one at a later stage of the system. -/
private lemma isIso_π_app_of_mono_map {J : Type v} [Category.{w} J] {C : Type*} [Category C]
    (D : J ⥤ C) (c : Cone D) {i j : J} (f : i ⟶ j) [Mono (D.map f)] [IsIso (c.π.app j)] :
    IsIso (c.π.app i) := by
  have : IsSplitEpi (D.map f) :=
    ⟨⟨{ section_ := inv (c.π.app j) ≫ c.π.app i, id := by rw [Category.assoc, c.w, IsIso.inv_hom_id]
      }⟩⟩
  have := isIso_of_mono_of_isSplitEpi (D.map f)
  have : IsIso (c.π.app i ≫ D.map f) := by rwa [c.w]
  exact IsIso.of_isIso_comp_right (c.π.app i) (D.map f)

/-- A cartesian square remains cartesian when its corner is replaced by an isomorphic object. -/
private lemma isPullback_iso_hom_comp {C : Type*} [Category C] {P Q X Y Z : C} {p : P ⟶ X}
    {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback p q f g) (a : Q ≅ P) {q' : Q ⟶ Y}
    (w : a.hom ≫ q = q') : IsPullback (a.hom ≫ p) q' f g :=
  h.of_iso a.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← w]) (by simp)
    (by simp)

/-- A locally surjective monomorphism of sheaves of types is an isomorphism. -/
private lemma isIso_of_mono_of_isLocallySurjective {C : Type v} [Category.{w} C]
    (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf J F)
    (hG : Presheaf.IsSheaf J G) (f : F ⟶ G) (hmono : Mono f)
    (hloc : Presheaf.IsLocallySurjective J f) : IsIso f := by
  let g : (⟨F, hF⟩ : Sheaf J (Type u)) ⟶ ⟨G, hG⟩ := ObjectProperty.homMk f
  have hi : Sheaf.IsLocallyInjective g :=
    Presheaf.isLocallyInjective_of_injective J f
      (fun X ↦ (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).1 hmono X))
  have : IsIso g := (Sheaf.isLocallyBijective_iff_isIso g).1 ⟨hi, hloc⟩
  exact (sheafToPresheaf J (Type u)).map_isIso g

/-! ### Transferring atlas properties along base change -/

/-- An étale morphism of algebraic spaces from a represented presheaf has étale represented base
changes. -/
private lemma presheafEtale_of_isEtale (U : BigFppfOver B S hS)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (q : yoneda.obj U ⟶ X) (hq : IsEtale B S hS q) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q := by
  let E := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have hid : E.presheaf (𝟙 (yoneda.obj U)) := by
    refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
    intro A W g fst snd hpb
    have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
    have : IsIso snd := Yoneda.fullyFaithful.isIso_of_isIso_map snd
    change Etale ((BigFppfOver.toScheme B S hS).map snd)
    infer_instance
  exact hq U (𝟙 _) hid

/-- A represented pullback of a surjective étale chart is again surjective and étale. -/
private lemma presheafSurjective_and_presheafEtale_of_isPullback
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : X ⟶ Y)
    (U V : BigFppfOver B S hS) (q₀ : yoneda.obj U ⟶ Y) (qᵢ : yoneda.obj V ⟶ X) (v : V ⟶ U)
    (hpb : IsPullback qᵢ (yoneda.map v) p q₀)
    (hSurjective₀ : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q₀)
    (hEtale₀ : IsEtale B S hS q₀) :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf qᵢ ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf qᵢ := by
  have hEtale₀' := presheafEtale_of_isEtale B S hS U q₀ hEtale₀
  have : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hSurjective₀,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hEtale₀'⟩

/-- If the base change of a morphism along a surjective étale chart of its target is an isomorphism,
the morphism is locally surjective for the topology of the site. -/
private lemma isLocallySurjective_of_isIso_pullback
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (U V : BigFppfOver B S hS) (q : yoneda.obj U ⟶ G) (a : yoneda.obj V ⟶ F) (r : V ⟶ U)
    (hsq : a ≫ p = yoneda.map r ≫ q)
    (hSurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hEtale : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hr : IsIso (yoneda.map r)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) p := by
  have := isLocallySurjective_of_surjective_etale B S hS q hSurj hEtale
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ (f₁ := inv (yoneda.map r) ≫ a)
    (f₃ := q) (by rw [Category.assoc, hsq, IsIso.inv_hom_id_assoc])

/-- Local finite presentation is unchanged by precomposing with an isomorphism. -/
private lemma isLocallyOfFinitePresentation_of_isIso_precomp
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : Y ⟶ X) [IsIso e] (g : X ⟶ Z)
    (h : IsLocallyOfFinitePresentation B S hS (e ≫ g)) :
    IsLocallyOfFinitePresentation B S hS g := by
  intro U V a b φ ha hb hφ
  let E := (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf
  have : E.RespectsIso := inferInstance
  refine h U V (a ≫ inv e) b φ (MorphismProperty.RespectsIso.postcomp E (inv e) a ha) hb ?_
  simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using hφ

/-- Presheaves on the big fppf site have small limits. -/
private instance hasLimits_presheaf :
    HasLimitsOfSize.{0, 0} ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  has_limits_of_shape _ _ := functorCategoryHasLimitsOfShape

/-! ### The eventual isomorphism -/

/-- The limit of a connected system of presheaves with compatible closed immersions into a
representable presheaf is represented by the limit of the representing objects, a closed subscheme
whose ideal is the sum of the ideals of the members. -/
private lemma exists_isLimit_siteDiagram_of_isClosedImmersion {J : Type v} [Category.{w} J]
    [IsConnected J] (U : BigFppfOver B S hS) (E : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (t : E ⟶ (Functor.const J).obj (yoneda.obj U)) (ht : ∀ j, IsClosedImmersion B S hS (t.app j))
    {c : Cone E} (hc : IsLimit c) :
    ∃ (G : J ⥤ BigFppfOver B S hS) (e : G ⋙ yoneda ≅ E) (r : G ⟶ (Functor.const J).obj U)
      (l : Cone G) (v : l.pt ⟶ U) (a : yoneda.obj l.pt ≅ c.pt),
      (∀ j, _root_.AlgebraicGeometry.IsClosedImmersion
        ((BigFppfOver.toScheme B S hS).map (r.app j))) ∧
      (∀ j, e.hom.app j ≫ t.app j = yoneda.map (r.app j)) ∧
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map v) ∧
      (∀ j, l.π.app j ≫ r.app j = v) ∧
      ((BigFppfOver.toScheme B S hS).map v).ker =
        ⨆ j, ((BigFppfOver.toScheme B S hS).map (r.app j)).ker ∧
      ∀ j, a.hom ≫ c.π.app j = yoneda.map (l.π.app j) ≫ e.hom.app j := by
  obtain ⟨G, e, r, hr, he⟩ := exists_siteDiagram_of_isClosedImmersion B S hS U E t ht
  obtain ⟨l, v, ⟨hl⟩, hv, hw, hk⟩ := exists_isLimit_site_of_isClosedImmersion B S hS G r hr
  have hl' : IsLimit ((Cone.postcompose e.hom).obj (yoneda.mapCone l)) :=
    (IsLimit.postcomposeHomEquiv e _).symm (isLimitOfPreserves yoneda hl)
  exact ⟨G, e, r, l, v, hl'.conePointUniqueUpToIso hc, hr, he, hv, hw, hk,
    fun j ↦ hl'.conePointUniqueUpToIso_hom_comp hc j⟩

/-- Let `X` be the limit of a cofiltered system `D` of presheaves with closed immersions as
transition morphisms, and let `U₀ ⟶ D i₀` be a morphism from an object of the site. The base changes
to `U₀` of the stages over `i₀` form a system of closed subobjects of `U₀`, whose limit is the base
change of `X`. -/
private lemma exists_isPullback_of_isClosedImmersion {J : Type v} [Category.{w} J]
    [IsCofiltered J] (D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (c : Cone D) (hc : IsLimit c)
    (hD : ∀ {i j : J} (f : i ⟶ j), IsClosedImmersion B S hS (D.map f)) (i₀ : J)
    {U₀ : BigFppfOver B S hS} (q₀ : yoneda.obj U₀ ⟶ D.obj i₀) :
    ∃ (G : Over i₀ ⥤ BigFppfOver B S hS) (r : G ⟶ (Functor.const (Over i₀)).obj U₀)
      (l : Cone G) (v : l.pt ⟶ U₀) (a : yoneda.obj l.pt ⟶ c.pt),
      (∀ j, _root_.AlgebraicGeometry.IsClosedImmersion
        ((BigFppfOver.toScheme B S hS).map (r.app j))) ∧
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map v) ∧
      (∀ j, l.π.app j ≫ r.app j = v) ∧
      ((BigFppfOver.toScheme B S hS).map v).ker =
        ⨆ j, ((BigFppfOver.toScheme B S hS).map (r.app j)).ker ∧
      IsPullback a (yoneda.map v) (c.π.app i₀) q₀ ∧
      ∀ j, ∃ q : yoneda.obj (G.obj j) ⟶ D.obj j.left,
        IsPullback q (yoneda.map (r.app j)) (D.map j.hom) q₀ ∧
          a ≫ c.π.app j.left = yoneda.map (l.π.app j) ≫ q := by
  have : IsConnected (Over i₀) := IsCofiltered.isConnected _
  let P := Over.post (X := i₀) D ⋙ Over.pullback q₀
  let E := P ⋙ Over.forget (yoneda.obj U₀)
  let pc : Cone E := (Over.forget (yoneda.obj U₀)).mapCone
    ((Over.pullback q₀).mapCone (c.overPost i₀))
  have hpc : IsLimit pc := isLimitOfPreserves (Over.forget (yoneda.obj U₀))
    (isLimitOfPreserves (Over.pullback q₀) (hc.overPost i₀))
  let τ : E ⟶ (Functor.const (Over i₀)).obj (yoneda.obj U₀) :=
    { app := fun j ↦ (P.obj j).hom
      naturality := fun _ _ g ↦ (Over.w (P.map g)).trans (Category.comp_id _).symm }
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  obtain ⟨G, e, r, l, v, a, hr, he, hv, hw, hk, ha⟩ :=
    exists_isLimit_siteDiagram_of_isClosedImmersion B S hS U₀ E τ (fun j ↦
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (D.map j.hom) q₀) (hD _)) hpc
  have hpcv (j : Over i₀) : pc.π.app j ≫ τ.app j = pullback.snd (c.π.app i₀) q₀ :=
    Over.w (((Over.pullback q₀).mapCone (c.overPost i₀)).π.app j)
  have hav : a.hom ≫ pullback.snd (c.π.app i₀) q₀ = yoneda.map v := by
    rw [← hpcv (Over.mk (𝟙 i₀)), ← Category.assoc, ha, Category.assoc, he, ← yoneda.map_comp, hw]
  refine ⟨G, r, l, v, a.hom ≫ pullback.fst (c.π.app i₀) q₀, hr, hv, hw, hk,
    isPullback_iso_hom_comp (IsPullback.of_hasPullback _ _) a hav, fun j ↦
    ⟨e.hom.app j ≫ pullback.fst (D.map j.hom) q₀,
      isPullback_iso_hom_comp (IsPullback.of_hasPullback _ _) (e.app j) (he j), ?_⟩⟩
  have hfst : pc.π.app j ≫ pullback.fst (D.map j.hom) q₀ =
      pullback.fst (c.π.app i₀) q₀ ≫ c.π.app j.left := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).trans ((congrArg (a.hom ≫ ·) hfst.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ha j)).trans (Category.assoc _ _ _))))

/-- Let `X` be the limit of a cofiltered system of algebraic spaces with closed immersions as
transition morphisms. If `X` is locally of finite presentation over a quasi-compact stage `D i₀`,
then some projection of `X` to a stage over `i₀` is an isomorphism. -/
theorem exists_isIso_π_app_of_isClosedImmersion {J : Type v} [Category.{w} J] [IsCofiltered J]
    (D : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hDalg : ∀ j, IsAlgebraicSpace B S hS (D.obj j))
    (hD : ∀ {i j : J} (f : i ⟶ j), IsClosedImmersion B S hS (D.map f))
    (c : Cone D) (hc : IsLimit c) (hcalg : IsAlgebraicSpace B S hS c.pt) (i₀ : J)
    (hqc : IsQuasiCompactSpace B S hS (D.obj i₀))
    (hfp : IsLocallyOfFinitePresentation B S hS (c.π.app i₀)) :
    ∃ j : Over i₀, IsIso (c.π.app j.left) := by
  obtain ⟨U₀, q₀, hU₀, hsurj, het⟩ := (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover
    B S hS (D.obj i₀) (hDalg i₀)).mp hqc
  obtain ⟨G, r, l, v, a, hr, hv, hw, hk, ha, hq⟩ :=
    exists_isPullback_of_isClosedImmersion B S hS D c hc hD i₀ q₀
  obtain ⟨j, hj⟩ := exists_isIso_π_app_of_locallyOfFinitePresentation B S hS G r hr l v hv hw hk hU₀
    (hfp l.pt U₀ a q₀ v (presheafSurjective_and_presheafEtale_of_isPullback B S hS (c.π.app i₀) U₀
      l.pt q₀ a v ha hsurj het).2 (presheafEtale_of_isEtale B S hS U₀ q₀ het) ha.w.symm)
  obtain ⟨q, hq, haq⟩ := hq j
  obtain ⟨hqsurj, hqet⟩ := presheafSurjective_and_presheafEtale_of_isPullback B S hS (D.map j.hom)
    U₀ (G.obj j) q₀ q (r.app j) hq hsurj het
  have := hj
  exact ⟨j, isIso_of_mono_of_isLocallySurjective (BigFppfOver.topology B S hS) hcalg.isSheaf
    (hDalg _).isSheaf (c.π.app j.left)
    (mono_limitπ_of_mono_map D c hc (fun _ _ f ↦ mono_of_isClosedImmersion B S hS _ (hD f)) _)
    (isLocallySurjective_of_isIso_pullback B S hS (c.π.app j.left) (G.obj j) l.pt q a (l.π.app j)
      haq hqsurj hqet inferInstance)⟩

/-- Let `X = lim Xᵢ` be a directed limit of algebraic spaces over an algebraic space `Bspace` and
let `f : Y ⟶ X` be an isomorphism. If the `Xᵢ` are quasi-compact and locally of finite type over
`Bspace`, the transition morphisms are closed immersions, and `Y` is locally of finite presentation
over `Bspace`, then `Y ⟶ Xᵢ` is an isomorphism for all sufficiently large `i`. -/
@[stacks 0828 "part (3): isomorphism", sga "3 XI 3.11" "more general"]
theorem eventually_isIso_comp_limitπ
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (contains : B.Contains S)
    {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (Bspace : (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraicBase : IsAlgebraicSpace B S contains Bspace)
    (D : Iᵒᵖ ⥤ (BigFppfOver B S contains)ᵒᵖ ⥤ Type u)
    (algebraicStage : ∀ i, IsAlgebraicSpace B S contains (D.obj (op i)))
    (t : D ⟶ (Functor.const Iᵒᵖ).obj Bspace)
    (c : Cone D) (isLimit : IsLimit c) (s : c.pt ⟶ Bspace)
    (commutes : c.π ≫ t = (Functor.const Iᵒᵖ).map s)
    (Y : (BigFppfOver B S contains)ᵒᵖ ⥤ Type u) (algebraic : IsAlgebraicSpace B S contains Y)
    (f : Y ⟶ c.pt) (iso : IsIso f)
    (quasiCompactStage : ∀ i, IsQuasiCompactSpace B S contains (D.obj (op i)))
    (finiteType : ∀ i, IsLocallyOfFiniteType B S contains (t.app (op i)))
    (closed : ∀ ⦃i j : I⦄ (h : i ≤ j), IsClosedImmersion B S contains (D.map (homOfLE h).op))
    (finitePresentation : IsLocallyOfFinitePresentation B S contains (f ≫ s)) :
    ∀ᶠ i in atTop, IsIso (f ≫ c.π.app (op i)) := by
  have := iso
  have hC : IsAlgebraicSpace B S contains c.pt :=
    AlgebraicGeometry.isAlgebraicSpace_of_iso B S contains (asIso f).symm algebraic
  have hs := isLocallyOfFinitePresentation_of_isIso_precomp B S contains f s finitePresentation
  have hclosed {i j : Iᵒᵖ} (g : i ⟶ j) : IsClosedImmersion B S contains (D.map g) := by
    rw [show g = (homOfLE (leOfHom g.unop)).op from Subsingleton.elim _ _]
    exact closed _
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hi₀ : c.π.app (op i₀) ≫ t.app (op i₀) = s := NatTrans.congr_app commutes (op i₀)
  obtain ⟨⟨⟨j⟩, _, _⟩, hj⟩ := exists_isIso_π_app_of_isClosedImmersion B S contains D
    (fun _ ↦ algebraicStage _) hclosed c isLimit hC (op i₀) (quasiCompactStage i₀)
    (isLocallyOfFinitePresentation_of_comp B S contains hC (algebraicStage i₀) algebraicBase
      (c.π.app (op i₀)) (t.app (op i₀)) (hi₀ ▸ hs) (finiteType i₀))
  refine Filter.eventually_atTop.mpr ⟨j, fun k hjk ↦ ?_⟩
  have := mono_of_isClosedImmersion B S contains _ (closed hjk)
  have := isIso_π_app_of_mono_map D c (homOfLE hjk).op
  infer_instance

end Space

end AlgebraicGeometry

end

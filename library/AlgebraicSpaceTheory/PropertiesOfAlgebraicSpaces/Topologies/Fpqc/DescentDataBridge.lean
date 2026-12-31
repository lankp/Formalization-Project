/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/DescentDataBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; statements and proofs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.DescentSizeBound
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import SchemeTheory.Descent.DescentDatumSectionsPushout
public import SchemeTheory.Descent.Germs.PullbackFullyFaithful
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.Descent.OpenSubsetSingleMorphism
public import SchemeTheory.Descent.PullbackFullyFaithful.BaseChangeComparison
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Scheme.CanonicalInvariantOpen
public import SchemeTheory.Descent.Scheme.OpenSubDatum
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MoreOnGroupoidSchemes.Descent.IndQuasiAffineFpqcEffective
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Descent of the base change of a chart

Let $F$ be a presheaf on the big fppf site of $S$, let $U → F$ be a chart, let $f : T' → T$ be a
surjective flat morphism of affine schemes of the site, and let $c ∈ F(T')$ have equal restrictions
to $T' ×_T T'$. The base change $V = U ×_F T'$ then carries a descent datum relative to $f$, and it
comes from a scheme over $T$ if $V → T'$ is ind-quasi-affine.

## Main results

* `AlgebraicGeometry.DescentDatum.exists_isPullback_of_isEffective`: the scheme of an effective
  descent datum is a base change, and an invariant morphism is constant on the fibres of the
  projection.
* `AlgebraicGeometry.exists_isPullback_of_isIndQuasiAffineHom`: descent along a surjective flat
  morphism of affine schemes of an ind-quasi-affine morphism with an action that leaves a morphism
  invariant.
* `AlgebraicGeometry.BigFppfOver.exists_isPullback_of_isIndQuasiAffineHom`: descent of the base
  change of a chart.

## References

* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Descent data of schemes -/

/-- Let $D$ be an effective descent datum on $V → X$ relative to $g : X → S$, and let $b : V → Y$ be
invariant for the gluing isomorphism $V ×_S X ≅ X ×_S V$. Then $V = X ×_S W$ for a scheme $W$ over
$S$, and $b$ takes equal values on points of $V$ with the same image in $W$. -/
theorem DescentDatum.exists_isPullback_of_isEffective {S X Y : Scheme.{u}} {g : X ⟶ S}
    (D : DescentDatum g) (hD : DescentData.IsEffective D) (b : D.over.left ⟶ Y)
    (hb : D.transitionPullbackIso.hom ≫ pullback.snd g (D.over.hom ≫ g) ≫ b =
      pullback.fst (D.over.hom ≫ g) g ≫ b) :
    ∃ (W : Scheme.{u}) (w : W ⟶ S) (k : D.over.left ⟶ W), IsPullback D.over.hom k g w ∧
      ∀ {Z : Scheme.{u}} (a₁ a₂ : Z ⟶ D.over.left), a₁ ≫ k = a₂ ≫ k → a₁ ≫ b = a₂ ≫ b := by
  obtain ⟨W, ⟨ε⟩⟩ := hD
  let C : DescentDatum g := (DescentData.canonicalFunctor g).obj W
  let e : D.over.left ≅ C.over.left :=
    (Over.forget X).mapIso ((DescentDatum.forget g).mapIso ε.symm)
  have he : e.hom ≫ C.over.hom = D.over.hom := Over.w ((DescentDatum.forget g).map ε.inv)
  let k := e.hom ≫ DescentData.canonicalProj g W
  have hk : IsPullback D.over.hom k g W.hom :=
    (DescentData.isPullback_canonicalProj g W).of_iso e.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by rw [← he]; exact (Category.comp_id _).trans (e.inv_hom_id_assoc _).symm)
      (by simp [k]) (by simp) (by simp)
  have hkT : D.transitionPullbackIso.hom ≫ pullback.snd g (D.over.hom ≫ g) ≫ k =
      pullback.fst (D.over.hom ≫ g) g ≫ k := by
    have h₁ := homSourceMap_comp_fst_assoc ε.inv (DescentData.canonicalProj g W)
    have h₂ := homTargetMap_comp_snd_assoc ε.inv (DescentData.canonicalProj g W)
    exact (congrArg (D.transitionPullbackIso.hom ≫ ·) h₂.symm).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
        (transitionPullbackIso_naturality ε.inv).symm).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (homSourceMap ε.inv ≫ ·)
        (DescentData.canonical_transition_comp_canonicalProj g W)).trans h₁
  refine ⟨W.left, W.hom, k, hk, fun {Z} a₁ a₂ h ↦ ?_⟩
  let l : Z ⟶ pullback (D.over.hom ≫ g) g := pullback.lift a₁ (a₂ ≫ D.over.hom) (by
    rw [Category.assoc, hk.w, reassoc_of% h])
  have hl : l ≫ D.transitionPullbackIso.hom ≫ pullback.snd g (D.over.hom ≫ g) = a₂ := by
    refine hk.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, transitionPullbackIso_hom_comp_pullbackSnd]
      exact pullback.lift_snd _ _ _
    · rw [Category.assoc, Category.assoc, hkT, ← h]
      exact pullback.lift_fst_assoc _ _ _ _
  rw [← hl, Category.assoc, Category.assoc, hb]
  exact (pullback.lift_fst_assoc _ _ _ _).symm

section

variable {S X V P Y : Scheme.{u}} {g : X ⟶ S} {p : V ⟶ X} {b : V ⟶ Y} {fst : P ⟶ V} {snd : P ⟶ X}
  {act : P ⟶ V}

private theorem exists_prodIso (h₁ : IsPullback fst snd (p ≫ g) g)
    (h₂ : IsPullback (fst ≫ p) act g (p ≫ g)) (hp : act ≫ p = snd) (hb : act ≫ b = fst ≫ b) :
    ∃ e : (Over.map g).obj (Over.mk p) ⨯ Over.mk g ≅ Over.mk g ⨯ (Over.map g).obj (Over.mk p),
      e.hom ≫ prod.fst = prod.fst ≫ structureMap g (Over.mk p) ∧
      e.hom ≫ prod.snd ≫ structureMap g (Over.mk p) = prod.snd ∧
      (e.hom ≫ prod.snd).left ≫ b =
        (prod.fst : (Over.map g).obj (Over.mk p) ⨯ Over.mk g ⟶ _).left ≫ b := by
  let V' := (Over.map g).obj (Over.mk p)
  let X' := Over.mk g
  have H₁ : IsPullback (prod.fst : V' ⨯ X' ⟶ V').left (prod.snd : V' ⨯ X' ⟶ X').left (p ≫ g) g :=
    Over.isPullback_of_binaryFan_isLimit (.mk (prod.fst : V' ⨯ X' ⟶ V') prod.snd) (prodIsProd V' X')
  have H₂ : IsPullback (prod.fst : X' ⨯ V' ⟶ X').left (prod.snd : X' ⨯ V' ⟶ V').left g (p ≫ g) :=
    Over.isPullback_of_binaryFan_isLimit (.mk (prod.fst : X' ⨯ V' ⟶ X') prod.snd) (prodIsProd X' V')
  let e : (V' ⨯ X').left ≅ (X' ⨯ V').left := H₁.isoIsPullback _ _ h₁ ≪≫ h₂.isoIsPullback _ _ H₂
  have e₁ : e.hom ≫ (prod.fst : X' ⨯ V' ⟶ X').left = (prod.fst : V' ⨯ X' ⟶ V').left ≫ p :=
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (h₂.isoIsPullback_hom_fst _ _ H₂)).trans
      (H₁.isoIsPullback_hom_fst_assoc _ _ h₁ p)
  have e₂ : e.hom ≫ (prod.snd : X' ⨯ V' ⟶ V').left = (H₁.isoIsPullback _ _ h₁).hom ≫ act :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h₂.isoIsPullback_hom_snd _ _ H₂))
  let e' : V' ⨯ X' ≅ X' ⨯ V' := Over.isoMk e (by
    rw [← Over.w (prod.fst : X' ⨯ V' ⟶ X'), reassoc_of% e₁]
    exact Over.w (prod.fst : V' ⨯ X' ⟶ V'))
  refine ⟨e', Over.OverMorphism.ext e₁, ?_, ?_⟩
  · refine Over.OverMorphism.ext
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) e₂).trans ?_))
    rw [Category.assoc, hp]
    exact H₁.isoIsPullback_hom_snd _ _ h₁
  · refine (congrArg (· ≫ b) e₂).trans ?_
    rw [Category.assoc, hb]
    exact H₁.isoIsPullback_hom_fst_assoc _ _ h₁ b

/-- An action map $V ×_S X → V$ over the second factor whose graph is an isomorphism
$V ×_S X ≅ X ×_S V$, and which leaves invariant a morphism that together with $V → X$ separates the
points of $V$, comes from a descent datum. -/
private theorem exists_gluing (h₁ : IsPullback fst snd (p ≫ g) g)
    (h₂ : IsPullback (fst ≫ p) act g (p ≫ g)) (hp : act ≫ p = snd) (hb : act ≫ b = fst ≫ b)
    (hext : ∀ {Z : Scheme.{u}} (a₁ a₂ : Z ⟶ V), a₁ ≫ b = a₂ ≫ b → a₁ ≫ p = a₂ ≫ p → a₁ = a₂) :
    ∃ φ : Over.mk (prod.map (structureMap g (Over.mk p)) (𝟙 (Over.mk g))) ≅
        Over.mk (prod.map (𝟙 (Over.mk g)) (structureMap g (Over.mk p))),
      (prod.map φ.hom.left (𝟙 (Over.mk g)) ≫ prodMapLastTwo φ.hom.left =
        prodMapFirstThird φ.hom.left) ∧
      (φ.hom.left ≫ prod.snd).left ≫ b =
        (prod.fst : (Over.map g).obj (Over.mk p) ⨯ Over.mk g ⟶ _).left ≫ b := by
  obtain ⟨e', e₁', e₂', e₃⟩ := exists_prodIso h₁ h₂ hp hb
  let V' := (Over.map g).obj (Over.mk p)
  let X' := Over.mk g
  have hact {Z : Over S} (v : Z ⟶ V') (x : Z ⟶ X') :
      (gluingAction (Over.mk p) e'.hom v x).left ≫ b = v.left ≫ b := by
    rw [gluingAction, Over.comp_left, Category.assoc, e₃, ← Over.comp_left_assoc, prod.lift_fst]
  have hact' {Z : Over S} (v : Z ⟶ V') (x : Z ⟶ X') :
      (gluingAction (Over.mk p) e'.hom v x).left ≫ p = x.left :=
    congrArg Over.Hom.left (gluingAction_comp_structureMap (Over.mk p) e'.hom e₂' v x)
  refine ⟨Over.isoMk e' ?_, (cocycle_iff_gluingAction_act_act (Over.mk p) e'.hom e₁' e₂').mpr
    fun v x y ↦ Over.OverMorphism.ext (hext _ _ ?_ ?_), e₃⟩
  · refine prod.hom_ext ?_ ?_
    · simpa using e₁'
    · simpa using e₂'
  · rw [hact, hact, hact]
  · rw [hact', hact']

/-- Let $g : X → S$ be a surjective flat morphism of affine schemes and let $p : V → X$ be
ind-quasi-affine. Let $V ×_S X → V$ be a map over $X$ for which $V ×_S X → X ×_S V$ is an
isomorphism and which leaves a morphism $b : V → Y$ invariant, where $p$ and $b$ separate the points
of $V$. Then $V = X ×_S W$ for a scheme $W$ over $S$, and $b$ takes equal values on points of $V$
with the same image in $W$. -/
theorem exists_isPullback_of_isIndQuasiAffineHom [IsAffine S] [IsAffine X] [Surjective g] [Flat g]
    [IsIndQuasiAffineHom p] (h₁ : IsPullback fst snd (p ≫ g) g)
    (h₂ : IsPullback (fst ≫ p) act g (p ≫ g)) (hp : act ≫ p = snd) (hb : act ≫ b = fst ≫ b)
    (hext : ∀ {Z : Scheme.{u}} (a₁ a₂ : Z ⟶ V), a₁ ≫ b = a₂ ≫ b → a₁ ≫ p = a₂ ≫ p → a₁ = a₂) :
    ∃ (W : Scheme.{u}) (w : W ⟶ S) (k : V ⟶ W), IsPullback p k g w ∧
      ∀ {Z : Scheme.{u}} (a₁ a₂ : Z ⟶ V), a₁ ≫ k = a₂ ≫ k → a₁ ≫ b = a₂ ≫ b := by
  obtain ⟨φ, hφ, hφb⟩ := exists_gluing h₁ h₂ hp hb hext
  let D := DescentDatum.mk' (Over.mk p) φ hφ
  refine D.exists_isPullback_of_isEffective
    (DescentDatum.isEffective_of_isIndQuasiAffineHom g inferInstance inferInstance D ‹_›) b ?_
  have h : D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map g).obj (Over.mk p)) (Over.mk g)).inv ≫ φ.hom.left.left ≫
        (Over.prodLeftIsoPullback (Over.mk g) ((Over.map g).obj (Over.mk p))).hom := rfl
  have h' := Over.prodLeftIsoPullback_hom_snd_assoc (Over.mk g) ((Over.map g).obj (Over.mk p)) b
  have h'' := Over.prodLeftIsoPullback_inv_fst_assoc ((Over.map g).obj (Over.mk p)) (Over.mk g) b
  rw [h, Category.assoc, Category.assoc]
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) h').trans ((congrArg (_ ≫ ·) ?_).trans h'')
  rwa [← Over.comp_left_assoc]

end

/-! ### The base change of a chart -/

namespace BigFppfOver

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T T' U V : BigFppfOver B S hS} {f : T' ⟶ T}
  {u : yoneda.obj U ⟶ F} {c : yoneda.obj T' ⟶ F} {q : V ⟶ U} {p : V ⟶ T'}

/-- If $V = U ×_F T'$, two morphisms of the site into $V$ with equal composites to $U$ and to $T'$
are equal. -/
private theorem hom_ext_of_isPullback_yoneda (sq : IsPullback (yoneda.map q) (yoneda.map p) u c)
    {Z : BigFppfOver B S hS} {a₁ a₂ : Z ⟶ V} (hq : a₁ ≫ q = a₂ ≫ q) (hp : a₁ ≫ p = a₂ ≫ p) :
    a₁ = a₂ :=
  yoneda.map_injective (sq.hom_ext (by simp only [← Functor.map_comp, hq])
    (by simp only [← Functor.map_comp, hp]))

/-- If $V = U ×_F T'$, two morphisms of schemes into $V$ with equal composites to $U$ and to $T'$
are equal. -/
theorem hom_ext_of_isPullback (sq : IsPullback (yoneda.map q) (yoneda.map p) u c)
    {Z : Scheme.{u}} (a b : Z ⟶ (toScheme B S hS).obj V)
    (hq : a ≫ (toScheme B S hS).map q = b ≫ (toScheme B S hS).map q)
    (hp : a ≫ (toScheme B S hS).map p = b ≫ (toScheme B S hS).map p) : a = b := by
  have : Mono (prod.lift p q) := ⟨fun k₁ k₂ h ↦ hom_ext_of_isPullback_yoneda sq
    (by simpa using h =≫ prod.snd) (by simpa using h =≫ prod.fst)⟩
  have hprod : IsPullback ((toScheme B S hS).map (prod.fst : T' ⨯ U ⟶ T'))
      ((toScheme B S hS).map (prod.snd : T' ⨯ U ⟶ U))
      (B.inclusion.map T'.hom) (B.inclusion.map U.hom) :=
    (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd T' U)).map B.inclusion
  rw [← cancel_mono ((toScheme B S hS).map (prod.lift p q))]
  refine hprod.hom_ext ?_ ?_
  · simp only [Category.assoc, ← Functor.map_comp, prod.lift_fst, hp]
  · simp only [Category.assoc, ← Functor.map_comp, prod.lift_snd, hq]

/-- If $V = U ×_F T'$ and the two restrictions of $c$ to $T' ×_T T'$ are equal, there is a map
$V ×_T T' → V$ over $U$ and over the second factor $T'$, and it makes $V ×_T T'$ the fibre product
$T' ×_T V$. -/
theorem exists_action_of_isPullback (sq : IsPullback (yoneda.map q) (yoneda.map p) u c)
    (hcc : yoneda.map (pullback.fst f f) ≫ c = yoneda.map (pullback.snd f f) ≫ c) :
    ∃ act : pullback (p ≫ f) f ⟶ V, act ≫ q = pullback.fst (p ≫ f) f ≫ q ∧
      act ≫ p = pullback.snd (p ≫ f) f ∧
        IsPullback (pullback.fst (p ≫ f) f ≫ p) act f (p ≫ f) := by
  have hc {Z : BigFppfOver B S hS} (a₁ a₂ : Z ⟶ T') (h : a₁ ≫ f = a₂ ≫ f) :
      yoneda.map a₁ ≫ c = yoneda.map a₂ ≫ c := by
    simpa only [← Functor.map_comp_assoc, pullback.lift_fst, pullback.lift_snd] using
      yoneda.map (pullback.lift a₁ a₂ h) ≫= hcc
  have hlift {Z : BigFppfOver B S hS} (a : Z ⟶ T') (v : Z ⟶ V) (h : a ≫ f = v ≫ p ≫ f) :
      ∃ v' : Z ⟶ V, v' ≫ q = v ≫ q ∧ v' ≫ p = a := by
    have hw : yoneda.map (v ≫ q) ≫ u = yoneda.map a ≫ c := by
      rw [hc a (v ≫ p) (by simpa using h)]
      simp only [Functor.map_comp, Category.assoc, sq.w]
    refine ⟨yoneda.preimage (sq.lift _ _ hw), yoneda.map_injective ?_, yoneda.map_injective ?_⟩
    · rw [Functor.map_comp, Functor.map_preimage, sq.lift_fst]
    · rw [Functor.map_comp, Functor.map_preimage, sq.lift_snd]
  obtain ⟨act, hq, hp⟩ := hlift (pullback.snd (p ≫ f) f) (pullback.fst (p ≫ f) f)
    pullback.condition.symm
  have hw : (pullback.fst (p ≫ f) f ≫ p) ≫ f = act ≫ p ≫ f := by
    rw [Category.assoc, pullback.condition, reassoc_of% hp]
  refine ⟨act, hq, hp, ⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ pullback.lift (hlift s.fst s.snd s.condition).choose (s.snd ≫ p) (by
      rw [reassoc_of% (hlift s.fst s.snd s.condition).choose_spec.2, s.condition, Category.assoc]))
    (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩
  · rw [pullback.lift_fst_assoc, (hlift s.fst s.snd s.condition).choose_spec.2]
  · refine hom_ext_of_isPullback_yoneda sq ?_ ?_
    · rw [Category.assoc, hq, pullback.lift_fst_assoc,
        (hlift s.fst s.snd s.condition).choose_spec.1]
    · rw [Category.assoc, hp, pullback.lift_snd]
  · refine pullback.hom_ext (hom_ext_of_isPullback_yoneda sq ?_ ?_) ?_
    · rw [pullback.lift_fst, (hlift s.fst s.snd s.condition).choose_spec.1, Category.assoc, ← hq,
        reassoc_of% h₂]
    · rw [pullback.lift_fst, (hlift s.fst s.snd s.condition).choose_spec.2, Category.assoc, h₁]
    · rw [pullback.lift_snd, ← hp, reassoc_of% h₂]

/-- Let $f : T' → T$ be a surjective flat morphism of affine schemes of the big fppf site of $S$,
let $c ∈ F(T')$ have equal restrictions to $T' ×_T T'$, and let $V = U ×_F T'$ be ind-quasi-affine
over $T'$. Then $V = T' ×_T W$ for an object $W$ of the site over $T$, and $V → U$ has equal
composites with the two projections of $V ×_W V$. -/
theorem exists_isPullback_of_isIndQuasiAffineHom
    (sq : IsPullback (yoneda.map q) (yoneda.map p) u c)
    (hcc : yoneda.map (pullback.fst f f) ≫ c = yoneda.map (pullback.snd f f) ≫ c)
    [IsAffine ((toScheme B S hS).obj T)] [IsAffine ((toScheme B S hS).obj T')]
    [Surjective ((toScheme B S hS).map f)] [Flat ((toScheme B S hS).map f)]
    [IsIndQuasiAffineHom ((toScheme B S hS).map p)] :
    ∃ (W : BigFppfOver B S hS) (w : W ⟶ T) (k : V ⟶ W), IsPullback p k f w ∧
      pullback.fst k k ≫ q = pullback.snd k k ≫ q := by
  obtain ⟨act, hq, hp, h₂⟩ := exists_action_of_isPullback sq hcc
  have h₁ := (IsPullback.of_hasPullback (p ≫ f) f).map (toScheme B S hS)
  replace h₂ := h₂.map (toScheme B S hS)
  rw [Functor.map_comp (toScheme B S hS) p f] at h₁ h₂
  rw [Functor.map_comp] at h₂
  obtain ⟨W₀, w₀, k₀, hk₀, hb⟩ := AlgebraicGeometry.exists_isPullback_of_isIndQuasiAffineHom
    (b := (toScheme B S hS).map q) h₁ h₂ (by rw [← Functor.map_comp, hp])
    (by rw [← Functor.map_comp, hq, Functor.map_comp]) (hom_ext_of_isPullback sq)
  obtain ⟨W, w, k, e, hk, rfl⟩ := exists_isPullback_of_isPullback_toScheme hk₀
  refine ⟨W, w, k, hk, (toScheme B S hS).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  refine hb _ _ ?_
  rw [← Functor.map_comp_assoc, pullback.condition, Functor.map_comp_assoc]

end BigFppfOver

end AlgebraicGeometry

end

end

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.FamilyProjections
public import Preliminaries.Tags.Attribute
public import SchemeTheory.GroupoidSchemes.ProductOfPoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationFamily.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationTransform
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeNoetherianBaseChange
import SchemeTheory.GroupoidSchemes.OverField.GenericQuotientFlat

/-!
# The family of the transforms of points under translations

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field $k$ which are
Fourier–Mukai partners given by $E$, and let a smooth connected group scheme $G$ over $k$ act on
$Y_1$. The transforms $\Theta_\lambda(\mathcal{O}_y)$ of the closed points $y$ of $Y_2$ under the
translations by the points $\lambda$ of $G$ are the fibres of one complex on
$(G \times_k Y_2) \times_k Y_2$.

## Main definitions

* `DCAG.FieldKernels.translationKernel`: the complex on $(G \times_k Y_2) \times_k Y_2$.

## Main results

* `DCAG.FieldKernels.boundedCoherentDerived_translationKernel`: it is bounded with coherent
  cohomology.
* `DCAG.FieldKernels.exists_iso_translationTransform_skyscraperObj`: its fibres.

## References

* [GL26, Corollary 6.18]
* [Stacks Project, Tags 08IB and 08EU]

## Tags

Fourier–Mukai partner, group action, family of complexes
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over
open DCAG.Duality hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
open DCAG.KunnethLowDegree (flat_of_spec_field)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.CompleteIntersection DCAG.IntegralTransform

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

section Fibre

/-- The derived tensor product $A \otimes^{\mathbf{L}} B$. -/
abbrev derivedTensorObj {X : Scheme.{u}} (A B : DerivedCategory X.Modules) :
    DerivedCategory X.Modules :=
  ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj A).obj B

/-- Isomorphisms of the factors give an isomorphism of the derived tensor products. -/
def derivedTensorObjIso {X : Scheme.{u}} {A A' B B' : DerivedCategory X.Modules} (a : A ≅ A')
    (b : B ≅ B') : derivedTensorObj A B ≅ derivedTensorObj A' B' :=
  ((derivedTensorProductFunctor X.toRingedSpace.sheaf).mapIso a).app B ≪≫
    ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj A').mapIso b

/-- Base change for a cartesian square of Tor-independent morphisms
([Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB), AxiomMath's
`derivedBaseChangeIsIsoOnQuasicoherent`). -/
theorem nonempty_derivedPullback_derivedPushforward_iso_of_torIndependent {X X' S S' :
    Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'}
    {g' : X' ⟶ X} (sq : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f]
    (hT : TorIndependent f g) {K : DerivedCategory X.Modules} (hK : derivedQuasiCoherent X K) :
    Nonempty ((derivedPullback g).obj ((derivedPushforward f).obj K) ≅
      (derivedPushforward f').obj ((derivedPullback g').obj K)) := by
  have := derivedBaseChangeIsIsoOnQuasicoherent g' f' f g sq inferInstance inferInstance hT
    (comp_toShHom_of_comm sq.w) K hK
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- The projection formula
([Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU), AxiomMath's
`projectionFormulaIsIsoOnQuasicoherent`). -/
theorem nonempty_derivedPushforward_tensor_iso {V W : Scheme.{u}} (p : V ⟶ W) [QuasiCompact p]
    [QuasiSeparated p] {E : DerivedCategory V.Modules} {A : DerivedCategory W.Modules}
    (hE : derivedQuasiCoherent V E) (hA : derivedQuasiCoherent W A) :
    Nonempty (derivedTensorObj ((derivedPushforward p).obj E) A ≅
      (derivedPushforward p).obj (derivedTensorObj E ((derivedPullback p).obj A))) := by
  have := projectionFormulaIsIsoOnQuasicoherent p inferInstance inferInstance E A hE hA
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- **The fibre of a family of transforms.** Let $w \colon W \to M$ be flat, let
$g' \colon V \to W$ be the base change along $w$ of $j \colon Y_2 \to M$, with projection
$p_2 \colon V \to Y_2$, and let $q, h \colon W \to V$ with $q g' = i p_1$ and $h g' = T$, where
$T$ is an automorphism of $V$ over $Y_2$ and over an automorphism $t$ of $Y_1$. Then
$\mathbf{L}j^*\mathbf{R}w_*(\mathbf{L}q^*F \otimes^{\mathbf{L}} \mathbf{L}h^*E)$ is
$\mathbf{R}(p_2)_*(\mathbf{L}p_1^*\mathbf{R}t_*\mathbf{L}i^*F \otimes^{\mathbf{L}} E)$. -/
theorem nonempty_fibre_iso {V W M Y₁ Y₂ : Scheme.{u}} {p₁ : V ⟶ Y₁} {p₂ : V ⟶ Y₂} {w : W ⟶ M}
    {g' : V ⟶ W} {j : Y₂ ⟶ M} (sq : IsPullback g' p₂ w j) [Flat w] [QuasiCompact w]
    [QuasiSeparated w] {q h : W ⟶ V} {i : Y₁ ⟶ V} {T : V ⟶ V} {t : Y₁ ⟶ Y₁} [IsIso T] [IsIso t]
    (hq : g' ≫ q = p₁ ≫ i) (hh : g' ≫ h = T) (sqT : IsPullback p₁ T t p₁) (hT : T ≫ p₂ = p₂)
    [Flat p₁] {F E : DerivedCategory V.Modules} (hF : derivedQuasiCoherent V F)
    (hE : derivedQuasiCoherent V E) :
    Nonempty ((derivedPullback j).obj
      ((derivedPushforward w).obj
        (derivedTensorObj ((derivedPullback q).obj F) ((derivedPullback h).obj E))) ≅
      (derivedPushforward p₂).obj
        (derivedTensorObj ((derivedPullback p₁).obj
          ((derivedPushforward t).obj ((derivedPullback i).obj F))) E)) := by
  obtain ⟨e₁⟩ := nonempty_derivedPullback_derivedPushforward_iso_of_torIndependent sq
      (torIndependent_of_flat_left _ _)
    (isQCohAll_derivedTensor (isQCohAll_derivedPullback q hF) (isQCohAll_derivedPullback h hE))
  let e₂ : (derivedPullback g').obj ((derivedPullback q).obj F) ≅
      (derivedPullback p₁).obj ((derivedPullback i).obj F) :=
    (Scheme.Modules.derivedPullbackFactorIso g' q _ hq ≪≫
      (Scheme.Modules.derivedPullbackFactorIso p₁ i _ rfl).symm).app F
  let e₃ : (derivedPullback g').obj ((derivedPullback h).obj E) ≅ (derivedPullback T).obj E :=
    (Scheme.Modules.derivedPullbackFactorIso g' h _ hh).app E
  have hN := isQCohAll_derivedPullback i hF
  obtain ⟨e₄⟩ := nonempty_derivedPushforward_tensor_iso T (isQCohAll_derivedPullback p₁ hN) hE
  obtain ⟨e₅⟩ := nonempty_derivedPullback_derivedPushforward_iso_of_torIndependent sqT.flip.flip
      (torIndependent_of_flat_right t p₁) hN
  exact ⟨e₁ ≪≫ (derivedPushforward p₂).mapIso
    ((Scheme.Modules.derivedPullbackTensorIso g' _).app _ ≪≫ derivedTensorObjIso e₂ e₃) ≪≫
    ((Scheme.Modules.derivedPushforwardFactorIso T p₂ p₂ hT).app _).symm ≪≫
    (derivedPushforward p₂).mapIso (e₄.symm ≪≫ derivedTensorObjIso e₅.symm (Iso.refl E))⟩

end Fibre

variable {k : Type u} [Field k]

section Squares

variable {X₁ X₂ G : Over (Spec (.of k))}

/-- A cartesian square of schemes over $k$ is a cartesian square of schemes. -/
theorem isPullback_left {W X Y Z : Over (Spec (.of k))} {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ Z}
    {d : Y ⟶ Z} (h : IsPullback a b c d) : IsPullback a.left b.left c.left d.left :=
  h.map (Over.forget _)

/-- A scheme over a field is flat over it. -/
theorem flat_of_field (X : Over (Spec (.of k))) : Flat (toUnit X).left := by
  rw [Over.toUnit_left]
  exact DCAG.KunnethLowDegree.flat_of_spec_field _

instance isProper_familyProj_left [IsProper X₁.hom] : IsProper (familyProj G X₁ X₂).left := by
  have : IsProper (toUnit X₁).left := by rwa [Over.toUnit_left]
  exact MorphismProperty.of_isPullback (P := @IsProper)
    (isPullback_left (isPullback_familyProj G X₁ X₂)).flip this

instance flat_familyProj_left : Flat (familyProj G X₁ X₂).left :=
  MorphismProperty.of_isPullback (P := @Flat)
    (isPullback_left (isPullback_familyProj G X₁ X₂)).flip (flat_of_field X₁)

/-- The first projection of $X \times_k Y$ is flat. -/
theorem flat_fst_left (X Y : Over (Spec (.of k))) : Flat (fst X Y).left :=
  MorphismProperty.of_isPullback (P := @Flat)
    (isPullback_left (isPullback_snd_fst_toUnit X Y)) (flat_of_field Y)

instance flat_familyFst_left : Flat (familyFst G X₁ X₂).left := by
  have := GenericQuotientFlat.flat_snd_left G (X₁ ⊗ X₂)
  have := flat_fst_left X₁ X₂
  have : Flat (snd G (X₁ ⊗ X₂) ≫ fst X₁ X₂).left := by
    rw [Over.comp_left]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @Flat)
    (isPullback_left (isPullback_familyFst G X₁ X₂)).flip this

instance flat_familyAct_left [GrpObj G] [ModObj G X₁] : Flat (familyAct G X₁ X₂).left := by
  have := GenericQuotientFlat.flat_snd_left G (X₁ ⊗ X₂)
  have h : IsIso (familyShear G X₁ X₂).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (familyShear G X₁ X₂).hom))
  rw [← familyShear_hom_snd, Over.comp_left]
  infer_instance

/-- The square of the translation by $l$ on $X_1$ and on $X_1 \times_k X_2$, with the first
projections, is cartesian. -/
theorem isPullback_translate [GrpObj G] [ModObj G X₁] (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    IsPullback (fst X₁ X₂) (ModObj.translate X₁ l ▷ X₂) (ModObj.translate X₁ l) (fst X₁ X₂) :=
  IsPullback.of_vert_isIso ⟨by simp⟩

end Squares

/-- The base change of the inclusion of the rational point $y$ of $Y_2$. -/
theorem fibreInclusionSnd_imagePoint [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) [LocallyOfFiniteType f₂] (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂)
    (hy : IsClosed ({imagePoint y} : Set Y₂)) :
    fibreInclusionSnd f₁ f₂ hy = (lift (𝟙 (Over.mk f₁)) (toUnit _ ≫ y)).left := by
  have hp : pointOfClosedPoint f₂ (imagePoint y) hy = y.left :=
    ext_of_apply_closedPoint_eq f₂ (pointOfClosedPoint_comp _ _ hy) (Over.w y)
      (pointOfClosedPoint_apply _ _ hy _)
  apply pullback.hom_ext
  · rw [fibreInclusionSnd_fst]
    exact (congrArg CommaMorphism.left (lift_fst (𝟙 (Over.mk f₁)) (toUnit _ ≫ y))).symm
  · rw [fibreInclusionSnd_snd, hp]
    exact (congrArg (· ≫ y.left) (Over.toUnit_left (R := Over.mk f₁))).symm.trans
      (congrArg CommaMorphism.left (lift_snd (𝟙 (Over.mk f₁)) (toUnit _ ≫ y))).symm

variable {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
  (E : DerivedCategory (pullback f₁ f₂).Modules)
  [IsNoetherian Y₁] [IsNoetherian Y₂] [IsNoetherian (pullback f₁ f₂)]
  (G : Over (Spec (.of k))) [GrpObj G] [ModObj G (Over.mk f₁)]

/-- The complex $\mathbf{R}p_*(\mathbf{L}q^*E^r \otimes^{\mathbf{L}} \mathbf{L}(a \circ r)^*E)$ on
$(G \times_k Y_2) \times_k Y_2$, whose fibre at a point $(\lambda, y)$ is
$\Theta_\lambda(\mathcal{O}_y)$. Here $p$, $q$ and $r$ are the projections of
$(G \times_k Y_2) \times_k (Y_1 \times_k Y_2)$ that map $(g, y', x, y)$ to $(g, y', y)$, $(x, y')$
and $(g, x, y)$, and $a$ is the action $(g, x, y) \mapsto (gx, y)$. -/
def translationKernel : DerivedCategory (pullback (G ⊗ Over.mk f₂).hom f₂).Modules :=
  (derivedPushforward (familyProj G (Over.mk f₁) (Over.mk f₂)).left).obj
    (derivedTensorObj
      ((derivedPullback (familyFst G (Over.mk f₁) (Over.mk f₂)).left).obj (rightKernel f₁ f₂ E))
      ((derivedPullback (familySnd G (Over.mk f₁) (Over.mk f₂) ≫ familyAct G _ _).left).obj E))

section Kernel

variable [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]

omit [IsProper f₁] [IsProper f₂] [GrpObj G] [ModObj G (Over.mk f₁)]
  [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
  [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] in
/-- The product of a scheme of finite type over a field and a Noetherian scheme is Noetherian. -/
theorem isNoetherian_tensorObj_left (Z Z' : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] [AlgebraicGeometry.IsNoetherian Z'.left] :
    AlgebraicGeometry.IsNoetherian (Z ⊗ Z').left :=
  isNoetherian_of_locallyOfFiniteType (pullback.snd Z.hom Z'.hom)

variable {E} in
omit [GrpObj G] [ModObj G (Over.mk f₁)] in
/-- The pullback of $E^r$ to $(G \times_k Y_2) \times_k (Y_1 \times_k Y_2)$ is relatively perfect
over $G \times_k (Y_1 \times_k Y_2)$ ([GL26, Corollary 6.18]). -/
theorem isRelativelyPerfectOver_familySnd (hE : IsPartnerKernel f₁ f₂ E) :
    IsRelativelyPerfectOver (familySnd G (Over.mk f₁) (Over.mk f₂)).left
      ((derivedPullback (familyFst G (Over.mk f₁) (Over.mk f₂)).left).obj (rightKernel f₁ f₂ E)) :=
        by
  let X₁ := Over.mk f₁
  let X₂ := Over.mk f₂
  have : AlgebraicGeometry.IsNoetherian X₂.left := ‹AlgebraicGeometry.IsNoetherian Y₂›
  have : AlgebraicGeometry.IsNoetherian (X₁ ⊗ X₂).left :=
    ‹AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)›
  have hU := isNoetherian_tensorObj_left G (X₁ ⊗ X₂)
  have hT := isNoetherian_tensorObj_left G X₂
  have hY₁ : QuasiSeparatedSpace X₁.left := inferInstanceAs (QuasiSeparatedSpace Y₁)
  have hp₁ : IsProper (toUnit X₁).left := by
    rw [Over.toUnit_left]
    exact ‹IsProper f₁›
  have hp₂ : IsProper (toUnit X₂).left := by
    rw [Over.toUnit_left]
    exact ‹IsProper f₂›
  have hfl := flat_of_field X₂
  have hk : AlgebraicGeometry.IsNoetherian (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k)))
  exact isRelativelyPerfectOver_derivedPullback_of_isPullback
    (isPullback_left (isPullback_snd_fst_toUnit X₁ X₂)).flip
    (isPullback_left (isPullback_familyBase G X₁ X₂))
    (isPullback_left (isPullback_familyFst G X₁ X₂)) hE.isRelativelyPerfectOver_rightKernel.1

/-- The complex `translationKernel` is bounded with coherent cohomology. -/
theorem boundedCoherentDerived_translationKernel (hE : IsPartnerKernel f₁ f₂ E) :
    boundedCoherentDerived _ (translationKernel f₁ f₂ E G) := by
  let X₁ := Over.mk f₁
  let X₂ := Over.mk f₂
  have : IsProper X₁.hom := ‹IsProper f₁›
  have : LocallyOfFiniteType (G ⊗ X₂).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst G.hom f₂ ≫ G.hom))
  have : QuasiCompact (G ⊗ X₂).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst G.hom f₂ ≫ G.hom))
  have : AlgebraicGeometry.IsNoetherian X₂.left := ‹AlgebraicGeometry.IsNoetherian Y₂›
  have : AlgebraicGeometry.IsNoetherian (X₁ ⊗ X₂).left :=
    ‹AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)›
  have hU := isNoetherian_tensorObj_left G (X₁ ⊗ X₂)
  have hW := isNoetherian_tensorObj_left (G ⊗ X₂) (X₁ ⊗ X₂)
  have hM := isNoetherian_tensorObj_left (G ⊗ X₂) X₂
  have h₁ := boundedCoherentDerived_derivedPullback_of_flat (familyFst G X₁ X₂).left
    hE.boundedCoherentDerived_rightKernel
  have h₂ := boundedCoherentDerived_derivedPullback_of_flat (familyAct G X₁ X₂).left
    hE.mem_boundedCoherentDerived
  have h₃ := boundedCoherentDerived_tensor_derivedPullback (familySnd G X₁ X₂).left
    (isRelativelyPerfectOver_familySnd f₁ f₂ G hE) h₁ h₂
  have : (boundedCoherentDerived ((G ⊗ X₂) ⊗ (X₁ ⊗ X₂)).left).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _)
  exact mem_boundedCoherentDerived_derivedPushforward (familyProj G X₁ X₂).left _
    (ObjectProperty.prop_of_iso _ (derivedTensorObjIso (Iso.refl _)
      ((Scheme.Modules.derivedPullbackFactorIso (familySnd G X₁ X₂).left (familyAct G X₁ X₂).left _
        (Over.comp_left _ _ _ _ _).symm).app E)) h₃)

end Kernel

/-- The inclusion of the fibre over a point `(l, y)` is the graph of the constant morphism there. -/
private lemma pointInclusion_lift_eq_lift_left {k : Type u} [Field k] {Y₂ : Scheme.{u}}
    (f₂ : Y₂ ⟶ Spec (.of k)) {G : Over (Spec (.of k))} (l : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂) : pointInclusion (lift l y) f₂ =
      (lift (toUnit (Over.mk f₂) ≫ lift l y) (𝟙 (Over.mk f₂))).left := by
  let X₂ := Over.mk f₂
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans
      ((congrArg (· ≫ (lift l y).left) (Over.toUnit_left (R := X₂))).symm.trans
        (congrArg CommaMorphism.left (lift_fst (toUnit X₂ ≫ lift l y) (𝟙 X₂))).symm)
  · exact (pullback.lift_snd _ _ _).trans
      (congrArg CommaMorphism.left (lift_snd (toUnit X₂ ≫ lift l y) (𝟙 X₂))).symm

/-- **Lemma 5.13** (`lem:family-of-kernels`).

Source statement: "there exists $A\in D^b_{\operatorname{coh}}(G \times_k Y_2 \times_k Y_2)$ such
that $\mathbf{L}(\iota_{(\lambda,y^\prime)}^\prime)^\ast A \cong
\Theta_\lambda(\mathbf{R}(\iota_{y^\prime})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))})$ for all closed points $\lambda$ of $G$ and
$y^\prime$ of $Y_2$."

**The transforms of points form a family.** There is a bounded complex $A$ with coherent
cohomology on $(G \times_k Y_2) \times_k Y_2$ whose restriction to the fibre over every rational
point $(\lambda, y)$ of $G \times_k Y_2$ is $\Theta_\lambda(\mathcal{O}_y)$. -/
@[paper Lan26n "lem:family-of-kernels"]
theorem exists_iso_translationTransform_skyscraperObj [IsAlgClosed k] [Smooth G.hom]
    [QuasiCompact G.hom] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ A : DerivedCategory (pullback (G ⊗ Over.mk f₂).hom f₂).Modules,
      boundedCoherentDerived _ A ∧
      ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((derivedPullback (pointInclusion (lift l y) f₂)).obj A ≅
          (translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y))) := by
  let X₁ := Over.mk f₁
  let X₂ := Over.mk f₂
  refine ⟨translationKernel f₁ f₂ E G, boundedCoherentDerived_translationKernel f₁ f₂ E G hE,
    fun l y ↦ ?_⟩
  have : IsProper X₁.hom := ‹IsProper f₁›
  have hEr := hE.boundedCoherentDerived_rightKernel
  have hj := pointInclusion_lift_eq_lift_left f₂ l y
  have hT : IsIso (ModObj.translate X₁ l ▷ X₂).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ModObj.translate X₁ l ▷ X₂)))
  have ht : IsIso (ModObj.translate X₁ l).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ModObj.translate X₁ l)))
  have := flat_fst_left X₁ X₂
  obtain ⟨e⟩ := nonempty_fibre_iso (isPullback_left (isPullback_familyFibre (X₁ := X₁) l y))
    (congrArg CommaMorphism.left (familyFibre_familyFst (X₁ := X₁) l y))
    (congrArg CommaMorphism.left (familyFibre_familySnd_familyAct (X₁ := X₁) l y))
    (isPullback_left (isPullback_translate (X₂ := X₂) l))
    (congrArg CommaMorphism.left (whiskerRight_snd (ModObj.translate X₁ l) X₂))
    (boundedCoherentDerived_le_isQuasicoherent _ _ hEr)
    (boundedCoherentDerived_le_isQuasicoherent _ _ hE.1)
  have := flat_of_spec_field f₁
  have : LocallyOfFiniteType X₂.hom := inferInstanceAs (LocallyOfFiniteType f₂)
  have hy := isClosed_imagePoint y
  let e' := swapKernelTransformSkyscraperIso f₁ f₂ hy (rightKernel f₁ f₂ E) ≪≫
    eqToIso (by rw [fibreInclusionSnd_imagePoint])
  rw [hj]
  exact ⟨e ≪≫ (fourierMukai f₁ f₂ E).mapIso
    ((derivedPushforward (ModObj.translate X₁ l).left).mapIso e'.symm)⟩

end DCAG.FieldKernels

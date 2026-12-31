/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceSplitExact/Surjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Exact
import SchemeTheory.ConstructionsOfSchemes.PicardScheme.PicardSequenceSplitExact.DescentGluing

/-!
# Surjectivity onto the Picard functor

Let $f \colon X \to S$ be a morphism of a big fppf site with a section $\sigma$, and suppose that
$\mathcal{O}_T \to \pi_* \mathcal{O}_{X_T}$ is an isomorphism for all test schemes $T$, where
$\pi \colon X_T \to T$ is the projection. Then
$\operatorname{Pic}(X_T) \to \operatorname{Pic}_{X/S}(T)$ is surjective.

## Main results

* `DCAG.PicardFunctor.eq_of_schemePullbackClass_baseChangeSection_eq_zero`: a Picard class of
  $X_T$ that is trivial along the section is determined by its image in
  $\operatorname{Pic}_{X/S}(T)$.
* `DCAG.PicardFunctor.exists_picardMap_eq`: Picard classes on the base changes of a covering
  family that are trivial along the sections and agree on the fibre products glue.
* `DCAG.PicardFunctor.surjective_toPicardFunctorHom`: surjectivity.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DCAG.Picard
open CategoryTheory.Pseudofunctor

universe u

namespace DCAG.PicardFunctor

/-- The pullback of modules along `g`. -/
local notation "pb(" g ")" =>
  Functor.obj (Cat.Hom.toFunctor (modulePullbackPseudofunctor.map
    (Quiver.Hom.toLoc (Quiver.Hom.op g))))

/-- The module of a Picard class `x` of a scheme `Y`. -/
local notation "rep(" Y ", " x ")" =>
  ObjectProperty.FullSubcategory.obj (picardRepresentative
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace Y)) x)

/-- If the pullback of a Picard class along `p : Y ⟶ Z` is zero, its module pulls back to the
structure sheaf, here written as the pullback of the structure sheaf along any `q : Y ⟶ W`. -/
private theorem nonempty_iso_pullback_unit {Y Z W : Scheme.{u}} (p : Y ⟶ Z) (q : Y ⟶ W)
    (x : ofScheme Z) (hx : schemePullbackClass p x = 0) :
    Nonempty (pb(p) rep(Z, x) ≅ pb(q) (SheafOfModules.unit W.ringCatSheaf)) :=
  ((schemePullbackClass_eq_zero_iff_nonempty_iso_unit p x).1 hx).map
    fun e ↦ e ≪≫ (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso q).symm

/-- The modules of two Picard classes with the same pullback have isomorphic pullbacks. -/
private theorem nonempty_iso_pullback_picardRepresentative {Y Z₁ Z₂ : Scheme.{u}} (p : Y ⟶ Z₁)
    (q : Y ⟶ Z₂) (x : ofScheme Z₁) (y : ofScheme Z₂)
    (h : schemePullbackClass p x = schemePullbackClass q y) :
    Nonempty (pb(p) rep(Z₁, x) ≅ pb(q) rep(Z₂, y)) := by
  have hx := (picardRepresentative Z₁.toRingedSpace x).property
  have hy := (picardRepresentative Z₂.toRingedSpace y).property
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _
    (DCAG.RingedSpace.modulePullback_isInvertible_of p.toLRSHom.toShHom _ hx)
    (DCAG.RingedSpace.modulePullback_isInvertible_of q.toLRSHom.toShHom _ hy)).1 ?_
  refine ((pullbackClass_classOf p.toLRSHom.toShHom _ hx).symm.trans ?_).trans
    (pullbackClass_classOf q.toLRSHom.toShHom _ hy)
  rw [classOf_picardRepresentative, classOf_picardRepresentative]
  exact h

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-- The fibre product of three morphisms of test schemes. -/
def bigFppfOverChosenPullback₃ {U V W T : BigFppfOver B S hS} (a : U ⟶ T) (b : V ⟶ T)
    (c : W ⟶ T) :
    ChosenPullback₃ (bigFppfOverChosenPullback B hS a b)
      (bigFppfOverChosenPullback B hS b c) (bigFppfOverChosenPullback B hS a c) :=
  DCAG.Limits.chosenPullback₃OfChosenPullback _ _ _
    (bigFppfOverChosenPullback B hS (bigFppfOverChosenPullback B hS a b).p₂
      (bigFppfOverChosenPullback B hS b c).p₁)

variable (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)
  (hO : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)

include hσ hO in
/-- **Two Picard classes of `X_T` that are trivial along the section and have the same image in
`Pic_{X/S}(T)` are equal.** -/
theorem eq_of_schemePullbackClass_baseChangeSection_eq_zero (T : BigFppfOver B S hS)
    (a b : picardAt B hX hS f T)
    (ha : schemePullbackClass (baseChangeSection B hX hS f σ hσ T) a = 0)
    (hb : schemePullbackClass (baseChangeSection B hX hS f σ hσ T) b = 0)
    (hab : toPicardFunctorHom B hX hS f T a = toPicardFunctorHom B hX hS f T b) : a = b := by
  obtain ⟨N, hN⟩ := (exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom B hX hS f σ hσ hO
    T (a - b)).1 (by rw [map_sub, hab, sub_self])
  have hN₀ : N = 0 :=
    (schemePullbackClass_baseChangeSection_baseChangeProj B hX hS f σ hσ T N).symm.trans <|
      (congrArg _ hN).trans <| (map_sub (schemePullbackClassHom
        (baseChangeSection B hX hS f σ hσ T)) a b).trans (sub_eq_zero.2 (ha.trans hb.symm))
  subst hN₀
  exact sub_eq_zero.1 (hN.symm.trans
    (map_zero (schemePullbackClassHom (baseChangeProj B hX hS f T))))

/-! ### Gluing of Picard classes -/

variable {T : BigFppfOver B S hS} (E : PreZeroHypercover.{u + 1} T)
  (x : ∀ i, picardAt B hX hS f (E.X i))
  (hx : ∀ i, schemePullbackClass (baseChangeSection B hX hS f σ hσ (E.X i)) (x i) = 0)
  (hxx : ∀ (V : BigFppfOver B S hS) (i j : E.I₀) (a : V ⟶ E.X i) (b : V ⟶ E.X j),
    a ≫ E.f i = b ≫ E.f j → picardMap B hX hS f a (x i) = picardMap B hX hS f b (x j))

include hO hxx in
/-- Restricting homomorphisms between the modules of `x i` and `x j` over `X_V` along the section
is bijective. -/
private theorem bijective_pullHom_baseChangeSection {V : BigFppfOver B S hS} (q : V ⟶ T)
    {i j : E.I₀} (a : V ⟶ E.X i) (b : V ⟶ E.X j) (ha : a ≫ E.f i = q) (hb : b ≫ E.f j = q) :
    Function.Bijective fun φ :
        pb(baseChangeMap B hX hS f a) rep(baseChange B hX hS f (E.X i), x i) ⟶
          pb(baseChangeMap B hX hS f b) rep(baseChange B hX hS f (E.X j), x j) ↦
      LocallyDiscreteOpToCat.pullHom φ (baseChangeSection B hX hS f σ hσ V)
        (baseChangeSection B hX hS f σ hσ V ≫ baseChangeMap B hX hS f a)
        (baseChangeSection B hX hS f σ hσ V ≫ baseChangeMap B hX hS f b) rfl rfl :=
  bijective_pullHom_section' (baseChangeMap B hX hS f a) (baseChangeMap B hX hS f b)
    (baseChangeProj B hX hS f V) (baseChangeSection B hX hS f σ hσ V)
    (baseChangeSection_comp_snd B hX hS f σ hσ V) (hO V) _ _
    (picardRepresentative (baseChange B hX hS f (E.X i)).toRingedSpace (x i)).property
    (picardRepresentative (baseChange B hX hS f (E.X j)).toRingedSpace (x j)).property
    (nonempty_iso_pullback_picardRepresentative _ _ _ _
      (hxx V i j a b (ha.trans hb.symm))).some _ _ rfl rfl

/-- The isomorphism from the module of `x i` over `X_V` to that of `x j` that is compatible with
the trivializations along the section. -/
private def gluingHom {V : BigFppfOver B S hS} (q : V ⟶ T) {i j : E.I₀} (a : V ⟶ E.X i)
    (b : V ⟶ E.X j) (ha : a ≫ E.f i = q) (hb : b ≫ E.f j = q) :
    pb(baseChangeMap B hX hS f a) rep(baseChange B hX hS f (E.X i), x i) ⟶
      pb(baseChangeMap B hX hS f b) rep(baseChange B hX hS f (E.X j), x j) :=
  normalizedHom (F := modulePullbackPseudofunctor) (BigFppfOver.toScheme B S hS)
    (baseChangeFunctor B hX hS f) (baseChangeSectionNatTrans B hX hS f σ hσ) E.f
    (fun i ↦ rep(baseChange B hX hS f (E.X i), x i))
    (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf)
    (fun i ↦ (nonempty_iso_pullback_unit (baseChangeSection B hX hS f σ hσ (E.X i))
      (B.inclusion.map (E.f i).left) (x i) (hx i)).some)
    (fun q _ _ a b ha hb ↦
      bijective_pullHom_baseChangeSection B hX hS f σ hσ hO E x hxx q a b ha hb) q a b ha hb

/-- The base change to `X` of a family of test schemes over `T`, as a family over `X_T`. -/
def baseChangeHypercover (T : BigFppfOver B S hS) (E : PreZeroHypercover.{u + 1} T) :
    PreZeroHypercover.{u + 1} (baseChange B hX hS f T) where
  I₀ := E.I₀
  X i := baseChange B hX hS f (E.X i)
  f i := baseChangeMap B hX hS f (E.f i)

include hx hO hxx in
/-- The modules of the classes `x i` are the components of a quasi-coherent descent datum. -/
private theorem exists_quasicoherentDescentData :
    ∃ D : QuasicoherentDescentData (baseChangeHypercover B hX hS f T E).f,
      ∀ i, Nonempty (D.component i ≅ rep(baseChange B hX hS f (E.X i), x i)) := by
  let c (i j : E.I₀) := bigFppfOverChosenPullback B hS (E.f i) (E.f j)
  let c₃ (i j k : E.I₀) := bigFppfOverChosenPullback₃ B hS (E.f i) (E.f j) (E.f k)
  have h (i j : E.I₀) :=
    isPullback_baseChangeMap_bigFppfOverChosenPullback B hX hS f (E.f i) (E.f j)
  have h₃ (i j k : E.I₀) :=
    isPullback_baseChangeMap_bigFppfOverChosenPullback B hX hS f (c i j).p₂ (c j k).p₁
  let Q := baseChangeFunctor B hX hS f
  let D := diagramDescentData (F := modulePullbackPseudofunctor) Q c c₃ h h₃
    (fun i ↦ rep(baseChange B hX hS f (E.X i), x i))
    (fun q _ _ a b ha hb ↦ gluingHom B hX hS f σ hσ hO E x hx hxx q a b ha hb)
    (fun q _ a ha ↦ normalizedHom_self _ _ _ _ _ _ _ _ q a ha)
    (fun q _ _ _ a b c ha hb hc ↦ normalizedHom_comp _ _ _ _ _ _ _ _ q a b c ha hb hc)
    (fun r q _ _ a b ha hb ↦ normalizedHom_pull _ _ _ _ _ _ _ _ r q a b ha hb)
  exact ⟨⟨(DescentData'.toDescentDataFunctor modulePullbackPseudofunctor
      (fun i j ↦ mapChosenPullback Q (c i j) (h i j)) (mapChosenPullback₃ Q c c₃ h h₃)).obj D,
    fun i ↦ isQuasicoherent_of_isInvertible _
      (picardRepresentative (baseChange B hX hS f (E.X i)).toRingedSpace (x i)).property⟩,
    fun i ↦ ⟨Iso.refl _⟩⟩

include hσ hO hx hxx in
/-- **Gluing of Picard classes**: classes on the base changes of a covering family of `T` that are
trivial along the sections and agree over common refinements come from a Picard class
of `X_T`. -/
theorem exists_picardMap_eq (hE : BigFppfOver.IsCovering B S hS ⟨T, E⟩) :
    ∃ c : picardAt B hX hS f T, ∀ i, picardMap B hX hS f (E.f i) c = x i := by
  obtain ⟨D, hD⟩ := exists_quasicoherentDescentData B hX hS f σ hσ hO E x hx hxx
  have hcov : (baseChangeHypercover B hX hS f T E).presieve₀ ∈
      Scheme.fpqcPrecoverage.{u} (baseChange B hX hS f T) :=
    baseChange_presieve_mem_fpqcPrecoverage B hX hS f T E hE
  obtain ⟨M, hMq, hM⟩ := exists_isQuasicoherent_nonempty_iso_component
    (baseChangeHypercover B hX hS f T E) hcov D
  have hMi : DCAG.SheafOfModules.IsInvertible (baseChange B hX hS f T).presheaf
      (baseChange B hX hS f T).ringCatSheaf.2 M :=
    isInvertible_of_pullback_fpqcCover M hMq ⟨baseChangeHypercover B hX hS f T E, hcov⟩ fun i ↦
      isInvertible_of_iso ((hM i).some.trans (hD i).some).symm
        (picardRepresentative (baseChange B hX hS f (E.X i)).toRingedSpace (x i)).property
  exact ⟨DCAG.SheafOfModules.picardClass _ _ M hMi, fun i ↦
    (pullbackClass_classOf (baseChangeMap B hX hS f (E.f i)).toLRSHom.toShHom M hMi).trans <|
      ((DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
        ⟨(hM i).some.trans (hD i).some⟩).trans
        (classOf_picardRepresentative (baseChange B hX hS f (E.X i)).toRingedSpace (x i))⟩

/-! ### Surjectivity -/

include σ hσ hO in
/-- **Exactness of `0 → Pic(T) → Pic(X_T) → Pic_{X/S}(T) → 0` at `Pic_{X/S}(T)`**: the
homomorphism `Pic(X_T) → Pic_{X/S}(T)` is surjective. -/
@[stacks 0B9N "surjectivity"]
theorem surjective_toPicardFunctorHom (T : BigFppfOver B S hS) :
    Function.Surjective (toPicardFunctorHom B hX hS f T) := by
  intro y
  obtain ⟨E, hE, x, hx, hxy⟩ := exists_isCovering_normalizedClass B hX hS f σ hσ T y
  have hxV (V : BigFppfOver B S hS) (i : E.I₀) (a : V ⟶ E.X i) :
      schemePullbackClass (baseChangeSection B hX hS f σ hσ V)
        (picardMap B hX hS f a (x i)) = 0 := by
    refine (schemePullbackClass_baseChangeSection_natural B hX hS f σ hσ a (x i)).trans ?_
    rw [hx i]
    exact map_zero (schemePullbackClassHom ((BigFppfOver.toScheme B S hS).map a))
  have hyV (V : BigFppfOver B S hS) (i : E.I₀) (a : V ⟶ E.X i) :
      toPicardFunctorHom B hX hS f V (picardMap B hX hS f a (x i)) =
        (picardFunctor B hX hS f).map (a ≫ E.f i).op y := by
    refine (map_toPicardFunctorHom B hX hS f a (x i)).symm.trans ?_
    rw [hxy i]
    exact (ConcreteCategory.congr_hom
      ((picardFunctor B hX hS f).map_comp (E.f i).op a.op) y).symm
  obtain ⟨c, hc⟩ := exists_picardMap_eq B hX hS f σ hσ hO E x hx
    (fun V i j a b hab ↦ eq_of_schemePullbackClass_baseChangeSection_eq_zero B hX hS f σ hσ hO V
      _ _ (hxV V i a) (hxV V j b) (by rw [hyV, hyV, hab])) hE
  refine ⟨c, eq_of_forall_map_eq B hX hS f E.f (ofArrows_mem_topology_of_isCovering B hS hE)
    fun i ↦ ?_⟩
  exact (map_toPicardFunctorHom B hX hS f (E.f i) c).trans
    ((congrArg (toPicardFunctorHom B hX hS f (E.X i)) (hc i)).trans (hxy i))

end DCAG.PicardFunctor

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineVeroneseNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjFunctorSurjective
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleMorphismConverse
public import SchemeTheory.ConstructionsOfSchemes.OrderedOpenCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleRoundTrip
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict

/-!
# The pullback of the graded map induced by a quadruple

Let `g : T' ⟶ T` be a morphism of schemes over `S` and `L` an invertible module on `T`.  The
comparison of the iterated with the integral tensor powers of `L` commutes with pullback, and the
map that the pullback of `ψ` induces on sections is the pullback of that induced by `ψ`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.pullPowCompare_eq_powComparePull`: the comparison of
  tensor powers commutes with pullback.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.sectionHom_pullback` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.globalSectionHom_pullback`: the maps on
  sections.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.SectionProduct (hStruct)
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare)
open DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackCotensorator
  pullbackCotensorator_whiskerRight pullbackNatTensorPowIso_inv_succ pullbackTensorModules
  tensorModulesMap)
open DCAG.AlgebraicGeometry.ProjChartRatioPullback (pullbackNatTensorPowIso)
open DCAG.AmplePullbackPart1 (tensorIsoTensorModules)
open DCAG.TensorSheafSpellingIso (pullbackCotensorator_comp_tensorIso
  tensorIsoTensorModules_naturality tensorSheafMap_id_right_eq_whiskerRight)
open RingedSpaceModuleAdjunction (opensMap)

universe u v

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

section Recursion

variable {D : Type u} [Category.{v} D]

/-- In a composite, `e⁻¹ ≫ e` cancels. -/
private theorem comp_inv_comp_hom {A B C E : D} (a : A ⟶ B) (e : C ≅ E) (b : B ⟶ E) :
    (a ≫ b ≫ e.inv) ≫ e.hom = a ≫ b := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [MonoidalCategory D]

/-- Right whiskerings by the same object in the middle of a composite compose. -/
private theorem comp_whiskerRight_step {X₁ X₀ Z Y₀ Y₁ : D} (M : D) (u : X₁ ⟶ X₀ ⊗ M)
    (v : Y₀ ⊗ M ⟶ Y₁) (a : X₀ ⟶ Z) (b : Z ⟶ Y₀) :
    (u ≫ (a ▷ M)) ≫ ((b ▷ M) ≫ v) = u ≫ ((a ≫ b) ▷ M) ≫ v := by
  simp

omit [MonoidalCategory D] in
/-- A composite of three factorizations and three commutative squares. -/
private theorem rec_step_of_squares {X₁ W₁ W₂ W₃ Y₁ C₀ C₁ C₂ C₃ C₄ : D}
    (pc1 : X₁ ⟶ W₃) (mw : X₁ ⟶ W₁) (mt : W₁ ⟶ W₂) (ms : W₂ ⟶ W₃) (lp1 : W₃ ⟶ Y₁)
    (ptc : W₂ ⟶ C₃) (lpbM : C₃ ⟶ C₄) (succM : C₄ ⟶ Y₁)
    (cotA : W₁ ⟶ C₁) (tisoA : C₁ ⟶ C₃) (tisoM : C₂ ⟶ C₄) (lpbw : C₁ ⟶ C₂)
    (cotN : X₁ ⟶ C₀) (mpcw : C₀ ⟶ C₁) (w : C₀ ⟶ C₂)
    (e1 : pc1 = mw ≫ mt ≫ ms) (e3 : ms ≫ lp1 = ptc ≫ lpbM ≫ succM)
    (e4 : cotA ≫ tisoA = mt ≫ ptc) (e5 : tisoA ≫ lpbM = lpbw ≫ tisoM)
    (e6 : mw ≫ cotA = cotN ≫ mpcw) (e7 : mpcw ≫ lpbw = w) :
    pc1 ≫ lp1 = cotN ≫ w ≫ (tisoM ≫ succM) := by
  subst e1 e7
  simp only [Category.assoc, e3, ← reassoc_of% e4, reassoc_of% e5, reassoc_of% e6]

/-- Two families of morphisms that satisfy the same recursion by right whiskering, with the same
value in degree `0`, are equal. -/
theorem eq_of_whiskerRight_rec {X Y : ℕ → D} {M : D} (Φ Θ : ∀ n, X n ⟶ Y n)
    (u : ∀ n, X (n + 1) ⟶ X n ⊗ M) (v : ∀ n, Y n ⊗ M ⟶ Y (n + 1)) (h0 : Φ 0 = Θ 0)
    (hΦ : ∀ n, Φ (n + 1) = u n ≫ (Φ n ▷ M) ≫ v n)
    (hΘ : ∀ n, Θ (n + 1) = u n ≫ (Θ n ▷ M) ≫ v n) : ∀ n, Φ n = Θ n
  | 0 => h0
  | n + 1 => (hΦ n).trans
      ((congrArg (fun w ↦ u n ≫ (w ▷ M) ≫ v n)
        (eq_of_whiskerRight_rec Φ Θ u v h0 hΦ hΘ n)).trans (hΘ n).symm)

end Recursion

section PowCompare

variable {T : Scheme.{u}} (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L]

/-- The comparison of the iterated with the integral tensor power in degree `n + 1`, in terms of
that in degree `n`. -/
theorem powCompare_succIso (n : ℕ) :
    powCompare L (n + 1)
      = whiskerRightIso (powCompare L n) L ≪≫
        tensorIsoTensorModules T ((laurent L).piece (n : ℤ)) L ≪≫
        LaurentPullback.succIso L (n : ℤ) :=
  ((DCAG.SectionRingProjTheta.powIso_eq_tensorPowerCompare
      T.presheaf (hStruct T) L (n + 1)).symm.trans
    (DCAG.SectionRingProjTheta.powIso_succ T.presheaf (hStruct T) L n)).trans
    (congrArg (fun e ↦ whiskerRightIso e L ≪≫
        tensorIsoTensorModules T ((laurent L).piece (n : ℤ)) L ≪≫
        LaurentPullback.succIso L (n : ℤ))
      (DCAG.SectionRingProjTheta.powIso_eq_tensorPowerCompare T.presheaf (hStruct T) L n))

/-- The form of `powCompare_succIso` for the morphisms. -/
theorem powCompare_succ (n : ℕ) :
    (powCompare L (n + 1)).hom
      = ((powCompare L n).hom ▷ L) ≫
        (tensorIsoTensorModules T ((laurent L).piece (n : ℤ)) L).hom ≫
        (LaurentPullback.succIso L (n : ℤ)).hom :=
  congrArg Iso.hom (powCompare_succIso L n)

end PowCompare

section Square

variable {T' T : Scheme.{u}} (g : T' ⟶ T) (L : T.Modules)
  [DCAG.Ample.IsInvertibleModule T L]

/-- The pullback of the iterated tensor power, followed by the comparison for `g^*L`. -/
def pullPowCompare (n : ℕ) :
    (Scheme.Modules.pullback g).obj (tensorPow L n) ⟶
      (laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ) :=
  (pullbackNatTensorPowIso g L n).inv ≫
    (powCompare (LaurentPullback.pullbackModule g L) n).hom

/-- The pullback of the comparison for `L`, followed by the pullback of the integral tensor power.
-/
def powComparePull (n : ℕ) :
    (Scheme.Modules.pullback g).obj (tensorPow L n) ⟶
      (laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ) :=
  (Scheme.Modules.pullback g).map (powCompare L n).hom ≫ laurentPullback g L (n : ℤ)

/-- The recursion for `pullPowCompare`. -/
theorem pullPowCompare_succ (n : ℕ) :
    pullPowCompare g L (n + 1)
      = pullbackCotensorator g (tensorPow L n) L ≫
        (pullPowCompare g L n ▷ LaurentPullback.pullbackModule g L) ≫
        ((tensorIsoTensorModules T'
            ((laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ))
            (LaurentPullback.pullbackModule g L)).hom ≫
          (LaurentPullback.succIso (LaurentPullback.pullbackModule g L) (n : ℤ)).hom) := by
  refine Eq.trans ?_ (comp_whiskerRight_step _ _ _ _ _)
  exact (congrArg (fun z ↦ z ≫ (powCompare (LaurentPullback.pullbackModule g L) (n + 1)).hom)
      (pullbackNatTensorPowIso_inv_succ g L n)).trans
    (congrArg (fun z ↦ (pullbackCotensorator g (tensorPow L n) L ≫
        ((pullbackNatTensorPowIso g L n).inv ▷ LaurentPullback.pullbackModule g L)) ≫ z)
      (powCompare_succ (LaurentPullback.pullbackModule g L) n))

/-- The isomorphism `tensorIsoTensorModules` is compatible with the pullback of the integral tensor
powers. -/
private theorem tensorIsoTensorModules_hom_comp_laurentPullback (n : ℕ) :
    (tensorIsoTensorModules T' ((Scheme.Modules.pullback g).obj
        ((laurent L).piece (n : ℤ))) (LaurentPullback.pullbackModule g L)).hom ≫
      tensorModulesMap T' (laurentPullback g L (n : ℤ))
        (𝟙 (LaurentPullback.pullbackModule g L))
    = (@MonoidalCategoryStruct.whiskerRight T'.Modules _ _ _ _
          (laurentPullback g L (n : ℤ)) (LaurentPullback.pullbackModule g L)) ≫
      (tensorIsoTensorModules T' ((laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ))
        (LaurentPullback.pullbackModule g L)).hom :=
  (tensorIsoTensorModules_naturality T' (laurentPullback g L (n : ℤ))
      (𝟙 (LaurentPullback.pullbackModule g L))).symm.trans
    (congrArg (fun z ↦ z ≫ (tensorIsoTensorModules T'
        ((laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ))
        (LaurentPullback.pullbackModule g L)).hom)
      (@MonoidalCategory.tensorHom_id T'.Modules _ _ _ _ (laurentPullback g L (n : ℤ))
        (LaurentPullback.pullbackModule g L)))

/-- The recursion for `powComparePull`, which is that for `pullPowCompare`. -/
theorem powComparePull_succ (n : ℕ) :
    powComparePull g L (n + 1)
      = pullbackCotensorator g (tensorPow L n) L ≫
        (powComparePull g L n ▷ LaurentPullback.pullbackModule g L) ≫
        ((tensorIsoTensorModules T'
            ((laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ))
            (LaurentPullback.pullbackModule g L)).hom ≫
          (LaurentPullback.succIso (LaurentPullback.pullbackModule g L) (n : ℤ)).hom) :=
  have e1 : (Scheme.Modules.pullback g).map (powCompare L (n + 1)).hom
      = (Scheme.Modules.pullback g).map ((powCompare L n).hom ▷ L) ≫
        (Scheme.Modules.pullback g).map
            (tensorIsoTensorModules T ((laurent L).piece (n : ℤ)) L).hom ≫
          (Scheme.Modules.pullback g).map (LaurentPullback.succIso L (n : ℤ)).hom :=
    (congrArg (fun z ↦ (Scheme.Modules.pullback g).map z) (powCompare_succ L n)).trans
      (((Scheme.Modules.pullback g).map_comp _ _).trans
        (congrArg (fun z ↦ (Scheme.Modules.pullback g).map ((powCompare L n).hom ▷ L) ≫ z)
          ((Scheme.Modules.pullback g).map_comp _ _)))
  rec_step_of_squares _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1
    ((laurentPullback_succIso g L (n : ℤ)).trans
      (congrArg (fun z ↦ DCAG.PullbackTensorCoherence.pullbackTensorComparison
            (ringedSpaceHom g) ((laurent L).piece (n : ℤ)) L ≫ z ≫
          (LaurentPullback.succIso (LaurentPullback.pullbackModule g L) (n : ℤ)).hom)
        (tensorSheafMap_id_right_eq_whiskerRight T'.toRingedSpace (laurentPullback g L (n : ℤ))
          (LaurentPullback.pullbackModule g L)).symm))
    (pullbackCotensorator_comp_tensorIso T g ((laurent L).piece (n : ℤ)) L)
    (tensorIsoTensorModules_hom_comp_laurentPullback g L n)
    (pullbackCotensorator_whiskerRight g (powCompare L n).hom L)
    (MonoidalCategory.comp_whiskerRight _ _ _).symm

/-- In degree `0`, `pullPowCompare` and `powComparePull` agree. -/
theorem pullPowCompare_zero :
    pullPowCompare g L 0 = powComparePull g L 0 :=
  have h : DCAG.PullbackUnitSection.unitPullbackHom g ≫
        (DCAG.SectionRingGeometric.unitComparison T').hom
      = (Scheme.Modules.pullback g).map (DCAG.SectionRingGeometric.unitComparison T).hom ≫
        laurentPullback g L (0 : ℤ) :=
    (congrArg (fun z ↦ z ≫ (DCAG.SectionRingGeometric.unitComparison T').hom)
        (DCAG.TensorSheafSpellingIso.unitPullbackHom_eq_pullbackUnitComparison T g)).trans
      ((comp_inv_comp_hom _ (DCAG.SectionRingGeometric.unitComparison T') _).trans
        (congrArg (fun z ↦ (Scheme.Modules.pullback g).map
            (DCAG.SectionRingGeometric.unitComparison T).hom ≫ z)
          (laurentPullback_zero g L).symm))
  (congrArg (fun z ↦ z ≫ (powCompare (LaurentPullback.pullbackModule g L) 0).hom)
    (DCAG.AlgebraicGeometry.ProjChartSectionPullback.pullbackNatTensorPowIso_inv_zero
      (j := g) (L := L))).trans h

/-- The comparison of the iterated with the integral tensor powers of an invertible module commutes
with pullback. -/
theorem pullPowCompare_eq_powComparePull (n : ℕ) :
    pullPowCompare g L n = powComparePull g L n :=
  eq_of_whiskerRight_rec (pullPowCompare g L) (powComparePull g L)
    (fun n ↦ pullbackCotensorator g (tensorPow L n) L)
    (fun n ↦ (tensorIsoTensorModules T'
        ((laurent (LaurentPullback.pullbackModule g L)).piece (n : ℤ))
        (LaurentPullback.pullbackModule g L)).hom ≫
      (LaurentPullback.succIso (LaurentPullback.pullbackModule g L) (n : ℤ)).hom)
    (pullPowCompare_zero g L) (pullPowCompare_succ g L) (powComparePull_succ g L) n

end Square

namespace Twisting

variable {T' T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The map that `g^*ψ` induces on sections is the pullback along `g` of that induced by `ψ`. -/
theorem sectionHom_pullback (ψ : Twisting f A d L) (g : T' ⟶ T) (k : ℤ)
    (U : (Opens S.toRingedSpace.carrier)ᵒᵖ) (a : (A.piece (k * d)).val.obj U) :
    (ψ.pullback g).sectionHom k U a
      = (laurentPullback g L k).val.app
            ((opensMap (ringedSpaceHom g)).op.obj ((opensMap (ringedSpaceHom f)).op.obj U))
          (pullbackUnit (ringedSpaceHom g)
            ((laurent L).piece k) ((opensMap (ringedSpaceHom f)).op.obj U)
            (ψ.sectionHom k U a)) :=
  congrArg (fun z ↦ (laurentPullback g L k).val.app
      ((opensMap (ringedSpaceHom (g ≫ f))).op.obj U) z)
    ((congrArg (fun z ↦ ((pullbackFunctor (ringedSpaceHom g)).map (ψ.app k)).val.app
          ((opensMap (ringedSpaceHom (g ≫ f))).op.obj U) z)
        (DCAG.PullbackCompMonoidal.comparison_pullbackUnit
          (ringedSpaceHom f) (ringedSpaceHom g) (A.piece (k * d)) U a)).trans
      (pullbackUnit_naturality (f := ringedSpaceHom g) (ψ.app k)
        ((opensMap (ringedSpaceHom f)).op.obj U)
        (pullbackUnit (ringedSpaceHom f) (A.piece (k * d)) U a)))

/-- The map that `g^*ψ` induces on global sections is the pullback along `g` of that induced by `ψ`.
-/
theorem globalSectionHom_pullback (ψ : Twisting f A d L) (g : T' ⟶ T) (k : ℤ)
    (a : (A.piece (k * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))) :
    (ψ.pullback g).globalSectionHom k a
      = (laurentPullback g L k).val.app (op (⊤ : Opens T'.toRingedSpace.carrier))
          (pullbackUnit (ringedSpaceHom g) ((laurent L).piece k)
            (op (⊤ : Opens T.toRingedSpace.carrier)) (ψ.globalSectionHom k a)) :=
  (globalSectionHom_eq_sectionHom (ψ.pullback g) k a).trans
    ((sectionHom_pullback ψ g k (op (⊤ : Opens S.toRingedSpace.carrier)) a).trans
      (congrArg (fun z ↦ (laurentPullback g L k).val.app
          (op (⊤ : Opens T'.toRingedSpace.carrier))
          (pullbackUnit (ringedSpaceHom g) ((laurent L).piece k)
            (op (⊤ : Opens T.toRingedSpace.carrier)) z))
        (globalSectionHom_eq_sectionHom ψ k a).symm))

end Twisting

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

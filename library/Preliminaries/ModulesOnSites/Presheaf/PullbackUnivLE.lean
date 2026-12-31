/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Preliminaries.ModulesOnSites.Sheaf.FreeYonedaUnivLE

/-!
# Pushforward of presheaves of modules is a right adjoint, for independent universes

Let `F : C ⥤ D` be a functor and `φ : S ⟶ F.op ⋙ R` a morphism of presheaves of rings. The universes
of the objects, morphisms and rings are at most that of the modules, and otherwise independent.

## Main definitions

* `PresheafOfModules.isColimitPresentationCokernelCofork`: every presheaf of modules is a cokernel
  of a morphism between coproducts of free presheaves of modules on representable presheaves.

## Main results

* `PresheafOfModules.isRightAdjoint_pushforward_of_univLE`: the pushforward along `φ` is a right
  adjoint.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

universe v w u w' u' r

open CategoryTheory CategoryTheory.Limits Opposite

namespace PresheafOfModules

section Presentation

variable {C : Type u} [Category.{w} C] (R : Cᵒᵖ ⥤ RingCat.{r})
  [∀ X, Small.{v} (R.obj X)] [LocallySmall.{v} C]

omit [∀ X, Small.{v} (R.obj X)] [LocallySmall.{v} C] in
/-- Two morphisms of presheaves of modules are equal if they agree on all sections. -/
theorem hom_ext_sections {M N : PresheafOfModules.{v} R} {u u' : M ⟶ N}
    (h : ∀ (U : C) (x : M.obj (op U)), u.app (op U) x = u'.app (op U) x) : u = u' :=
  PresheafOfModules.hom_ext fun Y ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ h Y.unop x)

/-- The section of the morphism of `x` is `x`. -/
theorem freeYonedaShrinkEquiv_fromFreeYonedaShrink {M : PresheafOfModules.{v} R} {U : C}
    (x : M.obj (op U)) :
    freeYonedaShrinkEquiv R (fromFreeYonedaShrink R x) = x :=
  (freeYonedaShrinkEquiv R).apply_symm_apply x

/-- Two morphisms agree at a section `x` if their composites with the morphism of `x` agree. -/
theorem app_eq_of_fromFreeYonedaShrink_comp_eq {M N : PresheafOfModules.{v} R} {u u' : M ⟶ N}
    {U : C} (x : M.obj (op U))
    (h : fromFreeYonedaShrink R x ≫ u = fromFreeYonedaShrink R x ≫ u') :
    u.app (op U) x = u'.app (op U) x := by
  have h₁ := congrArg (freeYonedaShrinkEquiv R) h
  rw [freeYonedaShrinkEquiv_comp, freeYonedaShrinkEquiv_comp,
    freeYonedaShrinkEquiv_fromFreeYonedaShrink] at h₁
  exact h₁

variable [Small.{v} C]

/-- The pairs `(U, x)` of an object `U` and a section `x` of `M` over `U`. -/
abbrev presentationIndex (M : PresheafOfModules.{v} R) : Type (max u v) :=
  Σ U : C, (M.obj (op U) : Type v)

/-- The family of free presheaves of modules on representables indexed by
`presentationIndex R M`: the index `(U, x)` contributes the free module on the representable
at `U`. -/
abbrev presentationFamily (M : PresheafOfModules.{v} R) :
    presentationIndex R M → PresheafOfModules.{v} R := fun i ↦
  (freeObjShrink R (yoneda.obj i.1) : PresheafOfModules.{v} R)

/-- The canonical morphism from the coproduct of the free presheaves of modules of the pairs `(U,
x)` to `M`. -/
def fromPresentation (M : PresheafOfModules.{v} R) : ∐ presentationFamily R M ⟶ M :=
  Sigma.desc fun i ↦ fromFreeYonedaShrink R i.2

/-- On the summand of `(U, x)`, `fromPresentation R M` is the morphism of the section `x`. -/
@[reassoc]
lemma ι_fromPresentation (M : PresheafOfModules.{v} R) (U : C) (x : M.obj (op U)) :
    Sigma.ι (presentationFamily R M) (⟨U, x⟩ : presentationIndex R M) ≫
        fromPresentation R M =
      fromFreeYonedaShrink R x :=
  Sigma.ι_comp_desc _ _

/-- Every presheaf of modules is a quotient of a coproduct of free presheaves of modules on
representable presheaves. -/
instance epi_fromPresentation (M : PresheafOfModules.{v} R) :
    Epi (fromPresentation R M) where
  left_cancellation u u' h :=
    hom_ext_sections R fun U x ↦
      app_eq_of_fromFreeYonedaShrink_comp_eq R x (by
        rw [← ι_fromPresentation R M U x, Category.assoc, Category.assoc, h])

/-- The morphism between coproducts of free presheaves of modules with cokernel `M`. -/
def toPresentation (M : PresheafOfModules.{v} R) :
    ∐ presentationFamily R (kernel (fromPresentation R M)) ⟶ ∐ presentationFamily R M :=
  fromPresentation R (kernel (fromPresentation R M)) ≫ kernel.ι _

/-- The composite of `toPresentation R M` and `fromPresentation R M` is zero. -/
@[reassoc (attr := simp)]
lemma toPresentation_fromPresentation (M : PresheafOfModules.{v} R) :
    toPresentation R M ≫ fromPresentation R M = 0 :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun α ↦ fromPresentation R (kernel (fromPresentation R M)) ≫ α)
      (kernel.condition (fromPresentation R M))).trans comp_zero)

/-- The cokernel cofork presenting `M` as a cokernel of `toPresentation R M`. -/
abbrev presentationCokernelCofork (M : PresheafOfModules.{v} R) :
    CokernelCofork (toPresentation R M) :=
  CokernelCofork.ofπ _ (toPresentation_fromPresentation R M)

/-- Every presheaf of modules is a cokernel of a morphism between coproducts of free presheaves of
modules on representable presheaves. -/
def isColimitPresentationCokernelCofork (M : PresheafOfModules.{v} R) :
    IsColimit (presentationCokernelCofork R M) := by
  let S₀ := ShortComplex.mk _ _ (toPresentation_fromPresentation R M)
  let T₀ := ShortComplex.mk _ _ (kernel.condition (fromPresentation R M))
  let ψ : S₀ ⟶ T₀ :=
    { τ₁ := fromPresentation R (kernel (fromPresentation R M))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
    (T₀.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

end Presentation

section Pullback

variable {C : Type u} [Category.{w} C] {D : Type u'} [Category.{w'} D] {F : C ⥤ D}
  {R : Dᵒᵖ ⥤ RingCat.{r}} {S : Cᵒᵖ ⥤ RingCat.{r}} (φ : S ⟶ F.op ⋙ R)
  [∀ X, Small.{v} (R.obj X)] [∀ X, Small.{v} (S.obj X)]
  [LocallySmall.{v} C] [LocallySmall.{v} D]

/-- The free presheaf of modules on the presheaf represented by `F(X)` is the value of the partial
left adjoint at that on the presheaf represented by `X`. -/
def pushforwardCompCoyonedaFreeYonedaShrinkCorepresentableBy (X : C) :
    (pushforward.{v} φ ⋙ coyoneda.obj
        (op (freeObjShrink S (yoneda.obj X) : PresheafOfModules.{v} S))).CorepresentableBy
      (freeObjShrink R (yoneda.obj (F.obj X)) : PresheafOfModules.{v} R) where
  homEquiv {M} := (freeYonedaShrinkEquiv R).trans
    (freeYonedaShrinkEquiv (M := (pushforward.{v} φ).obj M) S).symm
  homEquiv_comp {M N} g f := by
    refine (freeYonedaShrinkEquiv (M := (pushforward.{v} φ).obj N) S).injective ?_
    have h₁ : freeYonedaShrinkEquiv (M := (pushforward.{v} φ).obj N) S
          (((freeYonedaShrinkEquiv R).trans
            (freeYonedaShrinkEquiv (M := (pushforward.{v} φ).obj N) S).symm) (f ≫ g)) =
        freeYonedaShrinkEquiv R (f ≫ g) :=
      Equiv.apply_symm_apply _ _
    have h₂ : freeYonedaShrinkEquiv (M := (pushforward.{v} φ).obj M) S
          (((freeYonedaShrinkEquiv R).trans
            (freeYonedaShrinkEquiv (M := (pushforward.{v} φ).obj M) S).symm) f) =
        freeYonedaShrinkEquiv R f :=
      Equiv.apply_symm_apply _ _
    exact h₁.trans (congrArg (fun y ↦ g.app (op (F.obj X)) y) h₂.symm)

/-- The partial left adjoint is defined on the free presheaf of modules on a representable presheaf.
-/
lemma pullbackObjIsDefined_freeObjShrink_yoneda (X : C) :
    pullbackObjIsDefined.{v} φ
      (freeObjShrink S (yoneda.obj X) : PresheafOfModules.{v} S) :=
  (pushforwardCompCoyonedaFreeYonedaShrinkCorepresentableBy.{v} φ X).isCorepresentable

variable [Small.{v} C]

/-- The partial left adjoint of the pushforward along `φ` is defined on every presheaf of modules.
-/
theorem pullbackObjIsDefined_eq_top_of_univLE :
    pullbackObjIsDefined.{v} φ = ⊤ := by
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  apply Functor.leftAdjointObjIsDefined_of_isColimit
    (isColimitPresentationCokernelCofork S M)
  have (J : Type v) : HasColimitsOfShape (Discrete J) (PresheafOfModules.{v} R) :=
    have : HasColimitsOfShape (Discrete J) AddCommGrpCat.{v} := AddCommGrpCat.hasColimitsOfShape
    PresheafOfModules.hasColimitsOfShape R (Discrete J)
  rintro (_ | _)
  all_goals
    exact Functor.leftAdjointObjIsDefined_colimit _
      (fun _ ↦ pullbackObjIsDefined_freeObjShrink_yoneda.{v} φ _)

/-- The pushforward of presheaves of modules along `φ` is a right adjoint. -/
@[stacks 03D6 "part (2), presheaves of modules at independent universes"]
instance isRightAdjoint_pushforward_of_univLE :
    (pushforward.{v} φ).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
    (pullbackObjIsDefined_eq_top_of_univLE.{v} φ)

end Pullback

end PresheafOfModules

end

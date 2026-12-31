/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackEssentiallySmallUnivLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.PullbackUnivLE

/-!
# Pushforward of presheaves of modules is a right adjoint, for an essentially small site

Let `F : C ⥤ D` be a functor and `φ : S ⟶ F.op ⋙ R` a morphism of presheaves of rings. Every
presheaf of modules on `C` is a cokernel of a morphism between coproducts of free presheaves of
modules on representable presheaves. A family of objects suffices that meets every isomorphism
class.

## Main definitions

* `PresheafOfModules.isColimitFreePresentationCokernelCofork`: this presentation.

## Main results

* `PresheafOfModules.pullbackObjIsDefined_eq_top_of_family`: the partial left adjoint of the
  pushforward along `φ` is defined on every presheaf of modules if there is such a family in the
  universe of the modules.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

universe v w u w' u' r v'

open CategoryTheory CategoryTheory.Limits Opposite

namespace PresheafOfModules

section Presentation

variable {C : Type u} [Category.{w} C] (R : Cᵒᵖ ⥤ RingCat.{r})
  [∀ X, Small.{v} (R.obj X)] [LocallySmall.{v} C]

omit [∀ X, Small.{v} (R.obj X)] [LocallySmall.{v} C] in
/-- The restriction maps along an isomorphism and its inverse are inverse to each other. -/
lemma restrictₛₗ_inv_op_restrictₛₗ_hom_op {M : PresheafOfModules.{v} R} {U X : C} (e : U ≅ X)
    (x : M.obj (op X)) :
    M.restrictₛₗ e.inv.op (M.restrictₛₗ e.hom.op x) = x := by
  have h : (e.hom.op ≫ e.inv.op : op X ⟶ op X) = 𝟙 (op X) := by
    rw [← op_comp, e.inv_hom_id, op_id]
  have h₁ : M.map (e.hom.op ≫ e.inv.op) x = M.map e.inv.op (M.map e.hom.op x) :=
    M.map_comp_apply _ _ x
  have h₂ : M.map (𝟙 (op X)) x = x := ConcreteCategory.congr_hom (M.map_id _) x
  exact h₁.symm.trans ((M.congr_map_apply h x).trans h₂)

variable {I : Type v} (ι : I → C)

/-- The pairs `(i, x)` of an index `i` and a section `x` of `M` over `ι i`. -/
abbrev freePresentationIndex (M : PresheafOfModules.{v} R) : Type v :=
  Σ i : I, (M.obj (op (ι i)) : Type v)

/-- The family of free presheaves of modules on representables indexed by
`freePresentationIndex R ι M`: the index `(i, x)` contributes the free module on the
representable at `ι i`. -/
abbrev freePresentationDiagram (M : PresheafOfModules.{v} R) :
    freePresentationIndex R ι M → PresheafOfModules.{v} R := fun j ↦
  (freeObjShrink R (yoneda.obj (ι j.1)) : PresheafOfModules.{v} R)

/-- The canonical morphism from the coproduct of the free presheaves of modules of the pairs `(i,
x)` to `M`. -/
def fromFreePresentation (M : PresheafOfModules.{v} R) :
    ∐ freePresentationDiagram R ι M ⟶ M :=
  Sigma.desc fun j ↦ fromFreeYonedaShrink R j.2

/-- On the summand of `(i, x)`, `fromFreePresentation R ι M` is the morphism of the section `x`. -/
@[reassoc]
lemma ι_fromFreePresentation (M : PresheafOfModules.{v} R) (i : I) (x : M.obj (op (ι i))) :
    Sigma.ι (freePresentationDiagram R ι M) (⟨i, x⟩ : freePresentationIndex R ι M) ≫
        fromFreePresentation R ι M =
      fromFreeYonedaShrink R x :=
  Sigma.ι_comp_desc _ _

omit [∀ X, Small.{v} (R.obj X)] [LocallySmall.{v} C] in
/-- Two morphisms of presheaves of modules are equal if they agree on the sections over a family of
objects that meets every isomorphism class. -/
theorem hom_ext_sections_of_family (hι : ∀ X : C, ∃ i, Nonempty (ι i ≅ X))
    {M N : PresheafOfModules.{v} R} {u u' : M ⟶ N}
    (h : ∀ (i : I) (x : M.obj (op (ι i))), u.app (op (ι i)) x = u'.app (op (ι i)) x) :
    u = u' := by
  refine hom_ext_sections R fun X x ↦ ?_
  obtain ⟨i, ⟨e⟩⟩ := hι X
  have key : ∀ w : M ⟶ N, w.app (op X) x =
      N.restrictₛₗ e.inv.op (w.app (op (ι i)) (M.restrictₛₗ e.hom.op x)) := fun w ↦
    (congrArg (fun z ↦ w.app (op X) z) (restrictₛₗ_inv_op_restrictₛₗ_hom_op R e x)).symm.trans
      (naturality_apply w e.inv.op (M.restrictₛₗ e.hom.op x))
  exact (key u).trans
    ((congrArg (fun z ↦ N.restrictₛₗ e.inv.op z) (h i (M.restrictₛₗ e.hom.op x))).trans
      (key u').symm)

/-- Every presheaf of modules is a quotient of a coproduct of free presheaves of modules on the
presheaves represented by the `ι i`, if the `ι i` meet every isomorphism class. -/
theorem epi_fromFreePresentation (hι : ∀ X : C, ∃ i, Nonempty (ι i ≅ X))
    (M : PresheafOfModules.{v} R) :
    Epi (fromFreePresentation R ι M) where
  left_cancellation u u' h :=
    hom_ext_sections_of_family R ι hι fun i x ↦
      app_eq_of_fromFreeYonedaShrink_comp_eq R x (by
        rw [← ι_fromFreePresentation R ι M i x, Category.assoc, Category.assoc, h])

/-- The morphism between coproducts of free presheaves of modules with cokernel `M`. -/
def toFreePresentation (M : PresheafOfModules.{v} R) :
    ∐ freePresentationDiagram R ι (kernel (fromFreePresentation R ι M)) ⟶
      ∐ freePresentationDiagram R ι M :=
  fromFreePresentation R ι (kernel (fromFreePresentation R ι M)) ≫ kernel.ι _

/-- The composite of `toFreePresentation R ι M` with `fromFreePresentation R ι M` is zero. -/
@[reassoc (attr := simp)]
lemma toFreePresentation_fromFreePresentation (M : PresheafOfModules.{v} R) :
    toFreePresentation R ι M ≫ fromFreePresentation R ι M = 0 :=
  (Category.assoc _ _ _).trans
    ((congrArg (fun α ↦ fromFreePresentation R ι (kernel (fromFreePresentation R ι M)) ≫ α)
      (kernel.condition (fromFreePresentation R ι M))).trans comp_zero)

/-- The cokernel cofork presenting `M` as a cokernel of `toFreePresentation R ι M`. -/
abbrev freePresentationCokernelCofork (M : PresheafOfModules.{v} R) :
    CokernelCofork (toFreePresentation R ι M) :=
  CokernelCofork.ofπ _ (toFreePresentation_fromFreePresentation R ι M)

/-- Every presheaf of modules is a cokernel of a morphism between coproducts of free presheaves of
modules on the presheaves represented by the `ι i`, if the `ι i` meet every isomorphism class. -/
def isColimitFreePresentationCokernelCofork (hι : ∀ X : C, ∃ i, Nonempty (ι i ≅ X))
    (M : PresheafOfModules.{v} R) :
    IsColimit (freePresentationCokernelCofork R ι M) := by
  have : Epi (fromFreePresentation R ι M) := epi_fromFreePresentation R ι hι M
  have : Epi (fromFreePresentation R ι (kernel (fromFreePresentation R ι M))) :=
    epi_fromFreePresentation R ι hι _
  let S₀ := ShortComplex.mk _ _ (toFreePresentation_fromFreePresentation R ι M)
  let T₀ := ShortComplex.mk _ _ (kernel.condition (fromFreePresentation R ι M))
  let ψ : S₀ ⟶ T₀ :=
    { τ₁ := fromFreePresentation R ι (kernel (fromFreePresentation R ι M))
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

/-- The partial left adjoint of the pushforward along `φ` is defined on every presheaf of modules,
if a family of objects in the universe of the modules meets every isomorphism class. -/
theorem pullbackObjIsDefined_eq_top_of_family {I : Type v} (ι : I → C)
    (hι : ∀ X : C, ∃ i, Nonempty (ι i ≅ X)) :
    pullbackObjIsDefined.{v} φ = ⊤ := by
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  refine Functor.leftAdjointObjIsDefined_of_isColimit
    (isColimitFreePresentationCokernelCofork S ι hι M) ?_
  have (J : Type v) : HasColimitsOfShape (Discrete J) (PresheafOfModules.{v} R) :=
    have : HasColimitsOfShape (Discrete J) AddCommGrpCat.{v} := AddCommGrpCat.hasColimitsOfShape
    PresheafOfModules.hasColimitsOfShape R (Discrete J)
  rintro (_ | _) <;>
    exact Functor.leftAdjointObjIsDefined_colimit _
      (fun _ ↦ pullbackObjIsDefined_freeObjShrink_yoneda.{v} φ _)

end Pullback

end PresheafOfModules

end

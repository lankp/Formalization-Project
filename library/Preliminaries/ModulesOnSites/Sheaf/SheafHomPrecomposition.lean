/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomPrecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.IntervalCases
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact

/-!
# Precomposition on the internal Hom

## References

* [Stacks Project, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}

section OverSmul

variable (G : SheafOfModules.{u} (structureSheaf Rc)) (U : Opens X)

/-- Multiplication by a section `r` of the structure sheaf, as an endomorphism of `G|_U`. -/
def overSmul (r : (structureSheaf Rc).obj.obj (op U)) : G.over U ⟶ G.over U := by
  let R := (structureSheaf Rc).over U
  let top : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let res (W : (Over U)ᵒᵖ) : top ⟶ W := (Over.homMk W.unop.hom).op
  let r₀ : R.obj.obj top := r
  let coeff (W : (Over U)ᵒᵖ) : R.obj.obj W := R.obj.map (res W) r₀
  have coeff_natural {W Z : (Over U)ᵒᵖ} (f : W ⟶ Z) : R.obj.map f (coeff W) = coeff Z := by
    dsimp only [coeff]
    calc R.obj.map f (R.obj.map (res W) r₀) = R.obj.map (res W ≫ f) r₀ :=
          (R.obj.map_comp_apply (res W) f r₀).symm
      _ = R.obj.map (res Z) r₀ :=
          congrArg (fun g : top ⟶ Z ↦ R.obj.map g r₀)
            (Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _)))
  let p : (G.over U).val.presheaf ⟶ (G.over U).val.presheaf :=
    { app := fun W ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun x ↦ coeff W • x) (fun x y ↦ smul_add _ _ _))
      naturality := by
        intro W Z f
        ext x
        change coeff Z • (G.over U).val.map f x = (G.over U).val.map f (coeff W • x)
        exact (congrArg (fun c ↦ c • (G.over U).val.map f x) (coeff_natural f)).symm.trans
          ((G.over U).val.map_smul f (coeff W) x).symm }
  exact ⟨PresheafOfModules.homMk p (by
    intro W a x
    change coeff W • (a • x) = a • (coeff W • x)
    rw [smul_smul, smul_smul]
    exact congrArg (· • x) (mul_comm (G := Rc.obj.obj (op W.unop.left)) (coeff W) a))⟩

/-- `overSmul G U r` is multiplication by the restriction of `r`. -/
lemma overSmul_app (r : (structureSheaf Rc).obj.obj (op U)) (W : (Over U)ᵒᵖ)
    (x : (G.over U).val.obj W) :
    (overSmul G U r).val.app W x =
      ((structureSheaf Rc).over U).obj.map
        (show op (Over.mk (𝟙 U)) ⟶ W from (Over.homMk W.unop.hom).op) r • x :=
  rfl

/-- `overSmul G U r` is multiplication by `r` over `U`. -/
lemma overSmul_app_top (r : (structureSheaf Rc).obj.obj (op U)) (x : G.val.obj (op U)) :
    (overSmul G U r).val.app (op (Over.mk (𝟙 U))) x = r • x := by
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let q : W ⟶ W := (Over.homMk (𝟙 U)).op
  have hq : q = 𝟙 W := Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _))
  let x₀ : (G.over U).val.obj W := x
  let r₀ : ((structureSheaf Rc).over U).obj.obj W := r
  change (overSmul G U r).val.app W x₀ = r₀ • x₀
  calc (overSmul G U r).val.app W x₀ = (((structureSheaf Rc).over U).obj.map q r₀) • x₀ :=
        overSmul_app G U r W x₀
    _ = r₀ • x₀ := by
        simp only [hq]
        exact congrArg (· • x₀) ((congrArg (fun f : ((structureSheaf Rc).over U).obj.obj W ⟶
          ((structureSheaf Rc).over U).obj.obj W ↦ f r₀)
            (((structureSheaf Rc).over U).obj.map_id W)).trans (RingCat.id_apply _ r₀))

end OverSmul

section Restrict

variable (F G : SheafOfModules.{u} (structureSheaf Rc))

/-- The restriction to `V ≤ U` of a morphism `F|_U ⟶ G|_U`. -/
def restrictOverHom {U V : Opens X} (hVU : V ≤ U) (f : F.over U ⟶ G.over U) :
    F.over V ⟶ G.over V :=
  ((SheafOfModules.overFunctorMap (structureSheaf Rc) (homOfLE hVU)).app F).inv ≫
    (SheafOfModules.overMap (structureSheaf Rc) (homOfLE hVU)).map f ≫
      ((SheafOfModules.overFunctorMap (structureSheaf Rc) (homOfLE hVU)).app G).hom

/-- Restriction to `V ≤ U` respects precomposition. -/
lemma restrictOverHom_comp_left {F₁ : SheafOfModules.{u} (structureSheaf Rc)} {U V : Opens X}
    (hVU : V ≤ U) (β : F₁ ⟶ F) (f : F.over U ⟶ G.over U) :
    β.over V ≫ restrictOverHom F G hVU f = restrictOverHom F₁ G hVU (β.over U ≫ f) := by
  ext W y
  rfl

end Restrict

end DCAG.SheafOfModules

namespace SheafHom

open DCAG.SheafOfModules

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}
  {F₂ F₁ F G : SheafOfModules.{u} (structureSheaf Rc)}

/-- The restriction of a section of `Hom(F, G)` is that of the morphism `F|_U ⟶ G|_U`. -/
lemma sectionsEquiv_restrict (H : SheafHom Rc F G) {U V : Opens X} (hVU : V ≤ U)
    (s : H.obj.val.obj (op U)) :
    H.sectionsEquiv V (H.obj.val.map (homOfLE hVU).op s) =
      restrictOverHom F G hVU (H.sectionsEquiv U s) := by
  ext W y
  exact (H.restrict_natural hVU s (W := W.unop.left) W.unop.hom.le y).symm

/-- A section `r • s` of `Hom(F, G)` is the morphism of `s` followed by multiplication by `r`. -/
lemma sectionsEquiv_smul (H : SheafHom Rc F G) (U : Opens X)
    (r : (structureSheaf Rc).obj.obj (op U)) (s : H.obj.val.obj (op U)) :
    H.sectionsEquiv U (r • s) = H.sectionsEquiv U s ≫ overSmul G U r := by
  ext W x
  exact (H.smul_natural U r s (W := W.unop.left) W.unop.hom.le x).trans
    (overSmul_app G U r W ((H.sectionsEquiv U s).val.app W x)).symm

/-- The precomposition with `β` on internal Homs is unique. -/
lemma eq_of_isPrecomp {β : F₁ ⟶ F} {H : SheafHom Rc F G} {H' : SheafHom Rc F₁ G}
    {m m' : H.obj ⟶ H'.obj} (hm : IsPrecomp Rc β H H' m) (hm' : IsPrecomp Rc β H H' m') :
    m = m' := by
  ext U s
  exact (H'.sectionsEquiv U.unop).injective ((hm U.unop s).trans (hm' U.unop s).symm)

/-- The map of `precomp` on sections is additive. -/
lemma precomp_add (β : F₁ ⟶ F) (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G)
    (U : Opens X) (s t : H.obj.val.obj (op U)) :
    (H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U (s + t)) =
      (H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U s) +
        (H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U t) := by
  refine Eq.trans (congrArg (H'.sectionsEquiv U).symm
    (Eq.trans (congrArg (β.over U ≫ ·) (map_add (H.sectionsEquiv U) s t))
      (Preadditive.comp_add _ _ _ _ _ _))) ?_
  exact map_add (H'.sectionsEquiv U).symm _ _

/-- The map of `precomp` on sections is compatible with restriction. -/
lemma precomp_restrict (β : F₁ ⟶ F) (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G)
    {U V : Opens X} (hle : V ≤ U) (s : H.obj.val.obj (op U)) :
    (H'.sectionsEquiv V).symm (β.over V ≫ H.sectionsEquiv V (H.obj.val.map (homOfLE hle).op s)) =
      H'.obj.val.map (homOfLE hle).op
        ((H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U s)) := by
  refine (H'.sectionsEquiv V).injective ?_
  refine Eq.trans ((H'.sectionsEquiv V).apply_symm_apply _) ?_
  refine Eq.trans (congrArg (β.over V ≫ ·) (sectionsEquiv_restrict H hle s)) ?_
  refine Eq.trans (restrictOverHom_comp_left F G hle β (H.sectionsEquiv U s)) ?_
  refine Eq.trans (congrArg (restrictOverHom F₁ G hle)
    ((H'.sectionsEquiv U).apply_symm_apply _).symm) ?_
  exact (sectionsEquiv_restrict H' hle _).symm

/-- The map of `precomp` on sections is linear. -/
lemma precomp_smul (β : F₁ ⟶ F) (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G)
    (U : Opens X) (r : (structureSheaf Rc).obj.obj (op U)) (s : H.obj.val.obj (op U)) :
    (H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U (r • s)) =
      r • (H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U s) := by
  refine (H'.sectionsEquiv U).injective ?_
  refine Eq.trans ((H'.sectionsEquiv U).apply_symm_apply _) ?_
  refine Eq.trans (congrArg (β.over U ≫ ·) (sectionsEquiv_smul H U r s)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ overSmul G U r)
    ((H'.sectionsEquiv U).apply_symm_apply _).symm) ?_
  exact (sectionsEquiv_smul H' U r _).symm

/-- The morphism `Hom(F, G) ⟶ Hom(F₁, G)` of `β : F₁ ⟶ F`. -/
def precomp (β : F₁ ⟶ F) (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G) : H.obj ⟶ H'.obj := by
  let q (U : (Opens X)ᵒᵖ) (s : H.obj.val.obj U) : H'.obj.val.obj (op U.unop) :=
    (H'.sectionsEquiv U.unop).symm (β.over U.unop ≫ H.sectionsEquiv U.unop s)
  have hq_add (U : (Opens X)ᵒᵖ) (s t : H.obj.val.obj U) : q U (s + t) = q U s + q U t := by
    exact precomp_add β H H' U.unop s t
  let p : H.obj.val.presheaf ⟶ H'.obj.val.presheaf :=
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (q U) (hq_add U))
      naturality := by
        intro U V f
        ext s
        have hle : V.unop ≤ U.unop := f.unop.le
        have hf : f = (homOfLE hle).op := Subsingleton.elim _ _
        rw [hf]
        change q V (H.obj.val.map (homOfLE hle).op s) =
          H'.obj.val.map (homOfLE hle).op (q U s)
        exact precomp_restrict β H H' hle s }
  exact ⟨PresheafOfModules.homMk p (by
    intro U r s
    change q U (r • s) = r • q U s
    exact precomp_smul β H H' U.unop r s)⟩

/-- `precomp β H H'` is the precomposition with `β` on sections. -/
lemma isPrecomp_precomp (β : F₁ ⟶ F) (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G) :
    IsPrecomp Rc β H H' (precomp β H H') := by
  intro U s
  change H'.sectionsEquiv U ((H'.sectionsEquiv U).symm (β.over U ≫ H.sectionsEquiv U s)) = _
  exact (H'.sectionsEquiv U).apply_symm_apply _

/-- The precomposition with the identity is the identity. -/
lemma precomp_id (H : SheafHom Rc F G) : precomp (𝟙 F) H H = 𝟙 H.obj := by
  refine eq_of_isPrecomp (isPrecomp_precomp (𝟙 F) H H) (fun U s ↦ ?_)
  have h : SheafOfModules.Hom.over (𝟙 F) U = 𝟙 (F.over U) :=
    (SheafOfModules.overFunctor (structureSheaf Rc) U).map_id F
  change H.sectionsEquiv U s = SheafOfModules.Hom.over (𝟙 F) U ≫ H.sectionsEquiv U s
  rw [h, Category.id_comp]

/-- The precomposition respects composition. -/
lemma precomp_comp (β₁ : F₂ ⟶ F₁) (β₂ : F₁ ⟶ F) (H : SheafHom Rc F G) (H₁ : SheafHom Rc F₁ G)
    (H₂ : SheafHom Rc F₂ G) :
    precomp (β₁ ≫ β₂) H H₂ = precomp β₂ H H₁ ≫ precomp β₁ H₁ H₂ := by
  refine eq_of_isPrecomp (isPrecomp_precomp (β₁ ≫ β₂) H H₂) (fun U s ↦ ?_)
  have h : SheafOfModules.Hom.over (β₁ ≫ β₂) U = β₁.over U ≫ β₂.over U :=
    (SheafOfModules.overFunctor (structureSheaf Rc) U).map_comp β₁ β₂
  refine Eq.trans (isPrecomp_precomp β₁ H₁ H₂ U _) ?_
  refine Eq.trans (congrArg (β₁.over U ≫ ·) (isPrecomp_precomp β₂ H H₁ U s)) ?_
  rw [h, Category.assoc]

end SheafHom

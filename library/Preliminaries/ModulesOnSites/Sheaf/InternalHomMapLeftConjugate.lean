/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomMapLeftConjugate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction

/-!
# The internal Hom sheaf as a functor of its first variable

Let `k : F' ⟶ F` be a morphism of sheaves of modules on a ringed site.

## Main definitions

* `DCAG.SheafOfModules.InternalHom.internalHomMapLeftNatTrans`: the morphism of functors `Hom(F, -)
  ⟶ Hom(F', -)` of `k`.

## Main results

* `DCAG.SheafOfModules.InternalHom.homEquiv_comp_sheafInternalHomMapLeft`: it corresponds to `k ⊗ -`
  under the adjunction of tensor product and internal Hom.

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open DCAG (ringPresheaf)

noncomputable section

namespace CategoryTheory

section Conjugate

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- A conjugate transformation is compatible with the two hom-equivalences. -/
theorem homEquiv_comp_conjugateEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (c : C) (X : D) (f : L₁.obj c ⟶ X) :
    adj₁.homEquiv c X f ≫ (conjugateEquiv adj₁ adj₂ α).app X =
      adj₂.homEquiv c X (α.app c ≫ f) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv adj₁ adj₂ α).naturality f, ← Category.assoc,
    unit_conjugateEquiv adj₁ adj₂ α c, Category.assoc, ← Functor.map_comp]

/-- A natural transformation of right adjoints that is compatible with the bijections of the
adjunctions and with `α` is the conjugate of `α`. -/
theorem conjugateEquiv_eq_of_homEquiv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    (γ : R₁ ⟶ R₂)
    (h : ∀ (c : C) (X : D) (f : L₁.obj c ⟶ X),
      adj₁.homEquiv c X f ≫ γ.app X = adj₂.homEquiv c X (α.app c ≫ f)) :
    conjugateEquiv adj₁ adj₂ α = γ := by
  ext X
  have e : adj₁.homEquiv (R₁.obj X) X (adj₁.counit.app X) = 𝟙 (R₁.obj X) := by
    rw [Adjunction.homEquiv_unit]
    exact adj₁.right_triangle_components X
  have h1 := h (R₁.obj X) X (adj₁.counit.app X)
  have h2 := homEquiv_comp_conjugateEquiv adj₁ adj₂ α (R₁.obj X) X (adj₁.counit.app X)
  rw [e, Category.id_comp] at h1 h2
  exact h2.trans h1.symm

end Conjugate

end CategoryTheory

namespace DCAG.PresheafOfModules.InternalHom

universe v u

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})

/-- Presheaf currying is contravariantly natural in the internal-Hom source. -/
theorem curryGlobal_comp_internalHomMapLeft
    (F H : _root_.PresheafOfModules.{max u v} (ringPresheaf O))
    {G G' : _root_.PresheafOfModules.{max u v} (ringPresheaf O)} (k : G' ⟶ G)
    (b : F ⊗ G ⟶ H) :
    curryGlobal O F G H b ≫ internalHomMapLeft O k =
      curryGlobal O F G' H ((F ◁ k) ≫ b) := by
  refine _root_.PresheafOfModules.hom_ext fun X ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  refine _root_.PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  exact (curryGlobalMap_apply O F G H b X.unop x V.unop.hom (k.app (op V.unop.left) y)).trans
    (curryGlobalMap_apply O F G' H ((F ◁ k) ≫ b) X.unop x V.unop.hom y).symm

/-- The braiding of presheaves of modules is natural in its fixed factor. -/
theorem whiskerLeft_comp_tensoringRightIsoTensorLeft
    (N : _root_.PresheafOfModules.{max u v} (ringPresheaf O))
    {M M' : _root_.PresheafOfModules.{max u v} (ringPresheaf O)} (k : M' ⟶ M) :
    (N ◁ k) ≫ (tensoringRightIsoTensorLeft O M).hom.app N =
      (tensoringRightIsoTensorLeft O M').hom.app N ≫ (k ▷ N) :=
  BraidedCategory.braiding_naturality_right N k

end DCAG.PresheafOfModules.InternalHom

namespace DCAG.SheafOfModules.InternalHom

open DCAG.PresheafOfModules.InternalHom

universe v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.monoidalClosed

/-- The morphism `G ⟶ Hom(F, H)` that corresponds to `f : F ⊗ G ⟶ H` is the one of presheaves of
modules that corresponds to `f`, composed with the braiding and the unit of sheafification. -/
theorem tensorLeftAdjunction_homEquiv_val
    (F G H : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (f : (tensorLeft F).obj G ⟶ H) :
    ((tensorLeftAdjunction R F).homEquiv G H f).val =
      curryGlobal R.obj G.val F.val H.val
        ((tensoringRightIsoTensorLeft R.obj F.val).hom.app G.val ≫
          (sheafifyForgetAdjunction R).homEquiv _ H
            ((_root_.SheafOfModules.sheafTensorIsoApp R F).inv.app G ≫ f)) :=
  rfl

/-- Currying commutes with precomposition on the internal Hom sheaf. -/
theorem homEquiv_comp_sheafInternalHomMapLeft
    {F F' : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (k : F' ⟶ F)
    (G H : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (f : (tensorLeft F).obj G ⟶ H) :
    (tensorLeftAdjunction R F).homEquiv G H f ≫ sheafInternalHomMapLeft J R k =
      (tensorLeftAdjunction R F').homEquiv G H (((tensoringLeft _).map k).app G ≫ f) := by
  have h3 : ((DCAG.SheafOfModules.Tensor.sheafTensor R).map k).app G ≫
        (_root_.SheafOfModules.sheafTensorIsoApp R F).inv.app G =
      (_root_.SheafOfModules.sheafTensorIsoApp R F').inv.app G ≫ k ▷ G :=
    NatTrans.congr_app ((_root_.SheafOfModules.sheafTensorNatIso R).inv.naturality k) G
  refine _root_.SheafOfModules.hom_ext ?_
  have e1 : ∀ a : G ⟶ (internalHomSecondFunctor.{v, u, max u v, u} J R F).obj H,
      (a ≫ sheafInternalHomMapLeft J R k).val =
        a.val ≫ internalHomMapLeft R.obj k.val := fun _ ↦ rfl
  rw [e1, tensorLeftAdjunction_homEquiv_val, tensorLeftAdjunction_homEquiv_val]
  refine Eq.trans (curryGlobal_comp_internalHomMapLeft R.obj G.val H.val k.val _) ?_
  refine congrArg (curryGlobal R.obj G.val F'.val H.val) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun z ↦ z ≫
      (sheafifyForgetAdjunction R).homEquiv _ H
        ((_root_.SheafOfModules.sheafTensorIsoApp R F).inv.app G ≫ f))
    (whiskerLeft_comp_tensoringRightIsoTensorLeft R.obj G.val k.val)) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine congrArg
    (fun z ↦ (tensoringRightIsoTensorLeft R.obj F'.val).hom.app G.val ≫ z) ?_
  refine Eq.trans
    (Adjunction.homEquiv_naturality_left (sheafifyForgetAdjunction R) _ _).symm ?_
  refine congrArg (fun z ↦ (sheafifyForgetAdjunction R).homEquiv _ H z) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact Eq.trans (congrArg (fun z ↦ z ≫ f) h3) (Category.assoc _ _ _)

/-- Precomposition in the first variable of the internal Hom sheaf, as a natural transformation. -/
def internalHomMapLeftNatTrans
    {F F' : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (k : F' ⟶ F) :
    internalHomSecondFunctor.{v, u, max u v, u} J R F ⟶
      internalHomSecondFunctor.{v, u, max u v, u} J R F' where
  app _ := sheafInternalHomMapLeft J R k
  naturality _ _ _ := _root_.SheafOfModules.hom_ext <| _root_.PresheafOfModules.hom_ext
    fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

end DCAG.SheafOfModules.InternalHom

end

end

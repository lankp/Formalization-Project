/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/PushforwardCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.CategoryTheory.Monoidal.Mon
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn

/-!
# The cocycle condition for direct images

A morphism `ψ : f^* M ⟶ N` of modules on schemes has an adjoint `M ⟶ f_* N`. If three morphisms `ψ`
for `α`, `β` and `α ≫ β` satisfy the cocycle condition, so do their adjoints, and so do the direct
images of the adjoints along compatible morphisms to a scheme `Z`.

## Main definitions

* `transpose`: the morphism `M ⟶ f_* N` adjoint to a morphism `f^* M ⟶ N`.
* `pushforwardCompCongr`: the isomorphism `c_* a_* K ≅ cP_* K` for `a ≫ c = cP`.

## Main results

* `transpose_cocycle`: if `ψβ : β^* M ⟶ N'`, `ψα : α^* N' ⟶ N` and `ψγ : (α ≫ β)^* M ⟶ N` satisfy
  the cocycle condition, so do their adjoints.
* M ⟶ N'`, `ψα : α^* N' ⟶ N` and `ψγ :.
* `comp_of_transpose_cocycle`: the cocycle condition for the adjoints is preserved by direct images
  along compatible morphisms.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.PullbackUnit

namespace DCAG.AlgebraicGeometry.PushforwardCocycle

universe u

/-! ### Transport along an equality of opens -/

/-- The restriction of sections along an equality of an open with itself is the identity. -/
theorem presheaf_map_eqToHom_self {W : Scheme.{u}} (M : W.Modules) {V : W.Opens}
    (e : V = V) : M.presheaf.map (eqToHom e).op = 𝟙 _ := by
  obtain rfl : e = rfl := Subsingleton.elim _ _
  simp

variable {X X' Y Z : Scheme.{u}}

/-- The isomorphism of the direct images along equal morphisms is the identity if the morphisms are
the same. -/
theorem pushforwardCongr_refl_hom_app (f : X ⟶ X') (hf : f = f) (M : X.Modules) :
    (Scheme.Modules.pushforwardCongr hf).hom.app M = 𝟙 _ :=
  Scheme.Modules.hom_ext _ _ fun U ↦
    (Scheme.Modules.pushforwardCongr_hom_app_app hf U).trans (presheaf_map_eqToHom_self M _)

/-! ### The adjoint of a morphism from a pullback -/

/-- The morphism `M ⟶ f_* N` adjoint to a morphism `f^* M ⟶ N`. -/
def transpose (f : X ⟶ X') (M : X'.Modules) {N : X.Modules}
    (ψ : (Scheme.Modules.pullback f).obj M ⟶ N) :
    M ⟶ (Scheme.Modules.pushforward f).obj N :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
    (Scheme.Modules.pushforward f).map ψ

/-- A morphism `M ⟶ N'` followed by the adjoint of `ψ : α^* N' ⟶ N` is the adjoint of its pullback
followed by `ψ`. -/
theorem comp_transpose (α : X ⟶ X') (M N' : X'.Modules) (N : X.Modules) (ψβ : M ⟶ N')
    (ψα : (Scheme.Modules.pullback α).obj N' ⟶ N) :
    ψβ ≫ transpose α N' ψα =
      (Scheme.Modules.pullbackPushforwardAdjunction α).unit.app M ≫
        (Scheme.Modules.pushforward α).map ((Scheme.Modules.pullback α).map ψβ ≫ ψα) := by
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker
    ((Scheme.Modules.pullbackPushforwardAdjunction α).unit.naturality ψβ) _) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  exact whisker_eq _
    ((eq_whisker (Functor.comp_map _ _ ψβ) _).trans (Functor.map_comp _ _ _).symm)

/-- The adjoint of `ψβ` followed by `β_*` of the adjoint of `ψα` is the composite of the two units
followed by the direct image of `α^* ψβ ≫ ψα`. -/
theorem transpose_comp_map_transpose (α : X ⟶ X') (β : X' ⟶ Y) (M : Y.Modules)
    (N' : X'.Modules) (N : X.Modules) (ψβ : (Scheme.Modules.pullback β).obj M ⟶ N')
    (ψα : (Scheme.Modules.pullback α).obj N' ⟶ N) :
    transpose β M ψβ ≫ (Scheme.Modules.pushforward β).map (transpose α N' ψα) =
      ((Scheme.Modules.pullbackPushforwardAdjunction β).unit.app M ≫
          (Scheme.Modules.pushforward β).map
            ((Scheme.Modules.pullbackPushforwardAdjunction α).unit.app
              ((Scheme.Modules.pullback β).obj M))) ≫
        (Scheme.Modules.pushforward (α ≫ β)).map
          ((Scheme.Modules.pullback α).map ψβ ≫ ψα) := by
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ ((Functor.map_comp _ _ _).symm.trans
    (congrArg (fun z ↦ (Scheme.Modules.pushforward β).map z)
      (comp_transpose α _ N' N ψβ ψα)))) ?_
  refine Eq.trans (whisker_eq _ (Functor.map_comp _ _ _)) ?_
  exact (Category.assoc _ _ _).symm

/-- If `ψβ : β^* M ⟶ N'`, `ψα : α^* N' ⟶ N` and `ψγ : (α ≫ β)^* M ⟶ N` satisfy the cocycle
condition, so do their adjoints. -/
theorem transpose_cocycle (α : X ⟶ X') (β : X' ⟶ Y) (γ : X ⟶ Y) (hγ : α ≫ β = γ)
    (M : Y.Modules) (N' : X'.Modules) (N : X.Modules)
    (ψβ : (Scheme.Modules.pullback β).obj M ⟶ N')
    (ψα : (Scheme.Modules.pullback α).obj N' ⟶ N)
    (ψγ : (Scheme.Modules.pullback γ).obj M ⟶ N)
    (hcoc : (Scheme.Modules.pullbackCongr hγ).inv.app M ≫
        (Scheme.Modules.pullbackComp α β).inv.app M ≫
        (Scheme.Modules.pullback α).map ψβ ≫ ψα = ψγ) :
    transpose β M ψβ ≫ (Scheme.Modules.pushforward β).map (transpose α N' ψα) ≫
        (Scheme.Modules.pushforwardCongr hγ).hom.app N =
      transpose γ M ψγ := by
  have hA : (Scheme.Modules.pullbackPushforwardAdjunction β).unit.app M ≫
      (Scheme.Modules.pushforward β).map
        ((Scheme.Modules.pullbackPushforwardAdjunction α).unit.app
          ((Scheme.Modules.pullback β).obj M)) =
      (Scheme.Modules.pullbackPushforwardAdjunction (α ≫ β)).unit.app M ≫
        (Scheme.Modules.pushforward (α ≫ β)).map
          ((Scheme.Modules.pullbackComp α β).inv.app M) :=
    (Adjunction.comp_unit_app _ _ _).symm.trans
      (unit_comp_map_pullbackComp_inv α β M).symm
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker (transpose_comp_map_transpose α β M N' N ψβ ψα) _) ?_
  refine Eq.trans (eq_whisker (eq_whisker hA _) _) ?_
  refine Eq.trans (eq_whisker (Category.assoc _ _ _) _) ?_
  refine Eq.trans (eq_whisker (whisker_eq _
    (Functor.map_comp (Scheme.Modules.pushforward (α ≫ β))
      ((Scheme.Modules.pullbackComp α β).inv.app M)
      ((Scheme.Modules.pullback α).map ψβ ≫ ψα)).symm) _) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ ((Scheme.Modules.pushforwardCongr hγ).hom.naturality
    ((Scheme.Modules.pullbackComp α β).inv.app M ≫
      (Scheme.Modules.pullback α).map ψβ ≫ ψα))) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker (unit_comp_map_pullbackCongr_inv hγ M).symm _) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ (Functor.map_comp (Scheme.Modules.pushforward γ)
    ((Scheme.Modules.pullbackCongr hγ).inv.app M)
    ((Scheme.Modules.pullbackComp α β).inv.app M ≫
      (Scheme.Modules.pullback α).map ψβ ≫ ψα)).symm) ?_
  exact whisker_eq _ (congrArg (fun z ↦ (Scheme.Modules.pushforward γ).map z) hcoc)

/-! ### The morphism of direct images -/

/-- The isomorphism `c_* a_* K ≅ cP_* K` for `a ≫ c = cP`. -/
def pushforwardCompCongr {P Q : Scheme.{u}} (a : P ⟶ Q) (c : Q ⟶ Z) {cP : P ⟶ Z}
    (hac : a ≫ c = cP) (K : P.Modules) :
    (Scheme.Modules.pushforward c).obj ((Scheme.Modules.pushforward a).obj K) ⟶
      (Scheme.Modules.pushforward cP).obj K :=
  (Scheme.Modules.pushforwardComp a c).hom.app K ≫
    (Scheme.Modules.pushforwardCongr hac).hom.app K

/-- Morphisms `Θβ : M ⟶ β_* N'`, `Θα : N' ⟶ α_* N` and `Θγ : M ⟶ γ_* N` which satisfy the cocycle
condition still satisfy it after taking direct images along compatible morphisms to `Z`. -/
theorem comp_of_transpose_cocycle (cY : Y ⟶ Z) (cX' : X' ⟶ Z) (cX : X ⟶ Z)
    (α : X ⟶ X') (β : X' ⟶ Y) (γ : X ⟶ Y) (hγ : α ≫ β = γ)
    (hβ : β ≫ cY = cX') (hα : α ≫ cX' = cX) (hc : γ ≫ cY = cX)
    (M : Y.Modules) (N' : X'.Modules) (N : X.Modules)
    (Θβ : M ⟶ (Scheme.Modules.pushforward β).obj N')
    (Θα : N' ⟶ (Scheme.Modules.pushforward α).obj N)
    (Θγ : M ⟶ (Scheme.Modules.pushforward γ).obj N)
    (hcoc : Θβ ≫ (Scheme.Modules.pushforward β).map Θα ≫
        (Scheme.Modules.pushforwardComp α β).hom.app N ≫
        (Scheme.Modules.pushforwardCongr hγ).hom.app N = Θγ) :
    ((Scheme.Modules.pushforward cY).map Θβ ≫ pushforwardCompCongr β cY hβ N') ≫
        ((Scheme.Modules.pushforward cX').map Θα ≫ pushforwardCompCongr α cX' hα N) =
      (Scheme.Modules.pushforward cY).map Θγ ≫ pushforwardCompCongr γ cY hc N := by
  subst hγ hβ hα hcoc
  have hid : ∀ U : Z.Opens, ((Scheme.Modules.pushforwardCongr hc).hom.app N).app U = 𝟙 _ :=
    fun U ↦ congrArg (·.app U) (pushforwardCongr_refl_hom_app _ hc N)
  simp only [pushforwardCompCongr, Functor.map_comp, Category.assoc]
  ext V x
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    presheaf_map_eqToHom_self, hid]
  simp

end DCAG.AlgebraicGeometry.PushforwardCocycle

end

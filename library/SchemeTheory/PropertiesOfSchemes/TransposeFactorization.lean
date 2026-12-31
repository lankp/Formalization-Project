/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TransposeFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Categories.Adjunction.TransposeConjugate
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp

/-!
# Adjoints of morphisms of modules along two factorizations

Let `a ≫ b = c ≫ e` be a commutative square of schemes with source `W` and target `Z`. A morphism
`u : M ⟶ b_* a_* V` has an adjoint `a^* b^* M ⟶ V`, and one `c^* e^* M ⟶ V` for the other
factorization.

## Main results

* `DCAG.TransposeFactorization.homEquiv_symm_comp_eq`: the two agree up to the isomorphisms between
  the pullbacks and between the pushforwards.
* `DCAG.TransposeFactorization.homEquiv_symm_pushforwardCongr` and
  `DCAG.TransposeFactorization.homEquiv_symm_pushforwardComp`: the cases of equal morphisms and of a
  composite.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace DCAG.TransposeFactorization

section Schemes

universe u

/-- For equal morphisms `f = g`, the isomorphisms between the pullbacks and between the pushforwards
are conjugate. -/
theorem conjugateEquiv_pullbackCongr_inv {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    conjugateEquiv (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction g)
        (pullbackCongr h).inv =
      (pushforwardCongr h).hom := by
  subst h
  rw [show (pullbackCongr (rfl : f = f)).inv = 𝟙 _ from rfl, conjugateEquiv_id]
  ext M U
  simp

/-- For `h : f = g` and `u : M ⟶ f_* N`, the adjoints of `u` along `f` and along `g` agree up to the
isomorphisms given by `h`. -/
theorem homEquiv_symm_pushforwardCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) (N : X.Modules) (u : M ⟶ (pushforward f).obj N) :
    ((pullbackPushforwardAdjunction g).homEquiv M N).symm
        (u ≫ (pushforwardCongr h).hom.app N) =
      (pullbackCongr h).inv.app M ≫
        ((pullbackPushforwardAdjunction f).homEquiv M N).symm u := by
  rw [← conjugateEquiv_pullbackCongr_inv h]
  exact homEquiv_symm_conjugateEquiv _ _ _ u

/-- For `u : M ⟶ (a ≫ b)_* N`, the adjoint along the composite of the two adjunctions agrees with
that along the adjunction of `a ≫ b`, up to the isomorphisms for composites. -/
theorem homEquiv_symm_pushforwardComp {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (M : Z.Modules) (N : X.Modules) (u : M ⟶ (pushforward (a ≫ b)).obj N) :
    (((pullbackPushforwardAdjunction b).comp
          (pullbackPushforwardAdjunction a)).homEquiv M N).symm
        (u ≫ (pushforwardComp a b).inv.app N) =
      (pullbackComp a b).hom.app M ≫
        ((pullbackPushforwardAdjunction (a ≫ b)).homEquiv M N).symm u := by
  rw [← DCAG.ModuleSkyscraper.conjugateEquiv_pullbackComp_hom a b]
  exact homEquiv_symm_conjugateEquiv _ _ _ u

/-- Let `a ≫ b = c ≫ e` be a commutative square of schemes. The adjoints of `u : M ⟶ b_* a_* V`
along the two factorizations agree up to the isomorphisms between the pullbacks and between the
pushforwards. -/
theorem homEquiv_symm_comp_eq {W Y Y' Z : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ Z)
    (c : W ⟶ Y') (e : Y' ⟶ Z) (hm : a ≫ b = c ≫ e) (M : Z.Modules) (V : W.Modules)
    (u : M ⟶ (pushforward b).obj ((pushforward a).obj V)) :
    (((pullbackPushforwardAdjunction b).comp
          (pullbackPushforwardAdjunction a)).homEquiv M V).symm u =
      (pullbackComp a b).hom.app M ≫ (pullbackCongr hm).hom.app M ≫
        (pullbackComp c e).inv.app M ≫
          (((pullbackPushforwardAdjunction e).comp
                (pullbackPushforwardAdjunction c)).homEquiv M V).symm
            (u ≫ (pushforwardComp a b).hom.app V ≫ (pushforwardCongr hm).hom.app V ≫
              (pushforwardComp c e).inv.app V) := by
  have e1 : (((pullbackPushforwardAdjunction b).comp
        (pullbackPushforwardAdjunction a)).homEquiv M V).symm u =
      (pullbackComp a b).hom.app M ≫
        ((pullbackPushforwardAdjunction (a ≫ b)).homEquiv M V).symm
          (u ≫ (pushforwardComp a b).hom.app V) := by
    have h := homEquiv_symm_pushforwardComp a b M V (u ≫ (pushforwardComp a b).hom.app V)
    simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id] at h
    exact h
  have e2 := homEquiv_symm_pushforwardCongr hm M V (u ≫ (pushforwardComp a b).hom.app V)
  have e3 := homEquiv_symm_pushforwardComp c e M V
    ((u ≫ (pushforwardComp a b).hom.app V) ≫ (pushforwardCongr hm).hom.app V)
  rw [e2] at e3
  simp only [Category.assoc] at e3 ⊢
  rw [e1, e3]
  simp

end Schemes

end DCAG.TransposeFactorization

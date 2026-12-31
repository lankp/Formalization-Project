/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/PullbackCompTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Categories.Adjunction.LeftAdjointCompIsoHomEquiv

/-!
# Adjoints along a composite of morphisms of schemes

Let `q : X'' ⟶ X'` and `g : X' ⟶ X` be morphisms of schemes, and `c : g^* A ⟶ B`, `c' : q^* B ⟶ C`
and `c'' : (q ≫ g)^* A ⟶ C` morphisms of modules.  Then `c''` is
`(q ≫ g)^* A ≅ q^* g^* A ⟶ q^* B ⟶ C` if its adjoint `A ⟶ (q ≫ g)_* C` is the composite of those of
`c` and `c'`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eq_pullbackComp_inv_comp`
* `AlgebraicGeometry.Scheme.Modules.eq_pullbackComp_inv_comp_of_sections`: the condition on sections
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

/-- A morphism `c''` from the pullback along `q ≫ g` is the composite of `q^* c` and `c'` if its
adjoint is the composite of theirs. -/
theorem AlgebraicGeometry.Scheme.Modules.eq_pullbackComp_inv_comp {X X' X'' : Scheme.{u}}
    (q : X'' ⟶ X') (g : X' ⟶ X) {A : X.Modules} {B : X'.Modules} {C : X''.Modules}
    (c : (Scheme.Modules.pullback g).obj A ⟶ B) (c' : (Scheme.Modules.pullback q).obj B ⟶ C)
    (c'' : (Scheme.Modules.pullback (q ≫ g)).obj A ⟶ C)
    (h : (Scheme.Modules.pullbackPushforwardAdjunction (q ≫ g)).homEquiv A C c'' =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv A B c ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv B C c')) :
    c'' = (Scheme.Modules.pullbackComp q g).inv.app A ≫ (Scheme.Modules.pullback q).map c ≫ c' := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (q ≫ g)).homEquiv A C).injective
  rw [h]
  exact (Adjunction.homEquiv_leftAdjointCompIso_inv_app
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction q)
    (Scheme.Modules.pullbackPushforwardAdjunction (q ≫ g)) (Scheme.Modules.pushforwardComp q g)
    c c').symm

/-- A morphism `c''` from the pullback along `q ≫ g` is the composite of `q^* c` and `c'` if its
adjoint is the composite of theirs on all sections. -/
theorem AlgebraicGeometry.Scheme.Modules.eq_pullbackComp_inv_comp_of_sections
    {X X' X'' : Scheme.{u}} (q : X'' ⟶ X') (g : X' ⟶ X)
    {A : X.Modules} {B : X'.Modules} {C : X''.Modules}
    (c : (Scheme.Modules.pullback g).obj A ⟶ B) (c' : (Scheme.Modules.pullback q).obj B ⟶ C)
    (c'' : (Scheme.Modules.pullback (q ≫ g)).obj A ⟶ C)
    (h : ∀ (O : X.Opens) (x : A.val.obj (op O)),
      ((Scheme.Modules.pullbackPushforwardAdjunction (q ≫ g)).homEquiv A C c'').val.app (op O) x =
        ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv B C c').val.app (op (g ⁻¹ᵁ O))
          (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv A B c).val.app (op O) x)) :
    c'' = (Scheme.Modules.pullbackComp q g).inv.app A ≫ (Scheme.Modules.pullback q).map c ≫ c' :=
  Scheme.Modules.eq_pullbackComp_inv_comp q g c c' c''
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun O ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ h O.unop x)))

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackCompAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompAgreement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardHigherDirectImages
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation

/-!
# The composition isomorphisms of derived pullbacks and pushforwards agree

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces.  The isomorphism $\mathbf{L}f^*
\circ \mathbf{L}g^* \cong \mathbf{L}(g \circ f)^*$ ([Stacks, Tag 0D6D]) is constructed in the
library in two ways, and from each of them, by uniqueness of right adjoints, the isomorphism
$\mathbf{R}g_* \circ \mathbf{R}f_* \cong \mathbf{R}(g \circ f)_*$ ([Stacks, Tag 0D6E]):

* `smallEtaleDerivedPullbackCompIso` and `smallEtaleDerivedPushforwardCompIso`, from the
  composition isomorphism `modulePullbackCompIso` of the pullbacks of modules ([Stacks, Tag 03LU]);
* `smallEtaleDerivedModulePullbackCompIso` and `smallEtaleDerivedPushforwardCompIsoToposHom`, from
  the comparison `pullbackModulesCompTransport` of the pullbacks along the composite of the
  morphisms of ringed topoi of `f` and `g` and along that of the composite.

This file proves that they are equal.  The underived comparisons agree by AxiomMath's
`pullbackModulesCompIso_inv_comp_pullbackModulesCompTransport_hom`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackCompIso_eq`: the isomorphisms of derived
  pullbacks are equal.
* `AlgebraicGeometry.Space.smallEtaleDerivedPushforwardCompIso_eq`: the isomorphisms of derived
  pushforwards are equal.

## References

* Stacks Project, Tags 03LU, 0D6D and 0D6E.
-/

public noncomputable section

open CategoryTheory

namespace CategoryTheory

/-- An isomorphism `e` of left adjoints may be carried to either of two adjunctions: the resulting
comparisons of the right adjoints are equal. -/
theorem Adjunction.rightAdjointUniq_ofNatIsoLeft_symm {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F' ⊣ G') (e : F ≅ F') :
    adj.rightAdjointUniq (adj'.ofNatIsoLeft e.symm) =
      (adj.ofNatIsoLeft e).rightAdjointUniq adj' := by
  refine Iso.ext (NatTrans.ext (funext fun x ↦ (adj'.homEquiv _ _).symm.injective ?_))
  have h := homEquiv_symm_rightAdjointUniq_hom_app adj (adj'.ofNatIsoLeft e.symm) x
  rw [homEquiv_ofNatIsoLeft_symm_apply] at h
  rw [homEquiv_symm_rightAdjointUniq_hom_app, ← cancel_epi (e.hom.app _)]
  exact h.trans (by simp [ofNatIsoLeft])

namespace PullbackData

variable {A : Type*} [Category* A] {M : A → Type*} [∀ a, Category* (M a)]

/-- Let `P` be a pullback datum and `ε f : pull' f ≅ P.pull f` a second family of pullback
functors.  An isomorphism `t : L ≅ pull' (f ≫ g)`, which after an isomorphism
`γ : L ≅ pull' g ⋙ pull' f` is the composition comparison of the transported datum, is `γ` followed
by `ε` on both factors, the composition comparison of `P` and the inverse of `ε (f ≫ g)`. -/
theorem trans_compIso_symm_eq_of_transport (P : PullbackData A M)
    (pull' : ∀ {a b : A}, (a ⟶ b) → (M b ⥤ M a))
    (ε : ∀ {a b : A} (f : a ⟶ b), pull' f ≅ P.pull f) {a b d : A} (f : a ⟶ b) (g : b ⟶ d)
    {L : M d ⥤ M a} (γ : L ≅ pull' g ⋙ pull' f) (t : L ≅ pull' (f ≫ g))
    (h : γ.inv ≫ t.hom = ((P.transport pull' ε).compIso f g).inv) :
    γ ≪≫ Functor.isoWhiskerRight (ε g) (pull' f) ≪≫ Functor.isoWhiskerLeft (P.pull g) (ε f) ≪≫
      (P.compIso f g).symm ≪≫ (ε (f ≫ g)).symm = t := by
  rw [transport_compIso_inv, Iso.inv_comp_eq] at h
  ext
  rw [h]
  simp

/-- `trans_compIso_symm_eq_of_transport`, when the comparison for `f ≫ g` is an equality `p` of
functors, whose inverse is written as the equality `p.symm`. -/
theorem trans_compIso_symm_eq_of_transport_of_eqToIso (P : PullbackData A M)
    (pull' : ∀ {a b : A}, (a ⟶ b) → (M b ⥤ M a))
    (ε : ∀ {a b : A} (f : a ⟶ b), pull' f ≅ P.pull f) {a b d : A} (f : a ⟶ b) (g : b ⟶ d)
    {L : M d ⥤ M a} (γ : L ≅ pull' g ⋙ pull' f) (t : L ≅ pull' (f ≫ g))
    (h : γ.inv ≫ t.hom = ((P.transport pull' ε).compIso f g).inv)
    (p : pull' (f ≫ g) = P.pull (f ≫ g)) (hp : ε (f ≫ g) = eqToIso p) :
    γ ≪≫ Functor.isoWhiskerRight (ε g) (pull' f) ≪≫ Functor.isoWhiskerLeft (P.pull g) (ε f) ≪≫
      (P.compIso f g).symm ≪≫ eqToIso p.symm = t := by
  rw [← P.trans_compIso_symm_eq_of_transport pull' ε f g γ t h, hp]
  ext
  simp

end PullbackData

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : AlgebraicSpaces B S hS}

/-- **The two comparisons of the pullbacks of modules along a composite agree** (Stacks 03LU):
the pullbacks of modules along the composite of the morphisms of ringed topoi of `f` and `g` and
along the morphism of ringed topoi of `f ≫ g`. -/
theorem smallEtaleModulePullbackToposCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleModulePullbackToposCompIso B S hS f g = pullbackModulesCompTransport B S hS f g := by
  exact PullbackData.trans_compIso_symm_eq_of_transport_of_eqToIso (toposModulePullbackData B S hS)
    _ (fun f ↦ toposPullbackModulesIso f) f g _ _
    (pullbackModulesCompIso_inv_comp_pullbackModulesCompTransport_hom B S hS f g) _ rfl

/-- **The two composition isomorphisms of derived pullbacks agree**
(Stacks 0D6D): $\mathbf{L}f^* \circ \mathbf{L}g^* \cong \mathbf{L}(g \circ f)^*$. -/
theorem smallEtaleDerivedPullbackCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedPullbackCompIso B S hS f g =
      smallEtaleDerivedModulePullbackCompIso B S hS f g := by
  rw [smallEtaleDerivedPullbackCompIso, smallEtaleModulePullbackToposCompIso_eq,
    smallEtaleDerivedModulePullbackCompIso]

/-- **The two composition isomorphisms of derived pushforwards agree**
(Stacks 0D6E): $\mathbf{R}g_* \circ \mathbf{R}f_* \cong \mathbf{R}(g \circ f)_*$. -/
theorem smallEtaleDerivedPushforwardCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedPushforwardCompIso B S hS f g =
      smallEtaleDerivedPushforwardCompIsoToposHom B S hS f g := by
  rw [smallEtaleDerivedPushforwardCompIso, smallEtaleDerivedPullbackCompIso_eq]
  exact Adjunction.rightAdjointUniq_ofNatIsoLeft_symm _ _ _

end AlgebraicGeometry.Space

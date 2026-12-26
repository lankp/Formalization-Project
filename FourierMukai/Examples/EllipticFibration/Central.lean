/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Examples.EllipticFibration.EndUnit
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionLinear

/-!
# Global functions act centrally on `D(𝒪_X)`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): the spherical-twist theorem asks that a
generator `θ` of `Hom(𝒪_C, 𝒪_C[1])` generate it both by precomposition and by postcomposition with
endomorphisms of `𝒪_C`.  Both actions are the action of `Γ(C, 𝒪_C)`, because multiplication by a
global function is a natural endomorphism of the identity of `D(𝒪_X)` commuting with the shift:
`t ≫ θ = θ ≫ t[n]` for every endomorphism `t` of `𝒪_X` and every `θ : 𝒪_X ⟶ 𝒪_X[n]`
(`comp_eq_comp_shift`), for any algebraic space `X`.

## Main definitions

* `FourierMukai.Examples.Elliptic.centralNatTrans`: multiplication by a global function on
  `D(𝒪_X)`: a natural endomorphism of the identity commuting with the shift.

## Main results

* `FourierMukai.Examples.Elliptic.endUnitSection_globalSmul`: multiplication by `a` on the unit
  module is the endomorphism with value `a` at `1`.
* `FourierMukai.Examples.Elliptic.mapDerivedCategory_id_app_single`: for a natural endomorphism
  `τ` of the identity of an abelian category `A`, the induced natural endomorphism of the identity
  of `D(A)` is `τ` on objects in degree zero.
* `FourierMukai.Examples.Elliptic.centralNatTrans_app_structureObj`: on `𝒪_X` (in degree zero),
  multiplication by `a` on `D(𝒪_X)` is the image of multiplication by `a` on the unit module.
* `FourierMukai.Examples.Elliptic.comp_eq_comp_shift`: endomorphisms of `𝒪_X` act centrally: for
  `t : 𝒪_X ⟶ 𝒪_X` and `θ : 𝒪_X ⟶ 𝒪_X[n]` in `D(𝒪_X)`, `t ≫ θ = θ ≫ t[n]`.
* `FourierMukai.Examples.Elliptic.exists_eq_comp_shift_of_exists_eq_comp`: a left generator of
  `Hom(𝒪_X, 𝒪_X[n])` is a right generator (the hypotheses `hθr` and `hθl` of the spherical-twist
  theorem for `E = 𝒪_X`): if every `g : 𝒪_X ⟶ 𝒪_X[n]` is `t ≫ θ` for some endomorphism `t` of
  `𝒪_X`, then every `g` is `θ ≫ t[n]` for some `t`.

## Implementation notes

### Proof

Multiplication by a global section `a` is a natural endomorphism of the identity of `𝒪_X`-modules,
the structure ring being commutative (AxiomMath's `globalSectionToEnd`, with value `globalSmul` on
a module).  Mathlib's `NatTrans.mapDerivedCategory` turns it into a natural endomorphism of the
identity of `D(𝒪_X)` commuting with the shift; naturality on `θ` and the shift compatibility give
the claim, and every endomorphism of `𝒪_X` in `D(𝒪_X)` is multiplication by its value at `1`
(`endUnitSection_injective` and `endUnitSection_globalSmul`, the functor `M ↦ M[0]` being full).

## References

* [GL26] Theorem 1.7.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Examples.Elliptic

open FourierMukai.AlgebraicSpace
open Stacks.Cohomology.SiteModules (globalSmul)

universe w v u

section Smul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{w})
  (a : Stacks.Cohomology.SiteModules.GlobalSectionRing (Stacks.SheafOfModules.Tensor.ringSheaf O))

/-- Multiplication by `a` on the unit module is the endomorphism with value `a` at `1`. -/
theorem endUnitSection_globalSmul :
    endUnitSection _ (globalSmul (Stacks.SheafOfModules.Tensor.ringSheaf O) a
      (SheafOfModules.unit _)) = a :=
  Subtype.ext (funext fun U ↦ mul_one (M := (O.obj.obj U : Type w)) _)

end Smul

section Abstract

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- For a natural endomorphism `τ` of the identity of an abelian category `A`, the induced natural
endomorphism of the identity of `D(A)` is `τ` on objects in degree zero. -/
theorem mapDerivedCategory_id_app_single (τ : 𝟭 A ⟶ 𝟭 A) (M : A) :
    ((Functor.mapDerivedCategoryIdIso A).inv ≫ NatTrans.mapDerivedCategory τ ≫
        (Functor.mapDerivedCategoryIdIso A).hom).app ((DerivedCategory.singleFunctor A 0).obj M) =
      (DerivedCategory.singleFunctor A 0).map (τ.app M) := by
  rw [NatTrans.comp_app, NatTrans.comp_app,
    Functor.mapDerivedCategoryIdIso_inv_app_singleFunctor_obj,
    NatTrans.mapDerivedCategory_app_singleFunctor_obj,
    Functor.mapDerivedCategoryIdIso_hom_app_singleFunctor_obj]
  simp only [Functor.id_obj, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

end Abstract

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **Multiplication by a global function on `D(𝒪_X)`**: a natural endomorphism of the identity
commuting with the shift. -/
def centralNatTrans (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :
    𝟭 (D B S hS X) ⟶ 𝟭 (D B S hS X) :=
  (Functor.mapDerivedCategoryIdIso _).inv ≫
    NatTrans.mapDerivedCategory (Stacks.SheafOfModules.globalSectionToEnd _ ⟨a.1, a.2⟩).asHom ≫
      (Functor.mapDerivedCategoryIdIso _).hom

instance (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :
    NatTrans.CommShift (centralNatTrans a) ℤ := by
  dsimp only [centralNatTrans]
  infer_instance

/-- On `𝒪_X` (in degree zero), multiplication by `a` on `D(𝒪_X)` is the image of multiplication by
`a` on the unit module. -/
theorem centralNatTrans_app_structureObj (a : Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :
    (centralNatTrans a).app (IntegralTransform.structureObj X) =
      (DerivedCategory.singleFunctor _ 0).map (globalSmul _ a (SheafOfModules.unit _)) :=
  mapDerivedCategory_id_app_single _ _

/-- **Endomorphisms of `𝒪_X` act centrally**: for `t : 𝒪_X ⟶ 𝒪_X` and `θ : 𝒪_X ⟶ 𝒪_X[n]` in
`D(𝒪_X)`, `t ≫ θ = θ ≫ t[n]`. -/
theorem comp_eq_comp_shift (t : IntegralTransform.structureObj X ⟶ IntegralTransform.structureObj X)
    (n : ℤ)
    (θ : IntegralTransform.structureObj X ⟶ (IntegralTransform.structureObj X)⟦n⟧) : t ≫ θ = θ ≫
      t⟦n⟧' := by
  obtain ⟨f, rfl⟩ :=
    (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).map_surjective t
  obtain ⟨a, ha⟩ : ∃ a, globalSmul _ a (SheafOfModules.unit _) = f :=
    ⟨endUnitSection _ f, endUnitSection_injective _ (endUnitSection_globalSmul _ _)⟩
  subst ha
  rw [← centralNatTrans_app_structureObj, NatTrans.shift_app (centralNatTrans a) n]
  simp only [Functor.commShiftIso_id_hom_app, Functor.commShiftIso_id_inv_app, Functor.comp_obj,
    Functor.id_obj, Category.id_comp, Category.comp_id]
  exact ((centralNatTrans a).naturality θ).symm

/-- **A left generator of `Hom(𝒪_X, 𝒪_X[n])` is a right generator** (the hypotheses `hθr` and `hθl`
of the spherical-twist theorem for `E = 𝒪_X`): if every `g : 𝒪_X ⟶ 𝒪_X[n]` is `t ≫ θ` for some
endomorphism `t` of `𝒪_X`, then every `g` is `θ ≫ t[n]` for some `t`. -/
theorem exists_eq_comp_shift_of_exists_eq_comp {n : ℤ}
    (θ : IntegralTransform.structureObj X ⟶ (IntegralTransform.structureObj X)⟦n⟧)
    (hθr : ∀ g : IntegralTransform.structureObj X ⟶ (IntegralTransform.structureObj X)⟦n⟧,
      ∃ t : IntegralTransform.structureObj X ⟶ IntegralTransform.structureObj X, g = t ≫ θ)
    (g : IntegralTransform.structureObj X ⟶ (IntegralTransform.structureObj X)⟦n⟧) :
    ∃ t : IntegralTransform.structureObj X ⟶ IntegralTransform.structureObj X, g = θ ≫ t⟦n⟧' :=
  (hθr g).imp fun t h ↦ h.trans (comp_eq_comp_shift t n θ)

end FourierMukai.Examples.Elliptic

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf/Coercions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite

/-!
# Additive maps between modules of sections

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.IsAdditiveMap`: a map between abelian groups is
  additive.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.IsAdditiveMap.toAddMonoidHom`: the homomorphism
  given by an additive map.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.addCommGrpCat_ofHom_eq_comp`: a composition of
  homomorphisms from its values.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The restriction maps of a module on the small étale site compose, on a section. -/
theorem val_map_comp_hom_apply {C₀ : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS C₀.1 C₀.2)
    {Z₁ Z₂ Z₃ : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ} (x : Z₁ ⟶ Z₂) (y : Z₂ ⟶ Z₃)
    (m : M.val.obj Z₁) :
    ModuleCat.Hom.hom (M.val.map y) (ModuleCat.Hom.hom (M.val.map x) m) =
      ModuleCat.Hom.hom (M.val.map (x ≫ y)) m :=
  (PresheafOfModules.map_comp_apply M.val x y m).symm

/-- A morphism of modules maps zero to zero. -/
theorem moduleCat_hom_apply_zero {R₀ : Type u} [Ring R₀] {M N : ModuleCat.{u} R₀} (A : M ⟶ N) :
    ModuleCat.Hom.hom A 0 = 0 := map_zero _

/-- A morphism of modules is additive. -/
theorem moduleCat_hom_apply_add {R₀ : Type u} [Ring R₀] {M N : ModuleCat.{u} R₀} (A : M ⟶ N)
    (x y : M) : ModuleCat.Hom.hom A (x + y) = ModuleCat.Hom.hom A x + ModuleCat.Hom.hom A y :=
  map_add _ x y

/-- A morphism of modules maps an element that is zero to zero. -/
theorem val_app_apply_zero {R₁ : Type u} [Ring R₁] {P Q : ModuleCat.{u} R₁} (T : P ⟶ Q)
    (z : P) (hz : z = 0) : T z = 0 := by
  subst hz
  exact map_zero _

/-- A morphism of modules maps an element that is a sum to the sum of the values. -/
theorem val_app_apply_add {R₁ : Type u} [Ring R₁] {P Q : ModuleCat.{u} R₁} (T : P ⟶ Q)
    (z x y : P) (hz : z = x + y) : T z = T x + T y := by
  subst hz
  exact map_add _ x y

/-- A homomorphism of abelian groups that fixes each element is the identity. -/
theorem addCommGrpCat_ofHom_eq_id {M : Type u} [AddCommGroup M] (Fc : M →+ M)
    (hid : ∀ m, Fc.toZeroHom.toFun m = m) :
    AddCommGrpCat.ofHom Fc = 𝟙 (AddCommGrpCat.of M) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext hid)

/-- A map between abelian groups that maps zero to zero and is additive. -/
structure IsAdditiveMap {M N : Type u} [AddCommGroup M] [AddCommGroup N] (F : M → N) : Prop
    where
  /-- The function carries zero to zero. -/
  map_zero : F 0 = 0
  /-- The function is additive. -/
  map_add : ∀ x y, F (x + y) = F x + F y

/-- The homomorphism given by an additive map. -/
def IsAdditiveMap.toAddMonoidHom {M N : Type u} [AddCommGroup M] [AddCommGroup N] {F : M → N}
    (h : IsAdditiveMap F) : M →+ N := ⟨⟨F, h.map_zero⟩, h.map_add⟩

/-- The homomorphism given by an additive map has the values of that map. -/
theorem IsAdditiveMap.toAddMonoidHom_apply {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    {F : M → N} (h : IsAdditiveMap F) (m : M) : h.toAddMonoidHom.toZeroHom.toFun m = F m := rfl

/-- A homomorphism of abelian groups with the values of a composition is that composition. -/
theorem addCommGrpCat_ofHom_eq_comp {M N P : Type u} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (Fg : M →+ N) (Fh : N →+ P) (Fc : M →+ P)
    (hcomp : ∀ m, Fh.toZeroHom.toFun (Fg.toZeroHom.toFun m) = Fc.toZeroHom.toFun m) :
    AddCommGrpCat.ofHom Fc = AddCommGrpCat.ofHom Fg ≫ AddCommGrpCat.ofHom Fh :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦ (hcomp m).symm)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end

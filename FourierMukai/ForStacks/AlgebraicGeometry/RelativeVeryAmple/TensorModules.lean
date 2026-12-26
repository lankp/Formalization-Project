/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafCoherence
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaRestrictionSections
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.TensorSheaf
public import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaAffine.IsIso0FZE
public import StacksFrontier.AlgebraicGeometry.RelativeProjLeftGradedTensorGlueChart
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

/-!
# Tensor products of modules on a scheme: sections, open subschemes and powers

For modules `A` and `B` on a scheme `X`, AxiomMath's `Stacks.RelativeVeryAmple.tensorModules X A B`
is the tensor product `A ⊗ B`.  This file gives the morphisms out of the restriction of `A ⊗ B` to
an open subscheme by their values on the sections `a ⊗ b`, and recognizes the family
`n ↦ A ⊗ L^{⊗n}`, for `L` invertible, by its first step.

## Main definitions

In the namespace `Stacks.RelativeVeryAmple`:

* `tmulSection`: the section `a ⊗ b` of `A ⊗ B` over an open.
* `restrictTensorModulesIso`: `(A ⊗ B)|_Y ≅ A' ⊗ B'` for an open immersion `f : Y ⟶ X`, from
  `A|_Y ≅ A'` and `B|_Y ≅ B'`.
* `restrictTensorModulesHom`: the morphism `(A ⊗ B)|_Y ⟶ C|_Y` attached to a morphism
  `A' ⊗ B' ⟶ C'` on `Y`.

## Main results

* `localApp_restrictTensorModulesHom`: the value of that morphism on `a ⊗ b`.
* `localApp_eq_of_tmulSection`: two morphisms out of restrictions of `A ⊗ B` agree over an open if
  they agree on the sections `a ⊗ b`.
* `nonempty_iso_tensorModules_tensorPowModule`: if `A ⊗ L ≅ B 1` and `B n ⊗ L ≅ B (n + 1)` for
  every integer `n`, then `B m ≅ A ⊗ L^{⊗m}` for every integer `m`.

## Implementation notes

AxiomMath writes `A ⊗ B` over the sheaf of rings of the scheme or over that of its ringed space.
The two are definitionally equal, but at a relative `Proj` the comparison is expensive; here it is
made once, for a scheme that is a variable.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CR](https://stacks.math.columbia.edu/tag/01CR)
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct TopologicalSpace
open Stacks.AlgebraicGeometry.ModuleHomGlue Stacks.SheafOfModules.TensorStalkRingedSpace

namespace Stacks.RelativeVeryAmple

variable {X Y : Scheme.{u}}

/-! ### Sections of a tensor product -/

/-- The section `a ⊗ b` of `A ⊗ B` over an open `U`, for sections `a` of `A` and `b` of `B`. -/
def tmulSection (A B : X.Modules) (U : (Opens X)ᵒᵖ) (a : ToType (A.val.obj U))
    (b : ToType (B.val.obj U)) : ToType ((tensorModules X A B).val.obj U) :=
  toTensorSheafSection X.toRingedSpace A B U (a ⊗ₜ b)

/-- The restriction of `a ⊗ b` is the tensor product of the restrictions. -/
theorem map_tmulSection (A B : X.Modules) {U U' : (Opens X)ᵒᵖ} (g : U ⟶ U')
    (a : ToType (A.val.obj U)) (b : ToType (B.val.obj U)) :
    (tensorModules X A B).val.presheaf.map g (tmulSection A B U a b) =
      tmulSection A B U' (A.val.presheaf.map g a) (B.val.presheaf.map g b) :=
  Stacks.AlgebraicGeometry.RestrictionSections.tensorSheafUnit_val_map A B g a b

/-! ### Restriction to an open subscheme -/

section Restrict

variable (f : Y ⟶ X) [IsOpenImmersion f] {A B C : X.Modules} {A' B' C' : Y.Modules}
  (e : A.restrict f ≅ A') (d : B.restrict f ≅ B') (c : C.restrict f ≅ C')
  (μ : tensorModules Y A' B' ⟶ C')

/-- The isomorphism `(A ⊗ B)|_Y ≅ A' ⊗ B'` attached to isomorphisms `A|_Y ≅ A'` and
`B|_Y ≅ B'`, for an open immersion `f : Y ⟶ X`. -/
def restrictTensorModulesIso : (tensorModules X A B).restrict f ≅ tensorModules Y A' B' :=
  Stacks.ProjectionFormula.restrictTensorIso f A B ≪≫
    Stacks.ProjectionFormula.tensorSheafIsoMk e d

/-- The isomorphism `(A ⊗ B)|_Y ≅ A' ⊗ B'` maps `a ⊗ b` to the tensor product of the images. -/
theorem restrictTensorModulesIso_hom_tmulSection (U : Y.Opens)
    (a : ToType (A.val.obj (op (f ''ᵁ U)))) (b : ToType (B.val.obj (op (f ''ᵁ U)))) :
    ((restrictTensorModulesIso f e d).hom.val.app (op U)).hom
        (tmulSection A B (op (f ''ᵁ U)) a b) =
      tmulSection A' B' (op U) ((e.hom.val.app (op U)).hom a) ((d.hom.val.app (op U)).hom b) := by
  refine Eq.trans (congrArg (fun z ↦ ((Stacks.ProjectionFormula.tensorSheafIsoMk
      e d).hom.val.app (op U)).hom z)
    (Stacks.AlgebraicGeometry.RestrictionSections.restrictTensorIso_hom_unit_tmul f A B U a b)) ?_
  exact tensorSheafMap_app_toTensorSheafSection Y.toRingedSpace _ _ _ _ e.hom d.hom U a b

/-- The morphism `(A ⊗ B)|_Y ⟶ C|_Y` attached to a morphism `A' ⊗ B' ⟶ C'` on `Y` and to
isomorphisms `A|_Y ≅ A'`, `B|_Y ≅ B'` and `C|_Y ≅ C'`. -/
def restrictTensorModulesHom : (tensorModules X A B).restrict f ⟶ C.restrict f :=
  (restrictTensorModulesIso f e d).hom ≫ μ ≫ c.inv

/-- If `A' ⊗ B' ⟶ C'` is an isomorphism, so is `(A ⊗ B)|_Y ⟶ C|_Y`. -/
theorem isIso_restrictTensorModulesHom (h : IsIso μ) :
    IsIso (restrictTensorModulesHom f e d c μ) :=
  IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h inferInstance)

/-- The value of `(A ⊗ B)|_Y ⟶ C|_Y` on the section `a ⊗ b` over an open `V` of `X` contained in
`Y`. -/
theorem localApp_restrictTensorModulesHom {V : X.Opens} (p : f ''ᵁ (f ⁻¹ᵁ V) = V)
    (a : ToType (A.val.obj (op V))) (b : ToType (B.val.obj (op V))) :
    localApp f (restrictTensorModulesHom f e d c μ) p (tmulSection A B (op V) a b) =
      C.val.presheaf.map (eqToHom p.symm).op
        ((c.inv.val.app (op (f ⁻¹ᵁ V))).hom
          ((μ.val.app (op (f ⁻¹ᵁ V))).hom
            (tmulSection A' B' (op (f ⁻¹ᵁ V))
              ((e.hom.val.app (op (f ⁻¹ᵁ V))).hom (A.val.presheaf.map (eqToHom p).op a))
              ((d.hom.val.app (op (f ⁻¹ᵁ V))).hom
                (B.val.presheaf.map (eqToHom p).op b))))) := by
  refine Eq.trans (localApp_apply f (restrictTensorModulesHom f e d c μ) p _) ?_
  refine congrArg (fun z ↦ C.val.presheaf.map (eqToHom p.symm).op
    ((c.inv.val.app (op (f ⁻¹ᵁ V))).hom ((μ.val.app (op (f ⁻¹ᵁ V))).hom z))) ?_
  exact Eq.trans
    (congrArg (fun z ↦ ((restrictTensorModulesIso f e d).hom.val.app (op (f ⁻¹ᵁ V))).hom z)
      (map_tmulSection A B (eqToHom p).op a b))
    (restrictTensorModulesIso_hom_tmulSection f e d _ _ _)

end Restrict

/-- Two morphisms `(A ⊗ B)|_{Z₁} ⟶ C|_{Z₁}` and `(A ⊗ B)|_{Z₂} ⟶ C|_{Z₂}`, for open immersions
`Z₁ ⟶ X` and `Z₂ ⟶ X`, agree over an open `V` of `X` contained in both if they agree on the
sections `a ⊗ b` over every such open. -/
theorem localApp_eq_of_tmulSection {Z₁ Z₂ : Scheme.{u}} (f : Z₁ ⟶ X) (g : Z₂ ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] {A B C : X.Modules}
    (ψ : (tensorModules X A B).restrict f ⟶ C.restrict f)
    (ψ' : (tensorModules X A B).restrict g ⟶ C.restrict g)
    {V : X.Opens} {W₁ : Z₁.Opens} {W₂ : Z₂.Opens} (h₁ : f ''ᵁ W₁ = V) (h₂ : g ''ᵁ W₂ = V)
    (h : ∀ (V₀ : X.Opens) (p₁ : f ''ᵁ (f ⁻¹ᵁ V₀) = V₀) (p₂ : g ''ᵁ (g ⁻¹ᵁ V₀) = V₀)
      (a : ToType (A.val.obj (op V₀))) (b : ToType (B.val.obj (op V₀))),
      localApp f ψ p₁ (tmulSection A B (op V₀) a b) =
        localApp g ψ' p₂ (tmulSection A B (op V₀) a b)) :
    localApp f ψ h₁ = localApp g ψ' h₂ :=
  localApp_eq_of_toTensorSheafSection f g ψ ψ' h₁ h₂ h

/-! ### Powers of an invertible module -/

section Powers

variable (L : X.Modules)

/-- The functor `- ⊗ L` on the modules on `X`, for AxiomMath's tensor product of sheaves of modules.
An abbreviation, so that statements about it are statements about
`Stacks.SheafOfModules.Tensor.sheafTensor`. -/
abbrev _root_.AlgebraicGeometry.Scheme.Modules.tensorRight : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj L

variable [Stacks.Ample.IsInvertibleModule X L]

/-- The isomorphism `(A ⊗ L^{⊗n}) ⊗ L ≅ A ⊗ L^{⊗(n+1)}` for `L` invertible and `n` an integer. -/
def tensorModulesTensorPowModuleSuccIso (A : X.Modules) (n : ℤ) :
    tensorModules X (tensorModules X A (Stacks.Ample.tensorPowModule X L n)) L ≅
      tensorModules X A (Stacks.Ample.tensorPowModule X L (n + 1)) :=
  Stacks.SheafOfModules.tensorSheafAssociator X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A
      (Stacks.Ample.tensorPowModule X L n) L ≪≫
    tensorModulesMapIso X (Iso.refl A)
      (tensorModulesMapIso X (Iso.refl _) (Stacks.Ample.tensorPowModuleOneIso X L).symm ≪≫
        Stacks.Ample.tensorPowModuleAddIso X L n 1)

/-- Let `L` be an invertible module and `B` a family of modules indexed by the integers with
`A ⊗ L ≅ B 1` and `B n ⊗ L ≅ B (n + 1)` for every `n`.  Then `B m ≅ A ⊗ L^{⊗m}` for every integer
`m`.  The proof is AxiomMath's `Stacks.AlgebraicGeometry.ProjTwistPowers.nonempty_iso_of_shift`
for the equivalence `- ⊗ L`. -/
theorem nonempty_iso_tensorModules_tensorPowModule (A : X.Modules) (B : ℤ → X.Modules)
    (e : tensorModules X A L ≅ B 1) (b : ∀ n, tensorModules X (B n) L ≅ B (n + 1)) (m : ℤ) :
    Nonempty (B m ≅ tensorModules X A (Stacks.Ample.tensorPowModule X L m)) :=
  have : (Scheme.Modules.tensorRight L).IsEquivalence :=
    isEquivalence_tensorRightFunctor_of_isInvertibleModule X L
  (Stacks.AlgebraicGeometry.ProjTwistPowers.nonempty_iso_of_shift (Scheme.Modules.tensorRight L)
    (fun n ↦ tensorModules X A (Stacks.Ample.tensorPowModule X L n)) B
    (tensorModulesTensorPowModuleSuccIso L A) b (k := 1)
    (tensorModulesMapIso X (Iso.refl A) (Stacks.Ample.tensorPowModuleOneIso X L) ≪≫ e) m).map
    Iso.symm

end Powers

end Stacks.RelativeVeryAmple

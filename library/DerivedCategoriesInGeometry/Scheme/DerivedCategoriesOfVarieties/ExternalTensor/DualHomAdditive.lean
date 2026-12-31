/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/DualHomAdditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHom
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidalPreadditive
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Bilinear

/-!
# The duality bijections of hom-groups are additive and linear

For a finite locally free `𝒪_W`-module `P` the bijection `Hom_{𝒪_W}(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` is
additive, and so is `Hom(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))`. The first is `R`-linear if `W` is
a scheme over `Spec R`.

## Main results

* `CategoryTheory.tensorRightHomEquiv_add`, `CategoryTheory.tensorRightHomEquiv_smul`: the hom-set
  bijection of an exact pairing is additive in a monoidal preadditive category, and linear in a
  monoidal linear one.
* `AlgebraicGeometry.modulesMonoidalPreadditive`, `AlgebraicGeometry.modulesMonoidalLinear`: the
  tensor product of modules on a scheme is biadditive, and `R`-bilinear on an `R`-scheme.
* `AlgebraicGeometry.dualTensorHomEquiv_add`,
  `AlgebraicGeometry.externalTensorDualTensorHomEquiv_add`,
  `AlgebraicGeometry.dualTensorHomEquiv_smul`: the duality bijections are additive, and the first
  is linear.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0FXZ](https://stacks.math.columbia.edu/tag/0FXZ)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.FiniteLocallyFree

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The hom-set bijection of an exact pairing is additive. -/
theorem tensorRightHomEquiv_add (X Y Y' Z : C) [ExactPairing Y Y'] (f g : X ⊗ Y ⟶ Z) :
    tensorRightHomEquiv X Y Y' Z (f + g) =
      tensorRightHomEquiv X Y Y' Z f + tensorRightHomEquiv X Y Y' Z g := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, MonoidalPreadditive.add_whiskerRight,
    Preadditive.comp_add]

/-- The hom-set bijection of an exact pairing is `R`-linear, in an `R`-linear monoidal category
whose tensor product is `R`-bilinear on morphisms. -/
theorem tensorRightHomEquiv_smul {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (X Y Y' Z : C) [ExactPairing Y Y'] (c : R) (f : X ⊗ Y ⟶ Z) :
    tensorRightHomEquiv X Y Y' Z (c • f) = c • tensorRightHomEquiv X Y Y' Z f := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

end CategoryTheory

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

/-- The tensor product of modules on a scheme is biadditive. -/
theorem modulesMonoidalPreadditive (W : Scheme.{u}) : MonoidalPreadditive W.Modules :=
  DCAG.SheafOfModules.OnSpace.monoidalPreadditive W.toRingedSpace

attribute [local instance] modulesMonoidalPreadditive

/-- The duality bijection written out: it is the hom-set bijection of the exact pairing between
`P` and `P^∨` applied to the morphism read along the left unitor `𝒪_W ⊗ P ≅ P`. -/
theorem dualTensorHomEquiv_apply (W : Scheme.{u}) (P F : W.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) P) (q : P ⟶ F) :
    dualTensorHomEquiv W P F hP q =
      @tensorRightHomEquiv W.Modules _ (onSpaceModulesMonoidal W) (𝟙_ W.Modules) P (dualSheaf P) F
        (dualSheafExactPairing W P hP) ((Iso.homFromEquiv (λ_ P)).symm q) :=
  rfl

/-- `Hom(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` is additive. -/
theorem dualTensorHomEquiv_add (W : Scheme.{u}) (P F : W.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) P) (q q' : P ⟶ F) :
    dualTensorHomEquiv W P F hP (q + q') =
      dualTensorHomEquiv W P F hP q + dualTensorHomEquiv W P F hP q' := by
  have hadd : ∀ r r' : P ⟶ F, (Iso.homFromEquiv (λ_ P)).symm (r + r')
      = (Iso.homFromEquiv (λ_ P)).symm r + (Iso.homFromEquiv (λ_ P)).symm r' := fun r r' ↦
    Preadditive.comp_add _ _ _ (λ_ P).hom r r'
  rw [dualTensorHomEquiv_apply, dualTensorHomEquiv_apply, dualTensorHomEquiv_apply, hadd]
  exact @tensorRightHomEquiv_add W.Modules _ _ (onSpaceModulesMonoidal W)
    (modulesMonoidalPreadditive W) (𝟙_ W.Modules) P (dualSheaf P) F
    (dualSheafExactPairing W P hP) _ _

/-- The external-tensor duality bijection written out: it is
`AlgebraicGeometry.dualTensorHomEquiv` at `P = ℰ ⊠ 𝒢` followed by composition with the
isomorphism `(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨` whiskered into the second factor. -/
theorem externalTensorDualTensorHomEquiv_apply {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (E : X.Modules) (G : Y.Modules) (F : (Limits.pullback f g).Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G)
    (q : externalTensorProduct f g E G ⟶ F) :
    externalTensorDualTensorHomEquiv f g E G F hE hG q =
      dualTensorHomEquiv (Limits.pullback f g) (externalTensorProduct f g E G) F
          (isFiniteLocallyFree_externalTensorProduct f g E G hE hG) q ≫
        (F ◁ᵢ externalTensorProductDualIso f g E G hE hG).hom :=
  rfl

/-! ### The two duality bijections are `R`-linear over an affine base -/

section Linear

open DCAG.RegularSequence (globalSmulCenter)

variable (R : Type u) [CommRing R] (W : Over (Spec (.of R)))

/-- A base scalar on the first tensor factor is that scalar on the tensor product. -/
theorem smul_id_whiskerRight (c : R) (A B : W.left.Modules) :
    letI := modulesLinear R W
    (c • 𝟙 A) ▷ B = c • 𝟙 (A ⊗ B) := by
  let := modulesLinear R W
  refine (tensorHom_id (c • 𝟙 A) B).symm.trans
    ((DCAG.SheafOfModules.OnSpace.tensorHom_eq_tensorSheafMap W.left.toRingedSpace
      ((globalSmulCenter W.left (baseRingToGlobalSections R W c)).app A) (𝟙 B)).trans ?_)
  exact tensorSheafMap_globalSmulCenter_left W.left (baseRingToGlobalSections R W c) A B

/-- A base scalar on the second tensor factor is that scalar on the tensor product. -/
theorem whiskerLeft_smul_id (c : R) (A B : W.left.Modules) :
    letI := modulesLinear R W
    A ◁ (c • 𝟙 B) = c • 𝟙 (A ⊗ B) := by
  let := modulesLinear R W
  refine (id_tensorHom A (c • 𝟙 B)).symm.trans
    ((DCAG.SheafOfModules.OnSpace.tensorHom_eq_tensorSheafMap W.left.toRingedSpace
      (𝟙 A) ((globalSmulCenter W.left (baseRingToGlobalSections R W c)).app B)).trans ?_)
  exact tensorSheafMap_globalSmulCenter_right W.left (baseRingToGlobalSections R W c) A B

/-- The tensor product of modules on an `R`-scheme is `R`-bilinear on morphisms. -/
theorem modulesMonoidalLinear :
    letI := modulesLinear R W
    MonoidalLinear R W.left.Modules := by
  let := modulesLinear R W
  have h : ∀ (c : R) {B C' : W.left.Modules} (f : B ⟶ C'), c • f = f ≫ (c • 𝟙 C') := by simp
  refine ⟨fun A B C' c f ↦ ?_, fun c {B C'} f A ↦ ?_⟩
  · rw [h c f, MonoidalCategory.whiskerLeft_comp, whiskerLeft_smul_id R W, Linear.comp_smul,
      Category.comp_id]
  · rw [h c f, MonoidalCategory.comp_whiskerRight, smul_id_whiskerRight R W, Linear.comp_smul,
      Category.comp_id]

/-- `Hom(P, ℱ) ≃ Γ(V, ℱ ⊗ P^∨)` is `R`-linear for any `R`-linear structure on the modules of a
scheme `V` for which the tensor product is `R`-bilinear on morphisms. -/
theorem dualTensorHomEquiv_smul_of_monoidalLinear (V : Scheme.{u}) [Linear R V.Modules]
    [MonoidalLinear R V.Modules] (P F : V.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := V.ringCatSheaf) P) (c : R) (q : P ⟶ F) :
    dualTensorHomEquiv V P F hP (c • q) = c • dualTensorHomEquiv V P F hP q := by
  have hsmul : (Iso.homFromEquiv (λ_ P)).symm (c • q)
      = c • (Iso.homFromEquiv (λ_ P)).symm q := Linear.comp_smul _ _ _ (λ_ P).hom c q
  rw [dualTensorHomEquiv_apply, dualTensorHomEquiv_apply, hsmul]
  exact @CategoryTheory.tensorRightHomEquiv_smul V.Modules _ _ (onSpaceModulesMonoidal V)
    (modulesMonoidalPreadditive V) R _ _ _ (𝟙_ V.Modules) P (dualSheaf P) F
    (dualSheafExactPairing V P hP) c _

/-- `Hom(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` is `R`-linear for `W` a scheme over `R`. -/
theorem dualTensorHomEquiv_smul (P F : W.left.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.left.ringCatSheaf) P) (c : R) (q : P ⟶ F) :
    letI := modulesLinear R W
    dualTensorHomEquiv W.left P F hP (c • q) = c • dualTensorHomEquiv W.left P F hP q :=
  letI := modulesLinear R W
  letI := modulesMonoidalLinear R W
  dualTensorHomEquiv_smul_of_monoidalLinear R W.left P F hP c q

end Linear

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- `Hom(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))` is additive. -/
theorem externalTensorDualTensorHomEquiv_add (E : X.Modules) (G : Y.Modules)
    (F : (Limits.pullback f g).Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G)
    (q q' : externalTensorProduct f g E G ⟶ F) :
    externalTensorDualTensorHomEquiv f g E G F hE hG (q + q') =
      externalTensorDualTensorHomEquiv f g E G F hE hG q +
        externalTensorDualTensorHomEquiv f g E G F hE hG q' := by
  rw [externalTensorDualTensorHomEquiv_apply, externalTensorDualTensorHomEquiv_apply,
    externalTensorDualTensorHomEquiv_apply, dualTensorHomEquiv_add]
  exact Preadditive.add_comp _ _ _ _ _ _

end AlgebraicGeometry

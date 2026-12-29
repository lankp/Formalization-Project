/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjTheta/PowerCompareAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionRingProjTheta.SectionRingComparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic
public import Preliminaries.SheavesOfModules.GradedSectionRing.CoherentNormalisation
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence

/-!
# The two comparisons of the tensor-power families of an invertible sheaf of modules agree

Let `𝒪` be a sheaf of commutative rings on a site and `L` an invertible sheaf of `𝒪`-modules.
The iterated tensor products `DCAG.TensorPowers.natTensorPow` of `L` are compared with the
integer tensor powers `DCAG.SheafOfModules.TensorPower.tensorPower` of [Stacks, Tag 01CU] in
nonnegative degree by `DCAG.SectionRingProjTheta.powIso`, built from
`DCAG.PowerFamilyBridge.natIso`, and by `DCAG.SheafOfModules.Invertible.tensorPowerCompare`,
built from `DCAG.Monoidal.PowerSystem.compare`. The two comparisons are the same isomorphism.

## Main results

* `DCAG.SectionRingProjTheta.powIso_eq_tensorPowerCompare`: the two comparisons agree in every
  nonnegative degree.
* `DCAG.SectionRingProjTheta.powIso_succ` and
  `DCAG.SheafOfModules.Invertible.tensorPowerCompare_succ`: the successor clauses of the two
  comparisons — one more copy of `L` whiskered in, then the successor comparison of Tag 01CU's
  powers.
* `DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso`: the two identifications
  `AlgebraicGeometry.SheafOfModules.tensorIso` and `DCAG.SheafOfModules.tensorObjIso` of a
  monoidal tensor product of sheaves of modules with the tensor product sheaf of [Stacks, Tag
  01CA] agree.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Limits Opposite
open DCAG.SheafOfModules.TensorSheafification
open DCAG.TensorPowers (natTensorPow)

universe v u w

namespace DCAG.Monoidal

/-- A whiskering, an identity and a tensor product with an identity compose to the whiskering of
the composite. -/
theorem whiskerRightIso_trans_tensorIso_refl {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {A B E T : D} (a : A ≅ B) (b : B ≅ E) (G : D) (X : E ⊗ G ≅ T) :
    whiskerRightIso a G ≪≫ (Iso.refl (B ⊗ G)).symm ≪≫ tensorIso b (Iso.refl G) ≪≫ X
      = whiskerRightIso (a ≪≫ b) G ≪≫ X :=
  Iso.ext <| by simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerRightIso_hom,
    tensorIso_hom, Iso.refl_hom, tensorHom_id, Category.id_comp, Category.assoc, comp_whiskerRight]

end DCAG.Monoidal

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (structureRingPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

/-- **The two identifications of a tensor product of sheaves of modules with the tensor product
sheaf of [Stacks, Tag 01CA] agree.** `AlgebraicGeometry.SheafOfModules.tensorIso` is stated for
`DCAG.SheafInternalHom.monoidalCategory` and `DCAG.SheafOfModules.tensorObjIso` for
`DCAG.SheafOfModules.monoidalCategory`. -/
theorem tensorIso_eq_tensorObjIso (F G : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    AlgebraicGeometry.SheafOfModules.tensorIso 𝒪 h𝒪 F G
      = DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 F G :=
  Iso.ext <| by
    rw [DCAG.SheafOfModules.tensorObjIso_def,
      DCAG.SheafOfModules.Tensor.sheafificationIso_eq_eqToIso]
    rfl

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  [AlgebraicGeometry.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

open DCAG.SheafOfModules.TensorPower (tensorPower)

/-- **The successor clause of the comparison of the iterated tensor products with the integer
tensor powers of [Stacks, Tag 01CU].** The comparison in degree `k + 1` is the comparison in
degree `k` whiskered by one more copy of `L`, followed by the successor comparison of Tag 01CU's
powers read through the identification of the tensor product with the tensor product sheaf. -/
theorem tensorPowerCompare_succ (k : ℕ) :
    tensorPowerCompare 𝒪 h𝒪 L (k + 1)
      = whiskerRightIso (tensorPowerCompare 𝒪 h𝒪 L k) L ≪≫
          DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 (tensorPower 𝒪 h𝒪 L (k : ℤ)) L ≪≫
          tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ) :=
  @DCAG.Monoidal.whiskerRightIso_trans_tensorIso_refl _ _
    (DCAG.SheafOfModules.monoidalCategory 𝒪 h𝒪) _ _ _ _
    (natTensorPowUnitShift 𝒪 h𝒪 L k) (natTensorPowCompare 𝒪 h𝒪 L k) L
    (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 (tensorPower 𝒪 h𝒪 L (k : ℤ)) L ≪≫
      tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ))

end DCAG.SheafOfModules.Invertible

namespace DCAG.SectionRingProjTheta

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (structureRingPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  [AlgebraicGeometry.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

open AlgebraicGeometry.SheafOfModules (tensorIso)
open DCAG.SheafOfModules.TensorPower (tensorPower)

/-- **The successor clause of the section-ring bridge's comparison of the two tensor-power
families.** `powIso` in degree `k + 1` is `powIso` in degree `k` whiskered by one more copy of
`L`, followed by the successor comparison of Tag 01CU's powers read through
`AlgebraicGeometry.SheafOfModules.tensorIso`. -/
theorem powIso_succ (k : ℕ) :
    powIso 𝒪 h𝒪 L (k + 1)
      = whiskerRightIso (powIso 𝒪 h𝒪 L k) L ≪≫
          tensorIso 𝒪 h𝒪 (tensorPower 𝒪 h𝒪 L (k : ℤ)) L ≪≫
          DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ) := rfl

/-- **The two comparisons of the iterated tensor products of an invertible sheaf of modules with
the integer tensor powers of [Stacks, Tag 01CU] are the same isomorphism, in every nonnegative
degree.** On one side `powIso`, built from `DCAG.PowerFamilyBridge.natIso`; on the other
`DCAG.SheafOfModules.Invertible.tensorPowerCompare`, the comparison of the two power
systems. -/
theorem powIso_eq_tensorPowerCompare : ∀ n : ℕ,
    powIso 𝒪 h𝒪 L n = DCAG.SheafOfModules.Invertible.tensorPowerCompare 𝒪 h𝒪 L n
  | 0 => rfl
  | n + 1 => by
      rw [powIso_succ, DCAG.SheafOfModules.Invertible.tensorPowerCompare_succ,
        powIso_eq_tensorPowerCompare n,
        DCAG.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso,
        DCAG.SheafOfModules.Invertible.tensorPowerSuccIso_eq_tensorPowerSuccIso]
      rfl

end DCAG.SectionRingProjTheta

end

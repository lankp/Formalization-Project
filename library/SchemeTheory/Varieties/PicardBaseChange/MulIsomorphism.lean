/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardBaseChange/MulIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.Varieties.PicardBaseChange.Sections
public import SchemeTheory.Varieties.PicardBaseChange.InversePairingLinear
public import Preliminaries.SheavesOfModules.PullbackTensor.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# The multiplication clause of Tag 0CDX

Let `X` be a quasi-compact, quasi-separated scheme over a ring `A`, let `φ : A →+* B` be
faithfully flat, and let `L` be an invertible `𝒪_X`-module whose pullback to `X_B` is trivial.
[Stacks, Tag 0CDX] asserts three things: that `Γ(X, L)` and `Γ(X, L^{⊗ -1})` are invertible
`Γ(X, 𝒪_X)`-modules, and that the multiplication map

`Γ(X, L) ⊗_{Γ(X, 𝒪_X)} Γ(X, L^{⊗ -1}) ⟶ Γ(X, 𝒪_X)`

is an isomorphism.  The two invertibility clauses are proved in
`library/SchemeTheory/Varieties/PicardBaseChange/Sections.lean` and
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/InverseSections.lean`.  This file proves the
multiplication clause.

The proof is the source's: the multiplication is surjective after pulling back to `X_B`,
because there `L` is trivial, and surjectivity descends along the faithfully flat ring map
`Γ(X, 𝒪_X) → Γ(X_B, 𝒪_{X_B})`.  Formally it has three independent parts, in the three sections
below:

* an algebraic transfer lemma, which turns surjectivity of a pairing over the base change into
  surjectivity of the original pairing after tensoring;
* two facts about sections of a sheaf tensor product — that the sheafification unit is natural,
  and that the left unit constraint sends `1 ⊗ m` to `m` — from which: over a scheme on which
  `A` is trivial, *every* section of `A ⊗ B` is a product of a section of `A` and a section of
  `B`;
* the identification of the pulled-back multiplication, which is the Tag 01CD comparison
  together with `DCAG.RingedSpace.comparison_pullbackUnit_tmul`.

## Main definitions

* `DCAG.SheafOfModules.Invertible.mulNegOneIso`: the multiplication `L ⊗ L^{⊗ -1} ≅ 𝒪`, with
  the first factor read as `L` itself rather than as its first tensor power.

## Main results

* `DCAG.AlgebraicGeometry.PicardBaseChange`
  `.exists_mulEquiv_globalSections_of_faithfullyFlat_trivialization`: **the multiplication
  clause of Tag 0CDX.**

## Implementation notes

**Where the tag sits.** The multiplication below is
`DCAG.SheafOfModules.Invertible.globalSectionsMulNegOne`
(`library/Preliminaries/SheavesOfModules/PicardBaseChange/InversePairing.lean`), built from the
braiding,
`tensorPowerOneIso` and
one step of the defining integer iteration of Tag 01CU.  That composite **is** Tag 01CU's
coherent multiplication `mulIso 1 (-1)`:
`DCAG.SheafOfModules.Invertible.tensorPowerCoherence_mulIso_one_negOne`
(`StacksFrontier/AlgebraicGeometry/TensorPowerCoherence/NegOne.lean`) proves the equality, the
`TensorPowerCoherence`
structure of Tag 01CU now being part of the development.  The `@[stacks 0CDX]` attribute for
this clause is therefore carried by the transcription written with the coherent multiplication,
`StacksFrontier/AlgebraicGeometry/PicardBaseChange/CoherentMul.lean`, which follows from the theorem
below by that equality; no attribute is attached here only so that the clause has one site.

**The pairing is bundled as a linear map, not as a bilinear function.** The scalars of the
tensor product of two modules of sections are spelled
`(Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (op ⊤)`, where a `TensorProduct` lemma's
pattern wants a bare `CommSemiring`, so `rw [TensorProduct.add_tmul]` does not fire on a goal
about the product of two sections.  Assembling the product as a composition of two linear maps
ascribed at the `Γ(Y, ⊤)` spelling — the discipline of
`library/SchemeTheory/Varieties/PicardBaseChange/InversePairingLinear.lean` — makes bilinearity a
consequence of the construction, and the transfer lemma then takes the bundled map.

**Equations between morphisms of sheaves are read on sections in term mode.** The ringed-space
spellings of the pullback functor, of the tensor product and of the structure sheaf are
definitionally but not syntactically the scheme-level ones, so `rw` at reducible transparency
does not match a ringed-space lemma against a scheme-level goal.  Every such step below
is `PresheafOfModules.hom_congr_apply` or `congrArg` with its arguments supplied, which
typechecks up to definitional equality.  No transparency lever and no `erw` is used.

## References

* [Stacks Project, Tag 0CDX](https://stacks.math.columbia.edu/tag/0CDX)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 058S](https://stacks.math.columbia.edu/tag/058S)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CategoryTheory.Limits Opposite TensorProduct
open PresheafOfModules TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules (unitOne)
open DCAG.SheafOfModules.Invertible
open DCAG.AlgebraicGeometry.ModuleLimits (pullbackTensorIso)
open AlgebraicGeometry.Scheme.Modules (pullbackUnitIso)
open DCAG.AlgebraicGeometry.SectionsBaseChange
open DCAG.AlgebraicGeometry.PicardBaseChange
open AlgebraicGeometry.SheafOfModules (IsInvertible IsTrivial)

universe v u w w₁ w₂ w₃ w₄

/-! ### Sections of a sheaf tensor product -/

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

/-- **The left unit constraint of the sheaf tensor product, on sections**: it sends the product
of the unit section with a section `m` to `m`. -/
theorem toSheafify_tensorProductLeftUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) (U :
      Cᵒᵖ) (m : M.val.obj U) :
    Hom.app (tensorProductLeftUnitor O hO M).hom.val U
        (Hom.app ((structureSheafificationAdjunction O hO).unit.app
          ((PresheafOfModules.tensorObj (O := O)
            ((SheafOfModules.unit
              (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).val)
            (M.val)))) U
          (unitOne U ⊗ₜ m)) = m := by
  have leftUnitorApp : ∀ {R : CommRingCat.{w}} (N : ModuleCat.{w} R) (z : N),
      ConcreteCategory.hom (MonoidalCategory.leftUnitor N).hom ((1 : R) ⊗ₜ[R] z) = z :=
    fun N z => (ModuleCat.MonoidalCategory.leftUnitor_hom_apply 1 z).trans (one_smul _ z)
  have key : (structureSheafificationAdjunction O hO).unit.app
        ((PresheafOfModules.tensorObj (O := O)
          ((SheafOfModules.unit
            (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).val)
          (M.val))) ≫
        (tensorProductLeftUnitor O hO M).hom.val = (λ_ M.val).hom :=
    ((structureSheafificationAdjunction O hO).unit_comp_map_eq_iff
      (tensorProductLeftUnitor O hO M).hom (λ_ M.val).hom).mpr rfl
  exact (PresheafOfModules.hom_congr_apply key U (unitOne U ⊗ₜ m)).trans (leftUnitorApp _ m)

/-- **The multiplication `L ⊗ L^{⊗ -1} ≅ 𝒪`**, with the first factor read as `L` itself rather
than as its first tensor power.  This is
`DCAG.SheafOfModules.Invertible.tensorPowerMulIsoNegOne` precomposed with the identification
`L ≅ L^{⊗ 1}`, so it is the multiplication that
`DCAG.SheafOfModules.Invertible.sectionMulNegOne` evaluates. -/
def mulNegOneIso (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
  O hO))
    [_root_.AlgebraicGeometry.SheafOfModules.IsInvertible O hO L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (L)).obj ((tensorPower O hO L (-1)))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  tensorProductIso O hO (tensorPowerOneIso O hO L).symm (Iso.refl _) ≪≫
    tensorPowerMulIsoNegOne O hO L

end DCAG.SheafOfModules.Invertible

end

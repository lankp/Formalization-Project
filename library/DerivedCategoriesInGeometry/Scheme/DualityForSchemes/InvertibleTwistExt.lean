/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/InvertibleTwistExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerMultiplication
public import Preliminaries.SheavesOfModules.Invertible

/-!
# Twisting by an invertible module, and what it does to `Ext`

Let `O` be a sheaf of commutative rings on a site and let `ℒ` be an invertible `O`-module. The
inverse tensor power `ℒ^{⊗ -1}` undoes tensoring by `ℒ`:

`(ℳ ⊗_O ℒ) ⊗_O ℒ^{⊗ -1} ≅ ℳ`

for an **arbitrary** `O`-module `ℳ`, naturally in `ℳ`. Tensoring by `ℒ` is moreover an
equivalence of the category of `O`-modules, so for a scheme `X` it identifies extension groups:

`Ext^i_{𝒪_X}(ℱ, 𝒢) ≅ Ext^i_{𝒪_X}(ℱ ⊗ ℒ, 𝒢 ⊗ ℒ)`,

and composing the two, `Ext^i_{𝒪_X}(ℒ^{⊗ -1}, 𝒢) ≅ Ext^i_{𝒪_X}(𝒪_X, 𝒢 ⊗ ℒ)`.

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorModuleFunctor`: tensoring by `ℒ`, as an endofunctor of
  `X.Modules` for a scheme `X`; it is an equivalence and it is additive.

## Implementation notes

**Which of the parallel tensor spellings.** The tensor product is
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf` and the inverse power is
`DCAG.SheafOfModules.Invertible.tensorPower`, which at a scheme is
`DCAG.SheafOfModules.Invertible.tensorPowerModule ℒ (-1)`. That is the pair the consumers in
`StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/` use —
`StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwist.lean` states
[Stacks, Tag 0B62] with exactly these two symbols — and no other spelling appears in a statement
here. The library carries several parallel tensor-power constructions;
`DCAG.SheafOfModules.TensorPower.tensorPower` is the one the multiplication isomorphisms of
Tag 01CU are built for, and it is *definitionally* the power used in the statements
(`DCAG.SheafOfModules.Invertible.tensorPower_eq_tensorPower`), so the proofs below use that
API with no comparison lemma and the statements still read in the consumers' spelling.

**The hypothesis is invertibility, not "tensoring is an equivalence".** Every statement here
assumes `AlgebraicGeometry.SheafOfModules.IsInvertible O hO ℒ`, which is what a consumer has.
The Tag 01CU API instead assumes `(tensorRightFunctor O hO ℒ).IsEquivalence`, and that instance
is *not* found by instance search at a scheme: it needs the type of `X.ringCatSheaf.property` to
be recognised as `Presheaf.IsSheaf _ (structureRingPresheaf X.presheaf)`, which is a
definitional unfolding that instance resolution does not perform. Stating the hypothesis as
invertibility and discharging the equivalence instance by the explicit term
`DCAG.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence` is what makes these usable at
a scheme at all.

**The cancellation is a composition of isomorphisms and nothing else.** The three inputs are the
multiplication isomorphism `ℒ^{⊗ -1} ⊗ ℒ^{⊗ 1} ≅ ℒ^{⊗ 0}` of Tag 01CU
(`DCAG.SheafOfModules.TensorPower.tensorPowerMulIso`), the identification of tensoring by a
tensor product with the composite of the two tensor functors
(`DCAG.SheafOfModules.TensorPower.tensorRightFunctorObjIso`), and the right unit constraint
(`DCAG.SheafOfModules.TensorPower.tensorRightUnitIso`). So nothing below rewrites a morphism
equation, and no transparency option is set.

Neither half of the cancellation was available before. `tensorPowerMulIso` multiplies two
*powers* of `ℒ` and says nothing about a general `ℳ`; the monoidal-category-generic
`DCAG.Duality.tensorLeftInvTensorRightIso` is stated for the monoidal structure of
`library/Preliminaries/ModulesOnSites/Sheaf/Monoidal.lean` and for a two-sided inverse in that
structure, so instantiating it at `X.Modules` would need both a proof that `ℒ^{⊗ -1}` is such an
inverse and the comparison between that `⊗` and `tensorSheaf` — strictly more work than the
three-line composition used here, and it would land in the wrong spelling.

**`Ext` at a scheme.** The identifications of `Ext` groups are stated for `X.Modules` with a free
`[HasDerivedCategory X.Modules]` instance binder, so they hold at whichever model of the derived
category the caller has chosen — checked at both: at the locally small
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, which is what plain instance search picks,
and at `HasDerivedCategory.standard` raised to priority `10000`, which is what it takes to
displace it. They are instances of
`CategoryTheory.Abelian.zExt.mapAddEquiv` and `CategoryTheory.DerivedCategory.Ext.mapAddEquiv`,
which hold for an arbitrary equivalence of abelian categories; the only scheme-specific input is
that tensoring by an invertible module *is* such an equivalence, which is Tag 01CS.

The endofunctor `tensorModuleFunctor` is `DCAG.SheafOfModules.TensorPower.tensorRightFunctor`
ascribed at `X.Modules`, the consumers' spelling — the same device as
`DCAG.SheafOfModules.Invertible.tensorPowerModule`, and for the same reason: the unascribed
functor has type `SheafOfModules (structureSheaf X.presheaf _) ⥤ …`, which is only
definitionally `X.Modules ⥤ X.Modules`, and the `Abelian` and `HasDerivedCategory` instances
needed to even state an `Ext` group are not found at the unascribed spelling.
`tensorModuleFunctor_obj` records that its value is the tensor product sheaf, by `rfl`.

For the same reason the `Ext` statements name the category explicitly, as
`Abelian.zExt (C := X.Modules)`: a type ascription on the *argument* does not change the type
Lean infers for it, so without `C := X.Modules` the category is read off
`tensorSheaf X.presheaf _ ℳ ℒ` as `SheafOfModules (structureSheaf X.presheaf _)` and the
`HasDerivedCategory` instance is not found. The isomorphism fed to
`CategoryTheory.Abelian.zExt.congrAddEquiv` inside `zExtInverseTensorAddEquiv` is likewise bound
as an `@Iso X.Modules _ _ _`: passing the category as a named argument there is not enough,
because the universe of its `Category` instance is then still a metavariable when `Abelian` is
synthesized.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible)
open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

universe w v u

namespace DCAG.SheafOfModules.Invertible

/-! ### Tensoring by an invertible module on a scheme, as an equivalence -/

section Scheme

open AlgebraicGeometry

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertible X.presheaf X.ringCatSheaf.property L]

/-- **Tensoring by an invertible `𝒪_X`-module `ℒ`, as an endofunctor of `X.Modules`.** This is
`DCAG.SheafOfModules.TensorPower.tensorRightFunctor` ascribed at the spelling `X.Modules` of
the category of `𝒪_X`-modules, at which the `Abelian` and `HasDerivedCategory` instances needed
to speak of `Ext` are found; its value at `ℳ` is the tensor product sheaf `ℳ ⊗ ℒ`, by
`tensorModuleFunctor_obj`. -/
def tensorModuleFunctor : X.Modules ⥤ X.Modules :=
  (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
      (forget₂ CommRingCat RingCat) X.ringCatSheaf.property⟩).flip.obj L

/-- Tensoring by an invertible `𝒪_X`-module is an equivalence of the category of `𝒪_X`-modules.
This is the content of [Stacks, Tag 01CS], which is registered on the class
`DCAG.SheafOfModules.IsInvertible`; here it is rebound at the `X.Modules` spelling of the
functor, where instance search does not find it. -/
instance tensorModuleFunctor_isEquivalence : (tensorModuleFunctor L).IsEquivalence :=
  DCAG.SheafOfModules.Invertible.tensorRightFunctor_isEquivalence
    X.presheaf X.ringCatSheaf.property L

/-- Tensoring by an invertible `𝒪_X`-module is additive, being an equivalence. -/
instance tensorModuleFunctor_additive : (tensorModuleFunctor L).Additive :=
  Functor.additive_of_isEquivalence _

end Scheme

end DCAG.SheafOfModules.Invertible

end

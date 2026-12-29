/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsGeometricFactor
public import SchemeTheory.LimitsOfSchemes.Invertible
public import Preliminaries.SheavesOfModules.Ample.DescentStep

/-!
# Identifying the Eilenberg-Watts module with the top-degree cohomology of `F`

`EilenbergWattsSituation.lean` proves that for a
`DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation` with affine base and a quasi-coherent
module `F` on `X'`, the endofunctor

> `Φ(M) = H^d(X', F ⊗_{𝒪_{X'}} (f')^* M~)`

of `Γ(Y', ⊤)`-modules **is** tensoring with the single module `Φ(Γ(Y', ⊤))`. The source reads its
conclusion with that module named instead:

> `Φ(M) = H^d(X', F) ⊗_{R'} M`.

This file supplies the identification `Φ(R') ≅ H^d(X', F)` and so states the conclusion in the
source's own form. It is the composite of three isomorphisms at the three factors of the geometric
factor `M ↦ F ⊗ (f')^* M~`: `R'~ ≅ 𝒪_{Spec R'}`, then `(f')^* 𝒪 ≅ 𝒪`, then the **right** unitor
`F ⊗ 𝒪 ≅ F`.

It then removes the affineness of the base from that conclusion in the only way the source itself
does: a situation restricts to any open of its base — `f'⁻¹(V)` is `X ×_Y V`, so the restricted
square is cartesian and no hypothesis on the open or on the base is needed — and over an affine
open the conclusion above applies. The affine opens cover the base, so the conclusion holds at
every point of an **arbitrary** base. Conclusion (b) itself is a single canonical map of sheaves
on `Y'`, and is inverted in `TensorComparisonBase.lean`; see *Where conclusion (b) is proved*
below.

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorLeftFunctorObjUnitIso`: the **right** unitor
  `F ⊗ 𝒪 ≅ F` of the sheafified tensor product on an arbitrary site.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.geometricFactorObjSelfIso`: the geometric factor
  of the affine case takes the base ring to `F` itself.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeTensorCohomologyIso`:
  Eilenberg-Watts for the affine case **with its module named**: `M ↦ H^d(X', F ⊗ (f')^* M~)` is
  tensoring with `H^d(X', F)`.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation.restrictBaseTopDegreeTensorCohomologyIso`
  and
  `DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation`
  `.restrictBaseTopDegreeTensorCohomologyLinearEquiv`: **the same conclusion over an arbitrary
  base, on each affine open of that base**, again in both forms. The base of the situation
  carries no hypothesis; only the open does.

## Implementation notes

*The right unitor costs three lines, because symmetry was already there.* Two left unitors
`𝒪 ⊗ - ≅ 𝟭` are available (`DCAG.InvertibleLocallyFree.tensorLeftFunctorUnitIso` and
`DCAG.SheafOfModules.Invertible.tensorLeftFunctorUnitIso`), and an argument order is not a
spelling: the unit has to sit in the *argument* slot, not in the left factor. What closes the gap
is `DCAG.SheafOfModules.Invertible.tensorLeftFunctorSwap`, the symmetry of the sheafified tensor
product, which is proved beside the second of those two unitors. Re-running the
`leftUnitorNatIso`-and-sheafification argument with the right unitor would be strictly more work
than composing the two.

*The two `tensorLeftFunctor` constants.* `DCAG.SheafOfModules.tensorLeftFunctor` and
`AlgebraicGeometry.SheafOfModules.tensorLeftFunctor` are different constants with the same
definition; `tensorLeftFunctorSwap` is stated at the first and
`tensorLeftFunctorUnitIso` at the second, because inside the namespace
`DCAG.SheafOfModules.Invertible` the relative name wins over the file's explicit
`open AlgebraicGeometry.SheafOfModules`. They are `rfl`-equal, so the composite below needs no
bridge; the names are written out in full so that which one is meant does not depend on the
ambient namespace.

*Nothing had to be built for the other two factors.* `AlgebraicGeometry.tildeSelf` is Mathlib's,
and is `Iso.refl`; `AlgebraicGeometry.Scheme.Modules.pullbackUnitIso` carries
`f^* 𝒪_Y ≅ 𝒪_X` for an **arbitrary** morphism of schemes, the finality of `Opens.map f.base`
being supplied there by `CategoryTheory.final_of_representablyFlat`.

## Where conclusion (b) is proved

Conclusion (b) of [Stacks, Tag 0EX3] is
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.isIso_higherDirectImageTensorMap`, in
`TensorComparisonBase.lean`: the canonical map
`R^d f'_* F' ⊗ G ⟶ R^d f'_*(F' ⊗ (f')^* G)` of `TensorComparisonCanonical.lean` is invertible
for a situation whose base carries no hypothesis, and
`...topDirectImageTensorComparison` packages it as the isomorphism the tag asserts, with the
canonicity condition that pins the map down.  Both carry the tag.

The results below are the other reading of the same mathematics, and they keep their own value:
they name the module one tensors with — `H^d(f'⁻¹(V), F)` — and state the conclusion as the
displayed tensor identity of the source, module by module over the ring of an affine open, which
is the shape the source's own Eilenberg-Watts argument produces.  They carry no tag because the
tag is registered where the single canonical map of sheaves on `Y'` is inverted; the last two
also present the quasi-coherent module on the base as `M~` for a module `M` over the ring of the
open, which over an affine scheme is a choice of presentation rather than a restriction.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.TopDegreeBaseChange
open DCAG.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe v u w

noncomputable section

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **The right unitor of the sheafified tensor product**: `F ⊗ 𝒪 ≅ F`, with the structure sheaf
in the *argument* slot of the tensor functor rather than in the left factor. The existing unitors
put it in the left factor, so this is not a respelling of them; the symmetry
`tensorLeftFunctorSwap` moves the unit across and `tensorLeftFunctorUnitIso` then cancels it. -/
def tensorLeftFunctorObjUnitIso (F : _root_.SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (F))).obj
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
        ≅ F :=
  DCAG.SheafOfModules.Invertible.tensorLeftFunctorSwap O hO
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
        F ≪≫
    (DCAG.SheafOfModules.Invertible.tensorLeftFunctorUnitIso O hO).app F

end DCAG.SheafOfModules.Invertible

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

variable (R : Type u) [CommRing R] (W : Over (Spec (CommRingCat.of R)))

/-- **The tilde factor takes the base ring to the structure sheaf.** This is Mathlib's
`AlgebraicGeometry.tildeSelf`, which is `Iso.refl`; the content is only that
`CommRingCat.of_carrier` is `rfl`, so `R` and the carrier of `CommRingCat.of R` are the same
ring. -/
def tildeFactorObjSelfIso :
    (tildeFactor R).obj (ModuleCat.of R R) ≅
      (show (Spec (CommRingCat.of R)).Modules from
        _root_.SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) :=
  AlgebraicGeometry.tildeSelf (R := CommRingCat.of R)

/-- **The pullback factor takes the structure sheaf to the structure sheaf**, `(f')^* 𝒪 ≅ 𝒪`. The
morphism is arbitrary: the comparison map always exists and is invertible because
`Opens.map W.hom.base` is final. -/
def pullbackFactorObjUnitIso :
    (pullbackFactor R W).obj
        (show (Spec (CommRingCat.of R)).Modules from
          _root_.SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) ≅
      (show W.left.Modules from _root_.SheafOfModules.unit W.left.ringCatSheaf) :=
  AlgebraicGeometry.Scheme.Modules.pullbackUnitIso W.hom

/-- **The tensor factor takes the structure sheaf to `F`**, `F ⊗ 𝒪 ≅ F`. This is the right unitor
at the spelling `tensorFactor` is written in. -/
def tensorFactorObjUnitIso (F : _root_.SheafOfModules.{u} W.left.ringCatSheaf) :
    (tensorFactor R W F).obj
      (show W.left.Modules from _root_.SheafOfModules.unit W.left.ringCatSheaf) ≅ F :=
  DCAG.SheafOfModules.Invertible.tensorLeftFunctorObjUnitIso W.left.presheaf
    (ringSheafCond W.left) F

/-- **The geometric factor takes the base ring to `F` itself**: `F ⊗ (f')^* R~ ≅ F`. The three
isomorphisms above, composed at the three factors of `M ↦ F ⊗ (f')^* M~`. -/
def geometricFactorFormulaObjSelfIso (F : _root_.SheafOfModules.{u} W.left.ringCatSheaf) :
    (geometricFactorFormula R W F).obj (ModuleCat.of R R) ≅ (show W.left.Modules from F) :=
  (pullbackFactor R W ⋙ tensorFactor R W F).mapIso (tildeFactorObjSelfIso R) ≪≫
    (tensorFactor R W F).mapIso (pullbackFactorObjUnitIso R W) ≪≫
    tensorFactorObjUnitIso R W F

/-- **The geometric factor `T` of the affine case takes the base ring to `F`**, inside the full
subcategory of quasi-coherent modules. The inclusion is fully faithful, so the isomorphism of the
underlying modules suffices. -/
def geometricFactorObjSelfIso
    (F : (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory) :
    (geometricFactor R W F).obj (ModuleCat.of R R) ≅ F :=
  (ObjectProperty.fullyFaithfulι
      (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf)).preimageIso
    (geometricFactorFormulaObjSelfIso R W F.obj)

section Cohomology

variable (d : ℕ)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

/-- **The Eilenberg-Watts module of the affine case is the top-degree cohomology of `F`**:
`Φ(R) ≅ H^d(X', F)`, as `R`-modules. This is `geometricFactorObjSelfIso` carried through the
cohomological tail of `affineTopDegreeFunctor`. -/
def affineTopDegreeFunctorObjSelfIso
    (F : (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory) :
    (affineTopDegreeFunctor R W d (geometricFactor R W F)).obj (ModuleCat.of R R) ≅
      (ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))).obj
        ((qcohCohomology W.left d).obj F) :=
  (qcohCohomology W.left d ⋙
    ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))).mapIso (geometricFactorObjSelfIso R W F)

/-- **Eilenberg-Watts for the affine case of [Stacks, Tag 0EX3] (b), with its module named.** The
endofunctor `M ↦ H^d(X', F ⊗ (f')^* M~)` of `R`-modules is tensoring with `H^d(X', F)` — which is
the form the source states, where `affineTopDegreeTensorIso` concludes only that it is tensoring
with `Φ(R)`. -/
def affineTopDegreeTensorCohomologyIso
    (F : (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory)
    [QuasiCompact W.hom] [QuasiSeparated W.hom]
    (hvan : ∀ G : W.left.Modules, G.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj G)) :
    MonoidalCategory.tensorLeft
        ((ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))).obj
          ((qcohCohomology W.left d).obj F)) ≅
      affineTopDegreeFunctor R W d (geometricFactor R W F) :=
  (MonoidalCategory.curriedTensor (ModuleCat.{u} R)).mapIso
      (affineTopDegreeFunctorObjSelfIso R W d F).symm ≪≫
    affineTopDegreeTensorIso R W F d hvan

end Cohomology

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

noncomputable section

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation

end

end

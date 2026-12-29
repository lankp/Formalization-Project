/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeTensorFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FreePowerSheaf
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# The tensor product of two free sheaves of modules

Let `O♯` be a sheaf of commutative rings on a site `(C, J)`. The free sheaf of `O♯`-modules on a
type `I` is by definition the coproduct of `I` copies of the structure sheaf, and the tensor
product of sheaves of modules preserves coproducts in each variable, so

`O♯^{(I)} ⊗ O♯^{(K)} ≅ O♯^{(I × K)}`.

This file proves that, and the two consequences the free-presentation statements of Stacks
Section 17.21 consume: the first term `M₂ ⊗ Sym^k(M₁)` (respectively `M₂ ⊗ ⋀^k(M₁)`) of the
three-term sequence of Tag 01CJ is free of finite rank as soon as `M₂` and `M₁` are.

## Main definitions

* `DCAG.SheafOfModules.freeTensorFreeIso`: **the tensor product of two free sheaves of modules
  is free on the product of the two index types.**
* `DCAG.SheafOfModules.tensorIsoFree`: the same for two sheaves of modules merely
  *isomorphic* to free ones.

## Implementation notes

**Two spellings of the tensor product, crossed once.** The flip
`(DCAG.SheafOfModules.Tensor.sheafTensor O♯).flip.obj F` is the endofunctor `A ↦ (A ⊗ F)^#`
over the base written `DCAG.commRingSheafToRingSheaf O♯`, and it is the one carrying the
coproduct-preservation instance `DCAG.preservesColimitsOfSize_sheafTensorRight`.
`DCAG.SheafOfModules.Tensor.sheafTensor` is the bifunctor over the base written
`CategoryTheory.Sheaf.toRingCat J O♯`, and it is the one every statement about the sequences of
Tag 01CJ uses. The two bases are definitionally equal and the two functors agree on objects by
`rfl` (`tensorSheafBifunctor_obj`). Every *statement* below is written in the bifunctor
spelling, and the crossing happens only inside the proofs, where defeq is checked once by `:=`
rather than by a rewrite. Writing `freeTensorFreeIso` the other way round and converting
afterwards exhausts the heartbeat budget: the conversion is then between two `Iso`s, whose `hom`
fields are functor applications, instead of between two objects.

**The functor argument of `PreservesCoproduct.iso` is named.** Left implicit it is a
metavariable that the ascribed bifunctor type cannot solve, and the application fails with a
type mismatch mentioning the unsolved functor. This is the "name the implicits" discipline that
the one-line `whnf` timeouts in this development all come down to.

**Finiteness is carried as a hypothesis of the conclusion, not of the statement**, in
`exists_finite_nonempty_tensor_iso_free`: the isomorphism exists for arbitrary index types and
only its finiteness needs `[Finite I]` and `[Finite K]`, so the general statement is the useful
one and the finite consumers below instantiate it.

**Nothing here is specialized to a ringed space**, and nothing is narrowed: the site universes
`u`, `v` are independent of the module universe `w`, which is the universe of the ring as well,
forced for `DCAG.SheafOfModules.Tensor.sheafTensor` exactly as it is in
`Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras`.

**No `@[stacks]` attribute.** The free-presentation assertions of Section 17.21 are Tag 01CJ
together with Tag 01CK(6); the sequences themselves are carried by
`SheafOfModules.SymPresentation.symmetricPresentation_exact` and
`SheafOfModules.ExtPresentation.exteriorPresentation_exact`, and the freeness of the powers by
`DCAG.SheafOfModules.symmetricPowerFreeIso` and `exteriorPowerFreeIso`. This file supplies
the one term of those sequences that neither covers, and asserts nothing a tag states that is
not already proved in those files.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **The tensor product of two free sheaves of modules is free on the product of the two
index types.** -/
noncomputable def freeTensorFreeIso (I K : Type w) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj (_root_.SheafOfModules.free (R :=
        CategoryTheory.Sheaf.toRingCat J Osharp) I)).obj (_root_.SheafOfModules.free (R :=
        CategoryTheory.Sheaf.toRingCat J Osharp) K) ≅
      _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) (I × K) :=
  haveI : HasColimitsOfShape (Discrete I)
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp).obj) :=
    PresheafOfModules.hasColimitsOfShape _ _
  haveI : HasColimitsOfShape (Discrete I)
      (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)) :=
    _root_.SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
      _ _
  haveI : ∀ X : Type w, HasColimitsOfShape (Discrete X)
      (PresheafOfModules.{w} (DCAG.commRingSheafToRingSheaf Osharp).obj) :=
    fun _ => PresheafOfModules.hasColimitsOfShape _ _
  haveI : HasColimitsOfShape (Discrete I)
      (_root_.SheafOfModules.{w} (DCAG.commRingSheafToRingSheaf Osharp)) :=
    _root_.SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
      _ _
  haveI := DCAG.preservesColimitsOfSize_sheafTensorRight.{v, u, w, w} Osharp
    (_root_.SheafOfModules.free (R := DCAG.commRingSheafToRingSheaf Osharp) K)
  PreservesCoproduct.iso
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} Osharp).flip.obj
        (_root_.SheafOfModules.free (R := DCAG.commRingSheafToRingSheaf Osharp) K))
      (fun _ : I => _root_.SheafOfModules.unit (DCAG.commRingSheafToRingSheaf Osharp)) ≪≫
    Sigma.mapIso (fun _ : I => DCAG.TensorCoherence.tensorSheafUnitIso
      (_root_.SheafOfModules.free (R := DCAG.commRingSheafToRingSheaf Osharp) K)) ≪≫
    _root_.SheafOfModules.freeSigmaIso (fun _ : I => K) ≪≫
    (_root_.SheafOfModules.freeFunctor).mapIso (Equiv.sigmaEquivProd I K).toIso

/-- **The tensor product of two sheaves of modules isomorphic to free ones is free**, on the
product of the two index types. -/
noncomputable def tensorIsoFree
    {A B : _root_.SheafOfModules.{w} (CategoryTheory.Sheaf.toRingCat J Osharp)} {I K : Type w}
    (eA : A ≅ _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) I)
    (eB : B ≅ _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) K) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj A).obj B ≅
      _root_.SheafOfModules.free (R := CategoryTheory.Sheaf.toRingCat J Osharp) (I × K) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).mapIso eA).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).mapIso eB) ≪≫ freeTensorFreeIso J I
          K

end DCAG.SheafOfModules

end

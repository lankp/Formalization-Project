/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SheafInternalHomFirstVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# The internal Hom of sheaves of modules, in the first variable

Let `O` be a sheaf of commutative rings on a site and `H` a sheaf of `O`-modules.

## Main definitions

* `DCAG.SheafOfModules.InternalHom.ihomCokernelIsoKernel`: the internal Hom out of a cokernel is a
  kernel.
* `DCAG.SheafOfModules.InternalHom.ihomCoproductIsoProduct`: the internal Hom out of a coproduct is
  a product.
* `DCAG.SheafOfModules.InternalHom.ihomUnitIso`: the internal Hom out of the structure sheaf is `H`.
* `DCAG.SheafOfModules.InternalHom.ihomFreeIsoProduct`: the internal Hom out of a free sheaf of
  modules is a product of copies of `H`.

## References

* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

noncomputable section

universe v u

namespace DCAG.SheafOfModules.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory _root_.SheafOfModules.monoidalClosed

variable (H : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- The internal Hom into `H` out of a cokernel of `g` is the kernel of the internal Hom of `g`. -/
@[sga "4 IV 12.2" "partial, special case"]
public def ihomCokernelIsoKernel
    {A B N : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    {g : A ⟶ B} {p : B ⟶ N} {hp : g ≫ p = 0} (hc : IsColimit (CokernelCofork.ofπ p hp)) :
    (MonoidalClosed.internalHom.flip.obj H).obj (op N) ≅
      kernel ((MonoidalClosed.internalHom.flip.obj H).map g.op) :=
  (MonoidalClosed.internalHom.flip.obj H).mapIso
      ((IsColimit.coconePointUniqueUpToIso hc (colimit.isColimit _)).op.symm ≪≫
        (kernelOpOp g).symm) ≪≫
    PreservesKernel.iso _ g.op

/-- The dual of a coproduct is the product of the duals, the first-variable internal hom being
continuous. -/
public def ihomCoproductIsoProduct {α : Type (max u v)}
    (Z : α → _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (MonoidalClosed.internalHom.flip.obj H).obj (op (∐ Z)) ≅
      ∏ᶜ fun a => (MonoidalClosed.internalHom.flip.obj H).obj (op (Z a)) :=
  (MonoidalClosed.internalHom.flip.obj H).mapIso (opCoproductIsoProduct Z) ≪≫
    PreservesProduct.iso _ _

/-- The internal Hom into `H` out of the structure sheaf is `H`. -/
public def ihomUnitIso :
    (MonoidalClosed.internalHom.flip.obj H).obj
      (op (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) ≅ H :=
  (MonoidalClosed.internalHom.flip.obj H).mapIso (_root_.SheafOfModules.unitIso R).op ≪≫
    (MonoidalClosed.unitNatIso.app H).symm

/-- The internal Hom into `H` out of the free sheaf of modules on `ι` is the product of `ι` copies
of `H`. -/
public def ihomFreeIsoProduct (ι : Type (max u v)) :
    (MonoidalClosed.internalHom.flip.obj H).obj (op (_root_.SheafOfModules.free (R :=
        DCAG.SheafOfModules.Tensor.ringSheaf R) ι)) ≅ ∏ᶜ fun _ : ι => H :=
  ihomCoproductIsoProduct R H (fun _ : ι => _root_.SheafOfModules.unit _) ≪≫
    Pi.whiskerEquiv (Equiv.refl ι) (fun _ => (ihomUnitIso R H).symm)

end DCAG.SheafOfModules.InternalHom

end

end

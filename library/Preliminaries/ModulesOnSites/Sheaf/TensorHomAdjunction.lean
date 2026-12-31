/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorHomAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.InternalHomMonoidalComparison
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# The adjunction of tensor product and internal Hom of sheaves of modules

Let `F` be a sheaf of modules on a ringed site.

## Main definitions

* `DCAG.SheafOfModules.InternalHom.tensorLeftAdjunction`: the functor `F ⊗ -` is left adjoint to
  `Hom(F, -)`.
* `DCAG.SheafOfModules.InternalHom.ihomIsoInternalHom`: the internal Hom of the closed monoidal
  structure is the internal Hom sheaf.

## Implementation notes

The adjunction is stated for each of the three forms of the tensor product.

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open DCAG.PresheafOfModules.InternalHom

noncomputable section

universe v u

namespace DCAG.SheafOfModules.InternalHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- Sheafification is left adjoint to the forgetful functor from sheaves of modules to presheaves of
modules. -/
def sheafifyForgetAdjunction :
    DCAG.SheafOfModules.Tensor.sheafification.{_, _, _, max u v} R ⊣
      _root_.SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R) :=
  DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R

variable (F : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

/-- The tensor product with `F` is left adjoint to the internal Hom from `F`: `Hom(F ⊗ G, H) =
Hom(G, Hom(F, H))`. -/
def sheafTensorHomAdjunction :
    (DCAG.SheafOfModules.Tensor.sheafTensor R).obj F ⊣
      internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  Adjunction.restrictFullyFaithful
    ((tensorLeftInternalHomAdjunction R.obj F.val).comp (sheafifyForgetAdjunction R))
    (_root_.SheafOfModules.fullyFaithfulForget _) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

/-- The functor `F ⊗ -` is left adjoint to `Hom(F, -)`, for the monoidal structure with tensor
product `sheafTensor`. -/
def reseatedTensorLeftAdjunction :
    @tensorLeft _ _ (_root_.SheafOfModules.monoidalCategorySheafTensor R) F ⊣
      internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  sheafTensorHomAdjunction R F

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.monoidalClosed

/-- The functor `F ⊗ -` is left adjoint to `Hom(F, -)`, for the localized monoidal structure. -/
def tensorLeftAdjunction :
    tensorLeft F ⊣ internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  Adjunction.ofNatIsoLeft (sheafTensorHomAdjunction R F)
    (_root_.SheafOfModules.sheafTensorIsoApp R F).symm

/-- The internal hom of sheaves of modules is the internal Hom sheaf. -/
def ihomIsoInternalHomSecondFunctor :
    ihom F ≅ internalHomSecondFunctor.{v, u, max u v, u} J R F :=
  Adjunction.rightAdjointUniq (ihom.adjunction F) (tensorLeftAdjunction R F)

/-- The internal hom of sheaves of modules is the internal Hom sheaf, object level. -/
def ihomIsoInternalHom
    (G : _root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (ihom F).obj G ≅ (internalHomSecondFunctor.{v, u, max u v, u} J R F).obj G :=
  (ihomIsoInternalHomSecondFunctor R F).app G

end DCAG.SheafOfModules.InternalHom

end

end

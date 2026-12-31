/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.ExactSupportInternalHom
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pullback and the internal Hom of sheaves of modules

For a morphism of ringed spaces `f : X ⟶ Y` and a sheaf of `𝒪_Y`-modules `F`,
`f_* 𝓗om_{𝒪_X}(f^*F, G) ≅ 𝓗om_{𝒪_Y}(F, f_*G)`, naturally in the `𝒪_X`-module `G`.

## Main definitions

* `DCAG.PullbackSheafTensor.pullbackTensorLeftIso`: `f^*(F ⊗ -) ≅ f^*F ⊗ f^*(-)`.
* `DCAG.PullbackSheafTensor.pushforwardInternalHomPullbackIso`: the isomorphism above.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.SheafOfModules.InternalHom DCAG.RingedSpace

universe u

namespace DCAG.PullbackSheafTensor

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- `f^*(F ⊗ -) ≅ f^*F ⊗ f^*(-)`, as an isomorphism of functors. -/
def pullbackTensorLeftIso (F : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).obj F ⋙ modulePullback f ≅
      modulePullback f ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).obj
        ((modulePullback f).obj F) :=
  NatIso.ofComponents (fun T => sheafTensorComparisonIso f F T)
    (fun w => (sheafTensorComparison_naturality_right f F w).symm)

/-- **The internal adjunction of pullback and pushforward**:
`f_* 𝓗om(f^*F, G) ≅ 𝓗om(F, f_*G)`, naturally in `G`. -/
@[sga "4 IV 13.4" "special case"]
def pushforwardInternalHomPullbackIso (F : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    modulePushforward f ⋙ internalHomSecondFunctor.{u, u, u, u}
        (Opens.grothendieckTopology Y.carrier) Y.sheaf F ≅
      internalHomSecondFunctor.{u, u, u, u} (Opens.grothendieckTopology X.carrier) X.sheaf
        ((modulePullback f).obj F) ⋙ modulePushforward f :=
  Adjunction.rightAdjointUniq
    ((sheafTensorHomAdjunction Y.sheaf F).comp (modulePullbackPushforwardAdjunction f))
    (Adjunction.ofNatIsoLeft
      ((modulePullbackPushforwardAdjunction f).comp
        (sheafTensorHomAdjunction X.sheaf ((modulePullback f).obj F)))
      (pullbackTensorLeftIso f F).symm)

end DCAG.PullbackSheafTensor

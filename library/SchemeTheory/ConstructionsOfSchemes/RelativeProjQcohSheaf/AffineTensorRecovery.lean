/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineTensorRecovery.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Global sections of a tensor product on `Spec R`

For quasi-coherent modules `F` and `G` on `Spec R`, the global sections of `F ⊗ G` are the
tensor product over `R` of those of `F` and `G`.  Here `F ⊗ G` is the tensor product of the monoidal
category of sheaves of modules.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineTensorRecovery.gammaTmul`: the pure tensor of two global sections.
* `DCAG.AlgebraicGeometry.AffineTensorRecovery.gammaTensorEquiv`: the isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.AffineTensorRecovery.isQuasicoherent_tensorObj`: the tensor product of
  quasi-coherent modules is quasi-coherent.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.AffineTensorRecovery

open DCAG.RingedSpace (structureRingSheaf pullbackFunctor pushforwardFunctor pullbackAdjunction)

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

/-- The tensor product of two quasi-coherent modules on a ringed space is quasi-coherent
([Stacks, Tag 01CE]). -/
instance isQuasicoherent_tensorObj (X : RingedSpace.{u, u})
    (A B : SheafOfModules.{u} (structureRingSheaf X))
    [A.IsQuasicoherent] [B.IsQuasicoherent] :
    (A ⊗ B).IsQuasicoherent :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent X A B ‹_› ‹_›

variable {R : CommRingCat.{u}}

/-- A module on `Spec R`, as a sheaf of modules on the ringed space of `Spec R`. -/
abbrev ofSpec (F : (Spec R).Modules) :
    SheafOfModules.{u} (structureRingSheaf (Spec R).toRingedSpace) := F

/-- The tensor product of two modules on `Spec R`, as a sheaf of modules on the ringed space. -/
abbrev tensorSheafMod (F G : (Spec R).Modules) :
    SheafOfModules.{u} (structureRingSheaf (Spec R).toRingedSpace) := ofSpec F ⊗ ofSpec G

/-- The tensor product of two modules on `Spec R`. -/
abbrev tensorMod (F G : (Spec R).Modules) : (Spec R).Modules := tensorSheafMod F G

/-- The pure tensor of two global sections, as a global section of `F ⊗ G`. -/
def gammaTmul (F G : (Spec R).Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    Γ(tensorMod F G, ⊤) :=
  AlgebraicGeometry.TildeTensor.gammaTmulG F G s t

/-- The isomorphism from the tensor product over `R` of the global sections of `F` and `G` to the
global sections of `F ⊗ G`, for quasi-coherent `F` and `G` ([Stacks, Tag 01I8]). -/
def gammaTensorEquiv (F G : (Spec R).Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    (Γ(F, ⊤) ⊗[R] Γ(G, ⊤)) ≃ₗ[R] Γ(tensorMod F G, ⊤) :=
  AlgebraicGeometry.TildeTensor.gammaTensorEquiv F G

/-- The isomorphism `gammaTensorEquiv` sends `s ⊗ₜ t` to `gammaTmul F G s t`. -/
@[simp] lemma gammaTensorEquiv_tmul (F G : (Spec R).Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTensorEquiv F G (s ⊗ₜ[R] t) = gammaTmul F G s t :=
  rfl

/-- The tensor product of two quasi-coherent modules on `Spec R` is quasi-coherent. -/
instance isQuasicoherent_tensorMod (F G : (Spec R).Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] : (tensorMod F G).IsQuasicoherent :=
  @isQuasicoherent_tensorObj (Spec R).toRingedSpace (ofSpec F) (ofSpec G) ‹_› ‹_›

end DCAG.AlgebraicGeometry.AffineTensorRecovery

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineTensorRecovery.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.RelativeProjQcohSheaf.AffineHomRecovery
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global sections of a tensor product, at the spelling a twisting is stated in

A twisting of a quadruple of Section 01NS is a homomorphism of sheaves of graded algebras, and
its multiplicativity is an equality of morphisms out of a tensor product of two pieces of the
graded algebra, pulled back along the structure morphism of the test scheme. Reducing such an
equality to a computation on global sections over an affine base needs two facts about the
tensor product of Tag 01CA at the spelling
`DCAG.SheafOfModules.Strict.monoidalCategory`, in which the tensor product is the tensor
product sheaf on the nose:

* the tensor product of two quasi-coherent modules is quasi-coherent (Tag 01CE), so that the
  mapping property of a quasi-coherent module over an affine base applies to it;
* over an affine base the global sections of the tensor product are the tensor product of the
  global sections (Tag 01I8), so that a linear map out of them is determined by its values on
  pure tensors.

Both are already proved in this repository, the first for a ringed space and the second on
`Spec R`, but at the `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` spelling of the
tensor product. This file restates them with the monoidal `⊗`, which is the same object on the
nose, and records the consequence for a morphism out of a pullback.

## Main results

* `DCAG.AlgebraicGeometry.AffineTensorRecovery.isQuasicoherent_tensorObj`: **Tag 01CE at the
  monoidal spelling** — `A ⊗ B` is quasi-coherent when `A` and `B` are.
* `DCAG.AlgebraicGeometry.AffineTensorRecovery.gammaTensorEquiv`: **Tag 01I8 on global
  sections at the monoidal spelling** — `Γ(F) ⊗_R Γ(G) ≃ Γ(F ⊗ G)` on `Spec R`.

## Implementation notes

The monoidal structure in play is the one a twisting is stated with,
`DCAG.PullbackGradedAlgebra.monoidalCategory`, whose tensor product on objects is
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf` by definition and hence Tag 01CB's
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` by `rfl`
(`DCAG.TensorSheafSpellingIso.tensorSheaf_eq`). No comparison isomorphism is therefore
inserted anywhere below: each statement is its counterpart retyped, and the crossing happens at
the `:=`.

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

/-- **Stacks Project, Tag 01CE, at the monoidal spelling.** The tensor product of two
quasi-coherent sheaves of modules on a ringed space is quasi-coherent, for the monoidal product
of Tag 01CA whose tensor product is the tensor product sheaf on the nose. -/
instance isQuasicoherent_tensorObj (X : RingedSpace.{u, u})
    (A B : SheafOfModules.{u} (structureRingSheaf X))
    [A.IsQuasicoherent] [B.IsQuasicoherent] :
    (A ⊗ B).IsQuasicoherent :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent X A B ‹_› ‹_›

variable {R : CommRingCat.{u}}

/-- A sheaf of modules on `Spec R`, retyped over the `DCAG.RingedSpace.structureRingSheaf`
spelling of the structure sheaf of rings, which is the spelling the monoidal product of Tag 01CA
is indexed by. The crossing of the `rfl`-equality of the two spellings is done here, once. -/
abbrev ofSpec (F : (Spec R).Modules) :
    SheafOfModules.{u} (structureRingSheaf (Spec R).toRingedSpace) := F

/-- The monoidal product of two sheaves of modules on `Spec R`. -/
abbrev tensorSheafMod (F G : (Spec R).Modules) :
    SheafOfModules.{u} (structureRingSheaf (Spec R).toRingedSpace) := ofSpec F ⊗ ofSpec G

/-- The monoidal product of two sheaves of modules on `Spec R`, retyped as an object of
`(Spec R).Modules`. -/
abbrev tensorMod (F G : (Spec R).Modules) : (Spec R).Modules := tensorSheafMod F G

/-- The global section of `F ⊗ G` attached to a pair of global sections of `F` and `G`: the
image of the pure tensor under the unit of the sheafification that forms the tensor product. -/
@[sga "3 VIIA 3.1.2" "special case"]
def gammaTmul (F G : (Spec R).Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    Γ(tensorMod F G, ⊤) :=
  AlgebraicGeometry.TildeTensor.gammaTmulG F G s t

/-- **Stacks Project, Tag 01I8 on global sections, at the monoidal spelling.** For
quasi-coherent `F` and `G` on `Spec R` the canonical map
`Γ(Spec R, F) ⊗_R Γ(Spec R, G) ⟶ Γ(Spec R, F ⊗ G)` is an isomorphism of `R`-modules. -/
def gammaTensorEquiv (F G : (Spec R).Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    (Γ(F, ⊤) ⊗[R] Γ(G, ⊤)) ≃ₗ[R] Γ(tensorMod F G, ⊤) :=
  AlgebraicGeometry.TildeTensor.gammaTensorEquiv F G

/-- `gammaTensorEquiv` sends a pure tensor `s ⊗ₜ t` to `gammaTmul F G s t`. -/
@[simp] lemma gammaTensorEquiv_tmul (F G : (Spec R).Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTensorEquiv F G (s ⊗ₜ[R] t) = gammaTmul F G s t :=
  rfl

/-- Tag 01CE for the monoidal product of two quasi-coherent modules on `Spec R`, at the
`AlgebraicGeometry.Scheme.Modules` spelling of the category, which is the spelling the mapping
property of a quasi-coherent module over an affine base is stated in. -/
instance isQuasicoherent_tensorMod (F G : (Spec R).Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] : (tensorMod F G).IsQuasicoherent :=
  @isQuasicoherent_tensorObj (Spec R).toRingedSpace (ofSpec F) (ofSpec G) ‹_› ‹_›

end DCAG.AlgebraicGeometry.AffineTensorRecovery

end

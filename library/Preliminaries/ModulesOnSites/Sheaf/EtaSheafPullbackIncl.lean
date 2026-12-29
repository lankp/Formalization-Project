/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EtaSheafPullbackIncl.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafPullback
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback comparison of Stacks 01CD is compatible with the ideal inclusion

Let `f : X ⟶ Y` be a morphism of ringed spaces, `I` an invertible sheaf of `𝒪_Y`-modules and
`ι : I ⟶ 𝒪_Y` an inclusion of it as an ideal. The sheaf-theoretic décalage of Tag 0GT6 is built
from the integer ideal powers `I^{⊗ n} ⊗ -` of
`Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf` together with the transition
maps
`DCAG.IdealTorsion.Eta.idealPowerIncl` that `ι` induces between consecutive powers. Comparing
a décalage on `Y` with a décalage on `X` needs the interchange
`f^*(I^{⊗ n} ⊗ M) ≅ (f^*I)^{⊗ n} ⊗ f^*M` of
`Preliminaries.ModulesOnSites.Sheaf.EtaSheafPullback` *and* the compatibility of that
interchange with the transition maps. This file supplies the degree-`0` case of the latter,
which is the only degree in which anything has to be checked: the transport of
`Preliminaries.Categories.Equivalence.PowIntertwinerSucc` lifts it to every integer degree.

## Main definitions

* `DCAG.IdealTorsion.Eta.pullbackIdealIncl`: **the pullback `f^*ι` of the ideal inclusion**,
  `f^*I ⟶ 𝒪_X`: the pullback of `ι` followed by the identification `f^*𝒪_Y ≅ 𝒪_X`.

## Main results

* `DCAG.IdealTorsion.Eta.idealSection_pullbackIdealIncl`: the ambient section represented by
  `f^*ι` at a pullback-unit image is the image under `f^♯` of the one represented by `ι`.

## Implementation notes

**The route, and why it is the short one.** Both sides of the main identity are morphisms out of
the pullback `f^*(M ⊗ I)`, so `DCAG.PullbackTensorCoherence.pullback_tensor_hom_ext` reduces
the identity to the pullback-unit images of the local pure tensors — the adjunction `f^* ⊣ f_*`
turns a morphism out of a pullback into its adjoint transpose, whose source is a tensor product
sheaf, where `PresheafOfModules.tensorSheaf_hom_ext` applies. On those sections every morphism
involved already has a section formula:
`DCAG.PullbackTensorCoherence.pullbackTensorComparison_pullbackUnit` for the comparison of
Tag 01CD, `DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit` for the identification
`f^*𝒪_Y ≅ 𝒪_X`, and `DCAG.RingedSpace.pullbackUnit_smul` and `pullbackUnit_naturality` for
the pullback unit. The one formula that did not exist is the one for `idealPowerIncl` itself in
degree `0`, and that is `idealPowerIncl_zero_tmul` below.

Nothing here goes through a tensorator of a monoidal functor. In particular the identity is
*not* obtained from `DCAG.PullbackMonoidalSheaf.pullbackMonoidal`, whose tensorator is pinned
only to the presheaf-level comparison and is not known to agree with
`DCAG.RingedSpace.comparison`; it is obtained from the sheaf-level comparison directly, on
sections.

**Why degree `0` is the only degree that needs an argument.** `idealPowerIncl X I ι n M` is
`(powSuccIso _ n M).inv ≫ (ι ⊗ 1) ≫ (right unitor)`, and in degree `0` the successor comparison
is the identity, so the inclusion *is* `(ι ⊗ 1)` followed by the right unitor. That is the
hypothesis `ha` of `DCAG.Equivalence.powIntertwineObj_incl`, which lifts it to every integer
degree with no further input.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0GT6](https://stacks.math.columbia.edu/tag/0GT6)
-/

@[expose] public section

/- The spelling `(DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)` of the structure sheaf of rings
is a composite of definitions that are not reducible, so instance search does not see through it
and the scalar action on sections of a sheaf of modules typed this way is not found. Making the
links locally unfoldable is what lets it be found; this is the same declaration, for the same
reason, as in `Preliminaries.ModulesOnSites.Sheaf.EtaSheafPullback`. -/
attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory

open scoped TensorProduct

open RingedSpaceModuleAdjunction (opensMap modulePullbackObjUnitIso)

open DCAG.RingedSpace (pullbackFunctor comparisonBifunctorIso pullbackUnit pullbackUnit_smul
  pullbackUnit_naturality sharp structureRingSheaf)

open DCAG.PullbackTensorCoherence (tmul pullbackTensorComparison pullback_tensor_hom_ext
  pullbackTensorComparison_pullbackUnit)

universe u

namespace DCAG.IdealTorsion.Eta

/- The monoidal structure of Tag 01CA on sheaves of modules, which is the one the section
formulas of `Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence` are stated
over. It is a `local instance` there for the same reason as here: it is deliberately not global,
since a second monoidal structure on the same category exists. -/
attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-! ### The pullback of the ideal inclusion -/

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- **The pullback of an ideal inclusion**, `f^*ι : f^*I ⟶ 𝒪_X`: the pullback of `ι` followed by
the identification `f^*𝒪_Y ≅ 𝒪_X` of `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`,
which is invertible because the inverse-image functor on opens is final. -/
noncomputable def pullbackIdealIncl
    (I : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (ι : I ⟶ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf))) :
    (pullbackFunctor f).obj I ⟶
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) :=
  (pullbackFunctor f).map ι ≫ (modulePullbackObjUnitIso f).hom

/-- The ambient section represented by `f^*ι` at the pullback-unit image of a section `a` of `I`
is the image under `f^♯` of the ambient section represented by `ι` at `a`. -/
theorem idealSection_pullbackIdealIncl
    (I : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (ι : I ⟶ SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)))
    (U : (Opens Y.carrier)ᵒᵖ)
    (a : I.val.obj U) :
    DCAG.IdealTorsion.idealSection X (pullbackIdealIncl f I ι) ((opensMap f).op.obj U)
        (pullbackUnit f I U a) =
      sharp f U (DCAG.IdealTorsion.idealSection Y ι U a) :=
  (pullbackUnit_naturality f ι U a ▸
      DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit f U
        (DCAG.IdealTorsion.idealSection Y ι U a) :
    (modulePullbackObjUnitIso f).hom.val.app ((opensMap f).op.obj U)
        (((pullbackFunctor f).map ι).val.app ((opensMap f).op.obj U)
          (pullbackUnit f I U a)) =
      sharp f U (DCAG.IdealTorsion.idealSection Y ι U a))

end DCAG.IdealTorsion.Eta

end

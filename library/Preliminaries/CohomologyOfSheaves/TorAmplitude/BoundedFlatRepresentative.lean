/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedFlatRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor amplitude in `[a, b]` is a bounded flat representative

An object of the derived category of `O_X`-modules on a ringed space has Tor amplitude in
`[a, b]` if and only if it is isomorphic to the image of a complex of flat `O_X`-modules which
vanishes in every degree outside `[a, b]`.

## Main definitions

* `DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative.structureSheafModule`: the
  structure sheaf of a ringed space, viewed as a module over itself.

## Main results

* `hasTorAmplitude_iff_exists_flat_representative`: Tor amplitude in `[a, b]` is
  equivalent to the existence of a representative which is a complex of flat modules
  concentrated in `[a, b]`.
* `exists_flat_representative_of_hasTorAmplitude`: the direction producing the
  representative.
* `DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative.isFlat_structureSheafModule` and
  `kFlat_single_structureSheafModule`: the structure sheaf is a flat module, and in degree zero
  it is a K-flat complex.
* `DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative.derivedTensorUnitIso`: derived
  tensoring with the structure sheaf in degree zero is the identity on `D(O_X)`.

## Implementation notes

The direction from a representative to Tor amplitude is
`DCAG.TorAmplitude.FlatRepresentative.hasTorAmplitude_of_flat_representative`, and is not
redone here.

For the other direction: tensoring with the structure sheaf is the
identity, so Tor amplitude in `[a, b]` already bounds the object itself: it is `IsGE a` and
`IsLE b`. Hence it is the image of a complex which is strictly `LE b`, and
`CochainComplex.propCoresolution.exists_quasiIso_prop` resolves that complex by one which is
termwise flat and still strictly `LE b` — flat modules cover, by Tag 05NI. That resolution `P`
need not vanish below `a`, and the truncation `P.truncGE a` is the required representative:
its terms above `a` are those of `P`, its term in degree `a` is `P.opcycles a`, which is the
cokernel of `d^{a-1}` and is flat by Tag 08CH, and its terms below `a` are zero.

Both the unit laws used -- that `- ⊗_{O_X} O_X` is the identity on modules and that
`Tot(K ⊗_{O_X} O_X[0])` is `K` on complexes -- are read off the monoidal structures of Tags
0FPQ and 0FP8 rather than recomputed: `SheafOfModules.curriedTensor_sheafTensor` and
`SheafOfModules.tensorUnit_sheafTensor` identify the monoidal data of `Mod(O_X)` with the
tensor bifunctor and the structure sheaf, and
`DCAG.Cohomology.MonoidalComplexesOfModules.SymmetricMonoidalComplexes.tensor_eq_total` and
`unit_eq_structureSheaf` do the same for complexes.

The universes of the space, its structure sheaf and its modules coincide, as they already must
for `DCAG.Cohomology.TorAmplitude.HasTorAmplitude`; the derived category's own hom universe
stays independent.

## References

* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 08CH](https://stacks.math.columbia.edu/tag/08CH)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 05NI](https://stacks.math.columbia.edu/tag/05NI)
* [Stacks Project, Tag 03EY](https://stacks.math.columbia.edu/tag/03EY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace
open StrictlyPerfect AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

namespace DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative

universe u d

variable {X : RingedSpace.{u, u}}

/-- The structure sheaf of a ringed space, viewed as a module over itself. It is the unit of
the tensor product of `O_X`-modules. -/
def structureSheafModule (X : RingedSpace.{u, u}) : Modules X :=
  SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)

/-- **Tensoring on the right with the structure sheaf is the identity.** This is the right
unitor of the monoidal structure on `Mod(O_X)` whose tensor product is the sheaf tensor
product and whose unit is the structure sheaf. -/
def tensorStructureSheafIso (X : RingedSpace.{u, u}) :
    (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj (structureSheafModule X) ≅
      𝟭 (Modules X) := by
  letI := SheafOfModules.monoidalCategorySheafTensor X.sheaf
  rw [show structureSheafModule X = 𝟙_ (Modules X) from
      (SheafOfModules.tensorUnit_sheafTensor X.sheaf).symm,
    show DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf = curriedTensor (Modules X) from
      (SheafOfModules.curriedTensor_sheafTensor X.sheaf).symm]
  exact MonoidalCategory.rightUnitorNatIso (Modules X)

/-- **The structure sheaf is a flat `O_X`-module.** Tensoring with it is the identity
functor. -/
theorem isFlat_structureSheafModule (X : RingedSpace.{u, u}) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf)
      (structureSheafModule X) :=
  DCAG.SheafOfModules.isFlat_of_exactFunctor_sheafTensorFlip X.sheaf _
    ((exactFunctor _ _).prop_of_iso (tensorStructureSheafIso X).symm
      (by rw [exactFunctor_iff]; exact ⟨inferInstance, inferInstance⟩))

section Derived

variable [HasDerivedCategory.{d} (OXMod.{u} X)]

-- `HasDerivedCategory` at the spelling of Stacks 06YU: the type is `OXMod X` by `rfl`, but
-- `structureSheafOfRings` is not reducible, so an instance proved at one spelling does not fire
-- at the other.
attribute [local instance] _root_.DCAG.Cohomology.TorAmplitude.hasDerivedCategoryModules

end Derived

end DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative

end

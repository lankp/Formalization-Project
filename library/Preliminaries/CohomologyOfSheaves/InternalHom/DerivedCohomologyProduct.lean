/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCohomologyProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSheafExt
public import Preliminaries.CohomologyOfSheaves.InternalHom.StructureSheafModulesMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.TensorComplex.CohomologyProduct

/-!
# The cohomology product of a derived tensor product on a ringed space

Let `(X, O_X)` be a ringed space and let `K`, `L` be objects of `D(O_X)`. Tensoring cocycle
representatives on K-flat models gives a canonical map of sheaves of `O_X`-modules

`Hⁱ(K) ⊗_{O_X} Hʲ(L) ⟶ Hⁱ⁺ʲ(K ⊗^L_{O_X} L)`.

This is the sheaf-level counterpart of the product on the cohomology of a derived tensor
product of complexes of modules over a commutative ring.

Composing it with the map induced by the derived composition morphism of Stacks 0A8V gives the
multiplication on Ext sheaves,

`Ext^a_{O_X}(L, M) ⊗_{O_X} Ext^b_{O_X}(K, L) ⟶ Ext^{a + b}_{O_X}(K, M)`.

## Implementation notes

The construction at the level of complexes is `CochainComplex.tensorHomology`, which is stated
for an arbitrary monoidal preadditive category with homology; what this file adds is the
monoidal seating of `Mod(O_X)` on the sheafified tensor product and the passage from complexes
to the derived category.

The monoidal structure on `Mod(O_X)` is a named local instance rather than a synthesized one,
as in the internal Hom development: the universes of the site `Opens X` and of the sections of
`O_X` coincide, so instance search would have to solve `max ?u ?v =?= u` with both unknown.

The passage to the derived category chooses the K-flat models supplied by the ringed site, and
transports the complex-level product along the comparison isomorphisms identifying the derived
tensor product of two K-flat complexes with their total tensor complex. No coherence across
different choices of model is asserted.

**Why the total tensor complex is named at this file's spelling.** The chosen K-flat
representative `DCAG.SheafOfModules.kFlatRepresentative` is stated over
`SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Rc)`, which pairs
`Rc.obj ⋙ forget₂ CommRingCat RingCat` with the sheaf condition directly, whereas the monoidal
structure above is `monoidalSpace'` over `StructureSheafModules Rc`, i.e. over
`(sheafCompose _ (forget₂ CommRingCat RingCat)).obj Rc`. The two sheaves of rings are the same
sheaf, but `Tensor.ringSheaf` is a plain `def`, so seeing it needs default transparency, which
*elaboration* has and instance search does not; and the two spellings differ in an explicit
argument of `SheafOfModules`, so the goal's discrimination key is computed at the first spelling
and the `*Space'` instances carried at the second are never retrieved. No transparency attribute
helps, and nothing is missing from the library: the monoidal structure at the first spelling is
`SheafOfModules.monoidalCategorySheafTensor (J := Opens.grothendieckTopology X) Rc`, which
typechecks there and which search cannot reach for the universe reason recorded above.

So the two kinds of crossing are each resolved at elaboration time, with no instance registered
and no term changed. Where the category of the result is still a metavariable — the applications
of `HomologicalComplex.tensorObj` — the application is ascribed to
`CochainComplex (StructureSheafModules Rc) ℤ`: the expected type is propagated into it before
its arguments are elaborated, so its category and that category's instance come out as this
file's, and the representatives are then checked against a concrete type at default
transparency. Where the category is read off an argument whose type is already fixed — `⊗ᵢ`,
`⊗ₘ` and `CochainComplex.tensorCycles` — ascription cannot redirect it, because the application
elaborator takes the category from the argument's own inferred type; there the monoidal witness
is handed over positionally instead, with the category and preadditive slots left to resolve as
they did before. This is the device the sibling
`StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCohomologyProductNaturality` uses for
the same crossing, in the form of a functor ascription on `Tensor.sheafTensor`.

`CategoryTheory.sheafCompose` and `DCAG.SheafOfModules.Tensor.ringSheaf` are made
`instance_reducible` for this file, as they are in that sibling. That is not what clears the
instances above — it cannot, for the discrimination-key reason just given — but the last `rw` of
`homologyπ_derivedCohomologyTensorProduct` needs it: keyed matching runs at `instances`
transparency, and without it the pattern of `homologyπ_tensorComplexHomology` is not found in a
goal whose complexes are spelled through `Tensor.ringSheaf`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Category Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local instance_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

attribute [local instance] monoidalSpace' symmetricSpace' monoidalPreadditiveSpace'
  monoidalClosedSpace'

/-- `- ⊗_{O_X} 𝒢` commutes with colimits. -/
local instance preservesColimitTensorRightSpace' {T : Type*} [Category T]
    (F : T ⥤ StructureSheafModules Rc) (N : StructureSheafModules Rc) :
    PreservesColimit F (tensorRight N) :=
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
    (J := Opens.grothendieckTopology X) Rc F N

/-- `- ⊗_{O_X} 𝒢` commutes with finite colimits. -/
local instance preservesFiniteColimitsTensorRight'
    (N : StructureSheafModules Rc) : PreservesFiniteColimits (tensorRight N) where
  preservesFiniteColimits _ := ⟨fun {_} => inferInstance⟩

/-- `𝒢 ⊗_{O_X} -` commutes with finite colimits: the symmetry identifies it with
`- ⊗_{O_X} 𝒢`. -/
local instance preservesFiniteColimitsTensorLeft'
    (N : StructureSheafModules Rc) : PreservesFiniteColimits (tensorLeft N) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N).symm

end DCAG.SheafOfModules

end

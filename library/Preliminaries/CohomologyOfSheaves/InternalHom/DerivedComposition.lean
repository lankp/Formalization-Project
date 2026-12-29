/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.TensorTotalComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCompositionConstruction
import Preliminaries.Tags.StacksAttribute

/-!
# Composition for the derived internal hom on a ringed space

Let `(X, O_X)` be a ringed space and let `K`, `L`, `M` be objects of `D(O_X)`. Composing a map
`L ⟶ M` with a map `K ⟶ L` gives a canonical morphism

`RSheafHom(L, M) ⊗^L_{O_X} RSheafHom(K, L) ⟶ RSheafHom(K, M)`

in `D(O_X)`, functorial in all three objects. This is Stacks 0A8V.

A topological space with a sheaf of commutative rings *is* a ringed site, namely the site of its
opens with the open-cover topology, so the ringed-site derived composition of Stacks 0A98
applies verbatim. The declarations below read it off along `DCAG.SheafOfModules.ringedSite`,
for the derived internal hom of `DCAG.SheafOfModules.derivedInternalHom`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafHomComposition` (Stacks 0A8V): the canonical composition
  morphism.

## Main results

* `DCAG.SheafOfModules.derivedSheafHomComposition_natural_source`,
  `DCAG.SheafOfModules.derivedSheafHomComposition_natural_target` and
  `DCAG.SheafOfModules.derivedSheafHomComposition_dinatural_middle` (Stacks 0A8V): composition
  is contravariant in the source, covariant in the target, and dinatural in the intermediate
  object.

## Implementation notes

Variance in the intermediate object `L` is dinaturality rather than naturality: `L` occurs
covariantly in the left tensor factor `RSheafHom(L, M)` and contravariantly in the right one
`RSheafHom(K, L)`, so a morphism `L ⟶ L'` may be absorbed into either factor, and the two
absorptions agree after composing.

The K-flat model computation needs no quasi-isomorphism hypothesis on the map
`H ⟶ SheafHom^•(K, L)`: the identity holds for every such map, and K-flatness of `H` enters only
to make the source comparison an isomorphism. The complex-level composition morphism appearing
there is `AlgebraicGeometry.RingedSite.compositionMap`, which is the declaration carrying
Stacks 0A91 and 0A8N.

`CategoryTheory.sheafCompose` is made `implicit_reducible` for this file, as in the module
`InternalHomComplexQuasiIso` of
`DCAG.Topology.Sheaves.Cohomology.HomComplexAndStrictPerfection`,
where `ringedSite` is defined. `_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)` is
`SheafOfModules (Tensor.ringSheaf.{u, u, u} Rc)`, i.e. modules over
`(sheafCompose _ (forget₂ CommRingCat RingCat)).obj Rc`, whereas
`SheafOfModules (Tensor.ringSheaf.{u, u, u} Rc)` — the category the ringed-site declarations are
stated over — is modules over `DCAG.SheafOfModules.Tensor.ringSheaf Rc`, which pairs the
composite presheaf with the sheaf condition directly. The two sheaves of rings are equal, but only
after unfolding `sheafCompose`, so without this the K-injectivity hypotheses of
`derivedSheafHomComposition_kFlatModel` are carried at the first spelling and are not found at the
second.

## References

* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor.{u, u, u, u, u} Rc)
      (ComplexShape.up ℤ)]

/-- For objects `K`, `L`, `M` of `D(O_X)` on a ringed space, the canonical composition morphism

`RSheafHom(L, M) ⊗^L_{O_X} RSheafHom(K, L) ⟶ RSheafHom(K, M)`

in `D(O_X)`, obtained from the composition morphism of internal Hom complexes after passing to
K-injective representatives of `L` and `M` and a K-flat model of the internal Hom complex into
the representative of `L`. -/
@[stacks 0A8V "the canonical composition morphism"]
def derivedSheafHomComposition
    (K L M : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    ((derivedTensor Rc).obj (((derivedSheafHom Rc).obj (op L)).obj M)).obj
        (((derivedSheafHom Rc).obj (op K)).obj L) ⟶
      ((derivedSheafHom Rc).obj (op K)).obj M :=
  RingedSite.derivedSheafHomComposition (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) (derivedInternalHom Rc) K L M

/-- Derived composition is contravariant in the source object. -/
@[stacks 0A8V "functoriality in the source"]
theorem derivedSheafHomComposition_natural_source
    {K K' : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))}
    (k : K' ⟶ K)
    (L M : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    derivedSheafHomComposition Rc K L M ≫ derivedSheafHomMap Rc k (𝟙 M) =
      derivedTensorMap Rc (𝟙 (((derivedSheafHom Rc).obj (op L)).obj M))
          (derivedSheafHomMap Rc k (𝟙 L)) ≫
        derivedSheafHomComposition Rc K' L M :=
  RingedSite.derivedSheafHomComposition_natural_source (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) (derivedInternalHom Rc) k L M

/-- Derived composition is covariant in the target object. -/
@[stacks 0A8V "functoriality in the target"]
theorem derivedSheafHomComposition_natural_target
    (K L : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)))
    {M M' : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))}
    (m : M ⟶ M') :
    derivedSheafHomComposition Rc K L M ≫ derivedSheafHomMap Rc (𝟙 K) m =
      derivedTensorMap Rc (derivedSheafHomMap Rc (𝟙 L) m)
          (𝟙 (((derivedSheafHom Rc).obj (op K)).obj L)) ≫
        derivedSheafHomComposition Rc K L M' :=
  RingedSite.derivedSheafHomComposition_natural_target (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) (derivedInternalHom Rc) K L m

/-- Derived composition is dinatural in the intermediate object: a morphism `L ⟶ L'` may be
absorbed covariantly into the left tensor factor or contravariantly into the right one, with the
same result. -/
@[stacks 0A8V "functoriality in the intermediate object"]
theorem derivedSheafHomComposition_dinatural_middle
    (K : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)))
    {L L' : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))}
    (l : L ⟶ L')
    (M : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    derivedTensorMap Rc (𝟙 (((derivedSheafHom Rc).obj (op L')).obj M))
          (derivedSheafHomMap Rc (𝟙 K) l) ≫
        derivedSheafHomComposition Rc K L' M =
      derivedTensorMap Rc (derivedSheafHomMap Rc l (𝟙 M))
          (𝟙 (((derivedSheafHom Rc).obj (op K)).obj L)) ≫
        derivedSheafHomComposition Rc K L M :=
  RingedSite.derivedSheafHomComposition_dinatural_middle (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) (derivedInternalHom Rc) K l M

end DCAG.SheafOfModules

end

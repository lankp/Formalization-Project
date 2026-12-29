/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCompositionConstruction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
import Preliminaries.Tags.StacksAttribute

/-! # The derived dual and the canonical map `M ⊗^L L^∨ ⟶ RSheafHom(L, M)`

Let `(C, O)` be a ringed site. The **dual** of an object `L` of `D(O)` is
`L^∨ = RSheafHom(L, O)`, the derived internal Hom into the structure sheaf. **Stacks 08JD**
asserts, for every object `M` of `D(O)`, a canonical map

`M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)`

in `D(O)`, functorial in `M`, together with the canonical map of abelian groups

`H⁰(C, M ⊗^L_O L^∨) ⟶ Hom_{D(O)}(L, M)`

that it induces on degree-zero global hypercohomology.

The canonical map is the composition morphism of derived internal Homs of Stacks 0A98 taken at
intermediate object the structure sheaf: its source there is
`RSheafHom(O, M) ⊗^L_O RSheafHom(L, O)`, and the left factor is `M` because the derived
internal Hom out of the structure sheaf is the identity functor. Functoriality in `M` is the
covariant naturality of Stacks 0A98 in its target, transported along that identification. The
map on degree-zero global hypercohomology is the hypercohomology of the canonical map followed
by the identification `H⁰(C, RSheafHom(L, M)) ≅ Hom_{D(O)}(L, M)` of Stacks 08JA; it is a map
of abelian groups because hypercohomology of a morphism is additive and Stacks 08JA is an
isomorphism of abelian groups.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedDual`: the dual `L^∨ = RSheafHom(L, O)`.
* `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom`: **Stacks 08JD**, the canonical
  map `M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)`.
* `AlgebraicGeometry.RingedSite.derivedInternalHomOfBifunctor`: the derived internal Hom datum
  of Stacks 0A97 carried by the bifunctor `RSheafHom(-, -)` itself.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality`: the canonical map is
  natural in `M`.

## What this file does not contain

Stacks 08JD asserts that the induced map of abelian groups
`H⁰(C, M ⊗^L_O L^∨) ⟶ Hom_{D(O)}(L, M)` is functorial in `M`. That clause is not stated below,
but it is **proved**, in
`Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality`,
as `AlgebraicGeometry.RingedSite.derivedTensorDualGlobalSectionsMap_naturality`. It lives in a
separate module only because it needs the naturality of Stacks 08JA, which is not in the import
closure of this one.

What that naturality supplies is the compatibility of the identification
`H⁰(C, RSheafHom(L, M)) ≅ Hom_{D(O)}(L, M)` of Stacks 08JA with postcomposition in `M`: a
morphism `m : M ⟶ M'` carries `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv X
L M` to `derivedSheafHomGlobalSectionsEquiv X L M'` along hypercohomology of `RSheafHom(L, m)`
on one side and along `· ≫ m` on the other. It is
`AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_target`, the
covariant half of
`AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality` of
`Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomModelIndependence`.
The naturality of Stacks 08JA rests on the naturality of Stacks 0A94, which needs a
compatibility of
`AlgebraicGeometry.RingedSite.SheafHomComplex.globalSectionsIso` with
`AlgebraicGeometry.RingedSite.homMap` that the characterising structure does not record; that
compatibility is `AlgebraicGeometry.RingedSite.globalSectionsIso_homMap_v` and the naturality of
Stacks 0A94 globally is
`AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality`.

## Implementation notes

Stacks 0A98 is parametrised by a derived tensor product datum
(`DCAG.SheafOfModules.DerivedTensorProduct`, Stacks 06YU) and a derived internal Hom datum
(`AlgebraicGeometry.RingedSite.DerivedInternalHom`, Stacks 0A97). The tensor product datum is
carried as a parameter here, since nothing below inspects it; the statements therefore apply to
any derived tensor product, in particular to
`DCAG.SheafOfModules.canonicalDerivedTensorProduct`.

The internal Hom datum, by contrast, is **instantiated**, at
`AlgebraicGeometry.RingedSite.derivedInternalHomOfBifunctor`, whose bifunctor is literally
`AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor`. This is forced: the two further inputs
are the identification `RSheafHom(O, -) ≅ 𝟭` of
`AlgebraicGeometry.RingedSite.derivedStructureSheafHomIso` and Stacks 08JA, and both are stated
for that bifunctor, so the three only compose there. Instantiating is not a choice of data: the
datum has a genuine body, its comparison field being
`AlgebraicGeometry.RingedSite.derivedSheafHomComparison` and its naturality field
`AlgebraicGeometry.RingedSite.derivedSheafHomComparison_naturality`; it is *not*
`AlgebraicGeometry.RingedSite.canonicalDerivedInternalHom`, whose bifunctor is opaque.

The structure sheaf in degree zero is `AlgebraicGeometry.RingedSite.derivedStructureSheaf`, the
same object the unit identification is stated for, so no bridge between two spellings of the
unit is needed.

The universes are the diagonal `RingedSite.{u, u, u}` of the whole Section 34 cluster, with the
derived category the standard one, as it must be for Stacks 08JA to apply.

## References

* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The derived internal Hom of Stacks 0A97 as a datum on the bifunctor `RSheafHom(-, -)`
itself: its K-injective model comparison is the comparison of that bifunctor, and the
naturality field is the naturality of that comparison. -/
abbrev derivedInternalHomOfBifunctor : DerivedInternalHom X where
  hom := derivedSheafHomBifunctor X
  homComparison A B _ := derivedSheafHomComparison X A B
  homComparison_natural f g := derivedSheafHomComparison_naturality X f g

/-- The bifunctor of `derivedInternalHomOfBifunctor` is `RSheafHom(-, -)`. -/
@[simp]
lemma derivedInternalHomOfBifunctor_hom :
    (derivedInternalHomOfBifunctor X).hom = derivedSheafHomBifunctor X :=
  rfl

/-- **The derived dual.** For an object `L` of `D(O)` the dual is `L^∨ = RSheafHom(L, O)`, the
derived internal Hom from `L` into the structure sheaf in degree zero. -/
abbrev derivedDual
    (L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  ((derivedSheafHomBifunctor X).obj (op L)).obj (derivedStructureSheaf X)

variable
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
    u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  (T : DCAG.SheafOfModules.DerivedTensorProduct X)

/-- **Stacks 08JD: the canonical map `M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)`.** It is the composition
morphism of derived internal Homs of Stacks 0A98, taken at intermediate object the structure
sheaf, after the left tensor factor `M` has been identified with `RSheafHom(O, M)`. -/
@[stacks 08JD "the canonical map"]
def derivedTensorDualToSheafHom
    (L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    (T.tensor.obj M).obj (derivedDual X L) ⟶
      ((derivedSheafHomBifunctor X).obj (op L)).obj M :=
  (T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
    derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
      (derivedStructureSheaf X) M

/-- **The canonical map of Stacks 08JD is functorial in `M`.** This is the covariant naturality
of the composition morphism of Stacks 0A98 in its target, together with the naturality of the
identification of `M` with `RSheafHom(O, M)`. -/
theorem derivedTensorDualToSheafHom_naturality
    (L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {M M' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (m : M ⟶ M') :
    (T.tensor.map m).app (derivedDual X L) ≫ derivedTensorDualToSheafHom X T L M' =
      derivedTensorDualToSheafHom X T L M ≫
        ((derivedSheafHomBifunctor X).obj (op L)).map m := by
  have hunit : (derivedStructureSheafHomIso X M).inv ≫
      ((derivedSheafHomBifunctor X).obj (op (derivedStructureSheaf X))).map m =
        m ≫ (derivedStructureSheafHomIso X M').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact derivedStructureSheafHomIso_naturality X m
  have hcollapse :
      (T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
          (T.tensor.map (((derivedSheafHomBifunctor X).obj
            (op (derivedStructureSheaf X))).map m)).app (derivedDual X L) =
        (T.tensor.map m).app (derivedDual X L) ≫
          (T.tensor.map (derivedStructureSheafHomIso X M').inv).app (derivedDual X L) := by
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hunit,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  have hnat : derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
          (derivedStructureSheaf X) M ≫
        ((derivedSheafHomBifunctor X).obj (op L)).map m =
      (T.tensor.map (((derivedSheafHomBifunctor X).obj
            (op (derivedStructureSheaf X))).map m)).app (derivedDual X L) ≫
        derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
          (derivedStructureSheaf X) M' :=
    (derivedSheafHomCompositionConstruction X T
      (derivedInternalHomOfBifunctor X)).natural_target m
  -- The canonical map is spelled out here rather than unfolded by a tactic: the source of
  -- derived composition and the tensor product with the dual agree only at default
  -- transparency, so a goal produced by unfolding is one that no rewriting tactic can match.
  have key : (T.tensor.map m).app (derivedDual X L) ≫
        ((T.tensor.map (derivedStructureSheafHomIso X M').inv).app (derivedDual X L) ≫
          derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
            (derivedStructureSheaf X) M') =
      ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
          derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
            (derivedStructureSheaf X) M) ≫
        ((derivedSheafHomBifunctor X).obj (op L)).map m := by
    rw [Category.assoc, hnat, ← Category.assoc, ← Category.assoc, hcollapse]
  exact key

end AlgebraicGeometry.RingedSite

end

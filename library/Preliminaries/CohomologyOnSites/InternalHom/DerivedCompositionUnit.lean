/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomOfAHomotopyColimit
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
public import Preliminaries.ModulesOnSites.TensorUnit
import Preliminaries.Tags.StacksAttribute

/-! # The unit law for the composition morphism of derived internal Hom

Let `(C, O)` be a ringed site.

**This file carries no `@[stacks]` attribute, and that is deliberate.** Stacks 0A98 asserts
only that the canonical morphism

`RSheafHom(L, M) ⊗^L_O RSheafHom(K, L) ⟶ RSheafHom(K, M)`

exists; Stacks 0A91 asserts only that its chain-level counterpart
`Tot(SheafHom(L, M) ⊗_O SheafHom(K, L)) ⟶ SheafHom(K, M)` exists. Neither tag, and no other
tag of the Stacks Project, asserts that either morphism is unital or associative. The source
itself records the gap: the proof of [Stacks, Tag 0FVB] invokes associativity of the
composition of Stacks 0A8V — the ringed space form of 0A98 — with the words "(insert future
reference here)". The unitality proved below is therefore content *beyond* its neighbouring
tags, not a formalization of any of them, and tagging it would be a false claim of coverage.

## The unit law

The composition morphism of internal Hom complexes, read at the structure sheaf as its source
object and precomposed with the unit section of the tensor factor, is precomposition:

`AlgebraicGeometry.RingedSite.compositionMap_structureSheafUnit` says that for complexes `L`,
`M` and a morphism `g : O[0] ⟶ L`, the composite

`SheafHom(L, M) ⟶ Tot(SheafHom(L, M) ⊗_O O[0]) ⟶ Tot(SheafHom(L, M) ⊗_O SheafHom(O[0], L))
  ⟶ SheafHom(O[0], M)`

— the unit section of the tensor factor, then the section of `SheafHom(O[0], L)` named by `g`,
then the composition morphism of Stacks 0A91 — is `SheafHom(g, M)`. Taking `L = O[0]` and
`g = 𝟙` this is exactly the statement that composing with the identity section is the
identity, in the second (source-side) variable of the composition morphism; it is the **right**
unit law. The left unit law, which would insert the identity section of `SheafHom(M, M)` into
the first tensor factor, is not proved here: see "What this file does not contain".

The first arrow above is an isomorphism — `AlgebraicGeometry.RingedSite.tensorTotalUnitIso`,
the collapse `W ≅ Tot(W ⊗_O O[0])` of the total tensor complex against the structure sheaf in
degree zero, with no sign, since the structure sheaf sits in degree zero and the Koszul sign of
the total complex is carried by the second factor's differential. So the unit law above
determines the composition morphism out of the structure sheaf completely.

Transporting that along the K-injective model comparison of a derived internal Hom datum gives
`AlgebraicGeometry.RingedSite.derivedSheafHomComposition_structureSheafSource`, the unit law
for Stacks 0A98 at a structure-sheaf source, and
`AlgebraicGeometry.RingedSite.isIso_derivedSheafHomComposition_structureSheaf`: the derived
composition morphism `RSheafHom(O, M) ⊗^L_O RSheafHom(O, O) ⟶ RSheafHom(O, M)` is invertible.

## The consequence for Stacks 08JJ

The canonical map of Stacks 08JD, `Φ_L : M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)`, is *defined* as the
composition morphism of Stacks 0A98 at intermediate object the structure sheaf, so the unit law
computes it at `L = O`:
`AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_structureSheaf` is the
invertibility of `Φ_O`, and
`AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_iso_structureSheaf` the
invertibility of `Φ_L` for every `L` isomorphic to the structure sheaf. This is the base case
of the dévissage of
`StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedTensorDualDevissage`, whose
section "What this file does not contain" records that the dévissage establishes invertibility
at no nonzero object precisely because no unitality statement for Stacks 0A98 was available.

## Implementation notes

Neither of the two morphisms of `tensorTotalUnitIso` is a new construction: the unit
`W ⟶ Tot(W ⊗_O O[0])` is the diagonal morphism of Stacks 0A93 at second argument the structure
sheaf, followed by evaluation at the unit section, and the collapse `Tot(W ⊗_O O[0]) ⟶ W` is
the composition morphism of Stacks 0A91 at `K = L = O[0]`, `M = W`, read through
`AlgebraicGeometry.RingedSite.structureSheafHomIso` in both tensor factors and in the target.
So the whole file is an identity between morphisms already in the library, and the degreewise
collapse of a total tensor complex against a complex concentrated in one degree is not needed.

Every statement about sections is made at a *free* total degree, with an equation
`t + r = c` as a hypothesis, rather than at the degree `t + r`. This is what keeps the
computation free of transports: the degree `n + 0` produced by a pure tensor with a degree-zero
section is not syntactically `n`, and with a free degree variable it can be made `n` by
substitution instead. `compositionMap_tensorTotalSectionAt` is
`AlgebraicGeometry.RingedSite.compositionMap_tensorTotalSection` in that form.

## What this file does not contain

**The left unit law is not proved.** It would say that inserting the identity section of
`SheafHom(M, M)` into the *first* tensor factor of the composition morphism is the identity on
`SheafHom(K, M)`. The identity section of `SheafHom(M, M)` is not in the library, and the right
unit law avoids needing it: at `L = O[0]` the section of `SheafHom(O[0], O[0])` playing that
role is the image of the unit section under the isomorphism
`AlgebraicGeometry.RingedSite.structureSheafHomIso`, which the library does have, so the only
identity section used below is one of an internal Hom complex *out of* the structure sheaf. The
left unit law is also not what the consumer of this file needs: the canonical map of
Stacks 08JD is the composition morphism with the structure sheaf as its *intermediate* object,
and the dévissage
of Stacks 08JJ runs over its source object, so the base case is a right unit law.

**The right unit law is proved at a structure-sheaf source only.** The general form would read:
for an arbitrary object `K` of `D(O)`, the canonical unit `O ⟶ RSheafHom(K, K)` inserted into
the second tensor factor of `RSheafHom(K, M) ⊗^L_O RSheafHom(K, K) ⟶ RSheafHom(K, M)` is the
right unit constraint. That is not proved here, and the obstruction is the same missing identity
section: at a general `K` the unit is the class of the identity section of `SheafHom(A, A)` for
a representative `A`, and no such section is in the library. Nothing is lost for the consumer:
the canonical map of Stacks 08JD is derived composition whose *source* object is the object
being dualized and whose *intermediate* object is the structure sheaf, so its base case at
`L = O` is the composition morphism with `O` as both source and intermediate object, which is
the case treated below.

**Associativity is not proved either**, and the Stacks Project does not state it; see the first
paragraph.

**The unit law is not identified with the monoidal right unitor.** The collapse
`tensorTotalStructureSheafCollapse` is not compared with
`DCAG.SheafOfModules.tensorComplexUnitIso`, and so the derived unit law below is not stated
as "composition with the unit is
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso`". Both collapses are
isomorphisms and both are inverse to formation of the pure tensor with `1`, so they agree; but
`tensorComplexUnitIso` is assembled from `CochainComplex.KFlatBifunctor.totalSingleIso` and
`DCAG.SheafOfModules.rowComplexUnitIso` and has no description on local sections, and
supplying one is a separate piece of work. Nothing below needs it: invertibility of the
composition morphism, which is what the dévissage base case consumes, does not.

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A93](https://stacks.math.columbia.edu/tag/0A93)
* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CochainComplex.HomComplex

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-! ## The total tensor product against the structure sheaf in degree zero -/

/-- A section of the structure sheaf complex in a nonzero degree vanishes. -/
lemma structureSheafComplex_section_eq_zero (U : X.C) {r : ℤ} (hr : r ≠ 0)
    (b : ((structureSheafComplex X).X r).val.obj (op U)) : b = 0 := by
  have hz : IsZero ((structureSheafComplex X).X r) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ r hr
  have hval : (0 : ((structureSheafComplex X).X r) ⟶ ((structureSheafComplex X).X r)).val
      = 0 := rfl
  simpa [hval] using congrArg (fun φ : ((structureSheafComplex X).X r) ⟶ _ ↦ φ.val.app (op U) b)
    (hz.eq_of_src (𝟙 ((structureSheafComplex X).X r)) 0)

/-- Evaluating at the unit section undoes the identification of a complex with the internal Hom
complex out of the structure sheaf. -/
lemma applyHomSection_structureSheafHomIso_inv
    (W : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (U : X.C) (n : ℤ)
    (w : (W.X n).val.obj (op U)) :
    applyHomSection X (sheafHomComplex X (structureSheafComplex X) W) U n 0 n (zero_add n)
        (((structureSheafHomIso X W).inv.f n).val.app (op U) w) (structureSheafOne X U) = w :=
  congrArg (fun φ : W ⟶ W ↦ (φ.f n).val.app (op U) w) (structureSheafHomIso X W).inv_hom_id

end AlgebraicGeometry.RingedSite

end

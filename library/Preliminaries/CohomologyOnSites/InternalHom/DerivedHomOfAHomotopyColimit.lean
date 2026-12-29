/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomOfAHomotopyColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom out of a homotopy colimit

Let `(C, O)` be a ringed site, let `(Kₙ, fₙ)` be a system of objects of `D(O)`, let
`K = hocolim Kₙ` and let `E` be an object of `D(O)`.  **Stacks 0A0A** says that when
the `Kₙ` are perfect

`RSheafHom(K, E) = R lim (E ⊗^L_O Kₙ^∨)`,

the right-hand side being the derived limit of the inverse system of tensor products with the
dual perfect complexes.

The source's proof has two halves.  The formal half rewrites the right-hand side as
`R lim RSheafHom(Kₙ, E)` and compares the triangle defining that derived limit with the image
under `RSheafHom(-, E)` of the triangle `⊕ Kₙ → ⊕ Kₙ → K` defining the derived colimit; the
comparison needs `RSheafHom(⊕ Kₙ, E) = ∏ RSheafHom(Kₙ, E)`.  The other half is the rewriting
itself, which is clause 3 of **Stacks 08JJ**: the canonical map
`E ⊗^L_O Kₙ^∨ ⟶ RSheafHom(Kₙ, E)` of Stacks 08JD is an isomorphism when `Kₙ` is perfect.

This file proves the formal half in full and assembles the two, carrying each of the two inputs
it does not prove as an explicit hypothesis.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality_source`: the canonical map
  of Stacks 08JD is contravariantly functorial in the object being dualized.  Stacks 08JD records
  functoriality in the other variable only, which is
  `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality`.

## Implementation notes

The triangulated bookkeeping is carried out once and for all in
`CategoryTheory.Pretriangulated.isDerivedLimit_of_isHomotopyColimit`, for an arbitrary additive
functor `H : Dᵒᵖ ⥤ D'` between pre-triangulated categories which carries distinguished triangles
to distinguished triangles.  Here `H` is `RSheafHom(-, E)`; the triangle hypothesis is Stacks
08JC in its contravariant variable,
`AlgebraicGeometry.RingedSite.exists_distinguished_derivedSheafHom`, and the additivity is
`AlgebraicGeometry.RingedSite.additive_derivedSheafHom_flip_obj`.

The two systems are `AlgebraicGeometry.RingedSite.derivedSheafHomSystem` and
`AlgebraicGeometry.RingedSite.tensorDerivedDualSystem`.

**No existence assumption is carried.** `CategoryTheory.Pretriangulated.IsHomotopyColimit` and
`CategoryTheory.Pretriangulated.IsDerivedLimit` mention `⊕ Kₙ` and `∏` of the system in their very
types, so each takes a `Limits.HasCoproduct` or `Limits.HasProduct` instance argument.  Those are
not hypotheses of the source: a derived category of modules has all direct sums and all products.
Here they are discharged by instance search, from the two unconditional instances of Stacks 07D9
for the derived category of a Grothendieck abelian category,
`DCAG.Injectives.hasCoproducts_derivedCategory` and
`DCAG.Injectives.hasProducts_derivedCategory`, together with the Grothendieck abelianness of
sheaves of modules on a site, `DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck`.  Nothing
new is proved for this; the module
`Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts` is imported for those
instances.  The two systems are `abbrev`s rather than `def`s so that instance search sees that
their values are objects of `D(O)` rather than stopping at an opaque constant.

Perfectness of the `Kₙ` is *not* a hypothesis of the main theorem.  In the source it is used for
exactly one thing, namely to invoke clause 3 of Stacks 08JJ; since that clause is carried here as
the hypothesis `hdual`, assuming perfectness in addition would restrict the statement without
strengthening it.

## What this file does not contain

Neither of the two hypotheses of
`AlgebraicGeometry.RingedSite.isDerivedLimit_tensorDerivedDual_of_isHomotopyColimit` is
discharged here, and no declaration below asserts either of them. Both are discharged
elsewhere: the direct sum comparison by
`AlgebraicGeometry.RingedSite.isIso_derivedSheafHomSigmaComparison` of
`Preliminaries.CohomologyOnSites.InternalHom.DerivedHomCoproducts`, and `hdual` by
being unnecessary at a perfect `Kₙ` —
`AlgebraicGeometry.RingedSite.isDerivedLimit_tensorDerivedDual_of_isPerfect` of
`StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.DualTensorDerivedLimit` uses the
canonical map at perfect objects, where it is invertible.

* **The direct sum comparison.** That the canonical map
  `RSheafHom(⊕ Kₙ, E) ⟶ ∏ RSheafHom(Kₙ, E)` is an isomorphism is the last step of the source's
  proof.  The library has the analogous statement in the *covariant* variable and for a constant
  family only, `AlgebraicGeometry.RingedSite.preservesLimit_derivedSheafHom`, whose complex-level
  input is `AlgebraicGeometry.RingedSite.isIso_homPiComparison`; the contravariant counterpart
  `SheafHom(⊕ Aⱼ, I) ≅ ∏ SheafHom(Aⱼ, I)` is not in the library, so the reduction to complexes
  that `preservesLimit_derivedSheafHom` performs — through
  `Preliminaries.DerivedCategories.DerivedCategory.Coproducts` for the identification of the direct
  sum in `D(O)` with the termwise one, and through
  `AlgebraicGeometry.RingedSite.isLimit_fan_Q_pi` for the product — cannot be run in that
  variable yet.
* **Clause 3 of Stacks 08JJ, in the shape `hdual` takes it:** that the canonical map of
  Stacks 08JD, `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom`, is an isomorphism.
  At a perfect `Kₙ` the clause is in the library —
  `AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect` of
  `Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCompositionPerfect`, made an
  isomorphism as `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso` — but perfectness
  is not a hypothesis here, so `hdual` stays a hypothesis.

## References

* [Stacks Project, Tag 0A0A](https://stacks.math.columbia.edu/tag/0A0A)
* [Stacks Project, Tag 08JC](https://stacks.math.columbia.edu/tag/08JC)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 090Z](https://stacks.math.columbia.edu/tag/090Z)
* [Stacks Project, Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
* [Stacks Project, Tag 07D9](https://stacks.math.columbia.edu/tag/07D9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
    u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  (T : DCAG.SheafOfModules.DerivedTensorProduct X)

/-- **The canonical map `M ⊗^L_O L^∨ ⟶ RSheafHom(L, M)` of Stacks 08JD is contravariantly
functorial in `L`.**  A morphism `f : L' ⟶ L` acts on the duals by `RSheafHom(f, O)` and on the
internal Homs by `RSheafHom(f, M)`, and the canonical map intertwines the two.

This is the contravariant naturality of the composition morphism of Stacks 0A98 in its source
object, together with the naturality in the dualized object of the identification of `M` with
`RSheafHom(O, M)` — which here is trivial, the identification not depending on `L`, so what is
used is the naturality of the natural transformation `M ⊗^L_O - ⟶ RSheafHom(O, M) ⊗^L_O -`.

The two sides are spelled out rather than produced by unfolding the canonical map, for the reason
recorded with `AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom_naturality`: the source of
derived composition and the tensor product with the dual agree only at default transparency. -/
theorem derivedTensorDualToSheafHom_naturality_source
    {L L' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (f : L' ⟶ L)
    (M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    (T.tensor.obj M).map
          (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)) ≫
        derivedTensorDualToSheafHom X T L' M =
      derivedTensorDualToSheafHom X T L M ≫ ((derivedSheafHomBifunctor X).map f.op).app M := by
  have hnat : derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
          (derivedStructureSheaf X) M ≫ ((derivedSheafHomBifunctor X).map f.op).app M =
      (T.tensor.obj (((derivedSheafHomBifunctor X).obj
            (op (derivedStructureSheaf X))).obj M)).map
          (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)) ≫
        derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L'
          (derivedStructureSheaf X) M :=
    (derivedSheafHomCompositionConstruction X T (derivedInternalHomOfBifunctor X)).natural_source f
  have hsq : (T.tensor.obj M).map
          (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)) ≫
        (T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L') =
      (T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
        (T.tensor.obj (((derivedSheafHomBifunctor X).obj
            (op (derivedStructureSheaf X))).obj M)).map
          (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)) :=
    (T.tensor.map (derivedStructureSheafHomIso X M).inv).naturality _
  have key : (T.tensor.obj M).map
          (((derivedSheafHomBifunctor X).map f.op).app (derivedStructureSheaf X)) ≫
        ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L') ≫
          derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L'
            (derivedStructureSheaf X) M) =
      ((T.tensor.map (derivedStructureSheafHomIso X M).inv).app (derivedDual X L) ≫
          derivedSheafHomComposition X T (derivedInternalHomOfBifunctor X) L
            (derivedStructureSheaf X) M) ≫
        ((derivedSheafHomBifunctor X).map f.op).app M := by
    rw [Category.assoc, hnat, ← Category.assoc, ← Category.assoc, hsq]
  exact key

end AlgebraicGeometry.RingedSite

end

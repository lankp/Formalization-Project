/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/CupProductAndDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.LeftComparisonAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorPullCompatibility
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.NaiveCupProduct
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
import Preliminaries.Tags.StacksAttribute

/-!
# The naive cup product and the relative cup product on a ringed space

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces and let `𝒦^•` and `ℳ^•` be
complexes of `𝒪_X`-modules.  **Stacks 0FP3** asserts that the diagram

```
f_*𝒦^• ⊗^L_{𝒪_Y} f_*ℳ^• ─────→ Rf_*𝒦^• ⊗^L_{𝒪_Y} Rf_*ℳ^•
          │                                │
          ↓                                ↓
Tot(f_*𝒦^• ⊗_{𝒪_Y} f_*ℳ^•)        Rf_*(𝒦^• ⊗^L_{𝒪_X} ℳ^•)
          │                                │
          ↓                                ↓
f_*Tot(𝒦^• ⊗_{𝒪_X} ℳ^•) ─────→ Rf_*Tot(𝒦^• ⊗_{𝒪_X} ℳ^•)
```

commutes in `D(𝒪_Y)`.  Its two horizontal edges and its top right edge are the comparison
`f_* ⟶ Rf_*` of degreewise pushforward with the derived pushforward; the top left and bottom
right edges are the canonical map from the derived tensor product to the ordinary total tensor
complex of Stacks 06YU; the middle left edge is the naive cup product and the middle right edge
is the relative cup product of Stacks 0B68.

## Main definitions

* `DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces.pushforwardComparisonQ`: the
  comparison `Q(f_*𝒦^•) ⟶ Rf_*(Q𝒦^•)` of degreewise pushforward with the derived pushforward,
  read between the images of the localization functor `Q`.

## Main results

* `derivedCounit_pushforwardComparisonQ`, in this namespace: **Stacks 0FP1** read at `Q`, which
  is the form the proof consumes.

## The argument

The proof is the source's.  Both composites are maps into `Rf_*Tot(𝒦^• ⊗_{𝒪_X} ℳ^•)`, so they
are compared through their adjoint transposes along `Lf^*` for the adjunction of Stacks 079W.
Transposing replaces the two bottom edges by the counit `Lf^*Rf_* ⟶ id`, and Stacks 0FP1
rewrites each occurrence of `Lf^*f_* ⟶ Lf^*Rf_* ⟶ id` as `Lf^*f_* ⟶ f^*f_* ⟶ id`.  The
anticlockwise composite then becomes the naive cup product read through the square that
identifies it, by naturality of the comparison `Lf^* ⟶ f^*`; the clockwise one becomes the
comparison of Stacks 079U, moved past the comparison `f_* ⟶ Rf_*` by its own naturality,
followed by the counit in each tensor factor.  What remains between the two is Stacks 0FP0 at
the pair `(f_*𝒦^•, f_*ℳ^•)`, together with the naturality of the canonical map to the ordinary
total tensor complex.

## Implementation notes

*The abstract layer is the uncurried one.*  The two arrow-algebra lemmas below —
`counit_comp_of_counit_fac` and `adjunctionBitensorMap_hexagon` — are the counterparts, for
bifunctors written on a product category `C × C ⥤ C` and morphisms paired with `×ₘ`, of
`DCAG.Cohomology.CupProductAndDerivedPushforward.counit_comp_of_counit_fac` and
`hexagon_of_transposes`, which are stated for curried bifunctors `𝒟 ⥤ 𝒟 ⥤ 𝒟`.  The uncurried
form is the one this tree's relative cup product is phrased in — `adjunctionBitensorMap` of
`StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.RelativeCupProduct`, and likewise
the abstract sections of the associativity, commutativity and composition files — so the
hexagon is stated over `adjunctionBitensorMap` itself and its comparison is a genuine morphism
of bifunctors, whose naturality the proof uses rather than carrying it as a hypothesis.

*The diagram is stated at complexes, not at objects of the derived category.*  Three of its six
vertices — the two total tensor complexes and the degreewise pushforward — are complexes, and
the two horizontal edges exist only for a complex, so the statement quantifies over complexes
`𝒦^•`, `ℳ^•` of `𝒪_X`-modules and reads the derived tensor products at their images under `Q`,
which is what the source does.

*No hypothesis beyond the source's data.*  No boundedness, flatness or quasi-coherence
hypothesis enters, and the four sheafification binders are the ones the derived tensor product
of Stacks 06YU is stated under; both are `Prop`s inhabited for every ringed space, as recorded
in the implementation notes of
`StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.RelativeCupProduct`.

## References

* [Stacks Project, Tag 0FP3](https://stacks.math.columbia.edu/tag/0FP3)
* [Stacks Project, Tag 0FP0](https://stacks.math.columbia.edu/tag/0FP0)
* [Stacks Project, Tag 0FP1](https://stacks.math.columbia.edu/tag/0FP1)
* [Stacks Project, Tag 0B68](https://stacks.math.columbia.edu/tag/0B68)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedPullbackTensor
open DCAG.Cohomology.NaiveCupProductOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.SheafOfModules.Tensor
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces

/-! ## Diagram bookkeeping

Both proofs below are instances of two statements about an adjunction and two bifunctors on
product categories, proved here once in abstract categories.  Stating them abstractly is what
lets the existing inputs be supplied up to definitional equality: this development spells the
category of modules on a ringed space both as
`SheafOfModules (structureSheafRing X)` and as
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X`, and a rewrite cannot cross
between the two. -/

section Bookkeeping

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- A comparison `η : b ⟶ R W` whose transpose factors as `p ≫ q`, composed with a map `R c₂`
on the right, transposes to `p ≫ e` followed by `r`, provided `q ≫ c₂ = e ≫ r`. -/
lemma counit_comp_of_counit_fac (adj : L ⊣ R) {a b : C} {W Z P E : D}
    (c₁ : a ⟶ b) (η : b ⟶ R.obj W) (c₂ : W ⟶ Z) (p : L.obj b ⟶ P) (q : P ⟶ W)
    (e : P ⟶ E) (r : E ⟶ Z)
    (h : L.map η ≫ adj.counit.app W = p ≫ q) (k : q ≫ c₂ = e ≫ r) :
    L.map (c₁ ≫ η ≫ R.map c₂) ≫ adj.counit.app Z = (L.map c₁ ≫ p ≫ e) ≫ r := by
  have hc : L.map (R.map c₂) ≫ adj.counit.app Z = adj.counit.app W ≫ c₂ :=
    adj.counit.naturality c₂
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hc,
    ← Category.assoc (L.map η), h, Category.assoc, Category.assoc, k]
  simp only [Category.assoc]

end Bookkeeping

/-! ## The comparison `f_* ⟶ Rf_*` at the localization functor -/

universe u

attribute [local instance] HasDerivedCategory.standard

-- The two spellings of the category of `𝒪_X`-modules used below —
-- `SheafOfModules (structureSheafRing X)` and
-- `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X`, which is
-- `SheafOfModules (Tensor.ringSheaf X.sheaf)` — have to be definitionally equal at the
-- `implicit` transparency level, which is what `simp` and `dsimp` type-check their rewrites
-- at.  `structureSheafRing` is `@[instance_reducible]`, so it unfolds there already, and its
-- reduct is `⟨X.presheaf ⋙ forget₂ CommRingCat RingCat, _⟩`; the canonical
-- `DCAG.SheafOfModules.Tensor.ringSheaf` is a plain `def`, so it has to be opened by hand
-- before `AlgebraicGeometry.SheafedSpace.sheaf` and `TopCat.Sheaf` can carry its first
-- component to the same `X.presheaf ⋙ forget₂ CommRingCat RingCat`.  Its second component is
-- a `Presheaf.IsSheaf` proof, so `sheafCompose` is listed only for the ringed-space
-- identifications the file makes elsewhere.
attribute [local implicit_reducible] TopCat.Sheaf DCAG.KFlat.modulePullback
  DCAG.KFlat.modulePushforward CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **The comparison `Q(f_*𝒦^•) ⟶ Rf_*(Q𝒦^•)`** of degreewise pushforward with the derived
pushforward, from the image in `D(𝒪_Y)` of the degreewise pushforward of a complex of
`𝒪_X`-modules to the derived pushforward of its image in `D(𝒪_X)`.  It is the canonical
comparison of the derived functor with the two identifications between `Q` and `Qh ∘ quotient`
inserted at either end. -/
def pushforwardComparisonQ
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    DerivedCategory.Q.obj ((pushforwardComplex f).obj K) ⟶
      (derivedPushforward f).obj (DerivedCategory.Q.obj K) :=
  (DerivedCategory.quotientCompQhIso
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)).inv.app
        ((pushforwardComplex f).obj K) ≫
    ((derivedPushforwardUnit f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
      (derivedPushforward f).map ((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app K))

/-! ## Stacks 0FP1 at the localization functor -/

/-- **Stacks 0FP1 read at the localization functor `Q`.**  For a complex `N` of `𝒪_X`-modules
the square whose upper edge is `Lf^*` of the comparison `f_* ⟶ Rf_*`, whose lower edge is the
counit of `Lf^* ⊣ Rf_*`, whose left edge is the comparison `Lf^* ⟶ f^*` and whose right edge
is the ordinary counit `f^*f_* ⟶ id` commutes in `D(𝒪_X)`. -/
theorem derivedCounit_pushforwardComparisonQ
    (N : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    (derivedPullback f).map (pushforwardComparisonQ f N) ≫
        (derivedAdjunction f).counit.app (DerivedCategory.Q.obj N) =
      (derivedPullbackNatTrans f).app ((pushforwardComplex f).obj N) ≫
        DerivedCategory.Q.map ((complexAdjunction f).counit.app N) := by
  have key := counit_comp_of_counit_fac (derivedAdjunction f)
    ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).inv.app
      ((pushforwardComplex f).obj N))
    ((derivedPushforwardUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj N))
    ((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app N)
    ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj ((pushforwardComplex f).obj N)))
    (DerivedCategory.Qh.map ((homotopyPullbackPushforwardAdjunction f).counit.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj N)))
    ((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
      ((pullbackComplex f).obj ((pushforwardComplex f).obj N)))
    (DerivedCategory.Q.map ((complexAdjunction f).counit.app N))
    (derivedAdjunction_counit_fac f _)
    (DerivedCategory.quotientCompQhIso_hom_naturality ((complexAdjunction f).counit.app N))
  have hnat : (derivedPullbackNatTrans f).app ((pushforwardComplex f).obj N) =
      (derivedPullback f).map ((DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} (structureSheafRing Y))).inv.app
        ((pushforwardComplex f).obj N)) ≫
        (derivedPullbackComparison f).app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
            ((pushforwardComplex f).obj N)) ≫
          (DerivedCategory.quotientCompQhIso
            (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
              ((pullbackComplex f).obj ((pushforwardComplex f).obj N)) := by
    have hid : DerivedCategory.Qh.map
            (((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
              (ComplexShape.up ℤ)).hom.app ((pushforwardComplex f).obj N)) ≫
          (DerivedCategory.quotientCompQhIso
            (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
              ((pullbackComplex f).obj ((pushforwardComplex f).obj N)) =
        (DerivedCategory.quotientCompQhIso
          (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
            ((pullbackComplex f).obj ((pushforwardComplex f).obj N)) := by
      have h : DerivedCategory.Qh.map
          (((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((pushforwardComplex f).obj N)) = 𝟙 _ :=
        DerivedCategory.Qh.map_id _
      rw [h]
      exact Category.id_comp _
    dsimp only [derivedPullbackNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    rw [hid]
  refine key.trans ?_
  rw [hnat]

end DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces

end

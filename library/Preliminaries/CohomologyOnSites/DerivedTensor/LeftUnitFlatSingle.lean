/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/LeftUnitFlatSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestrictionNaturality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatSingleTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.IdealActionVanishing
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraiding
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorUnitors
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The left unit constraint against the flat-single identification

Let `(C, 𝒪)` be a ringed site and `T` a derived tensor product on it.  The left unit constraint
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso` is *defined* as the
commutativity constraint followed by the unit constraint on the right, and so passes through a
chosen K-flat model of the right factor.  The structure sheaf is flat, so `𝒪[0]` is K-flat and
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.flatSingleTensorIso` identifies
`𝒪[0] ⊗^L_𝒪 -` with the derived functor of `𝒪 ⊗_𝒪 -` directly, with no model; composing that
with the derived functor of the sheaf-level left unitor gives a second isomorphism
`𝒪[0] ⊗^L_𝒪 A ≅ A`.  This file makes both available as natural transformations and **proves
that they agree**.

## Main definitions

* `leftUnitTrans`: **the left unit constraint as a natural transformation** `𝒪[0] ⊗^L_𝒪 - ⟶ id`,
  the commutativity constraint at the unit followed by the unit constraint on the right.

## Main results

* `leftUnitTrans_app`: the transformation's value at an object is `leftUnitIso` there, so the
  objectwise constraint is recovered from it.  This is where the chosen K-flat models disappear:
  it is `braidingIso_hom_eq` and `rightUnitIso_hom_eq` composed.
* `leftUnitTrans_app_Q`: **at the class of a K-flat complex the left unit constraint is the
  K-flat comparison followed by the Koszul flip and the unit law of total complexes**, with no
  model and with the two comparisons of the exchanged pair cancelled against each other.
* `DCAG.DerivedTensor.RingedSite.tensorComplexFlipIso_totalSingleIso` and
  `DCAG.DerivedTensor.RingedSite.tensorComplexFlipIso_tensorComplexUnitIso`: **the Koszul flip
  exchanges the single-row collapse of total complexes with the single-column one**, which is
  the whole content of the agreement.

## Implementation notes

**How the agreement is proved.**  Both transformations are natural, `D(𝒪)` is a localization of
the complexes of `𝒪`-modules, and both are computed on the class of a complex:

* the left side by `leftUnitTrans_app_Q` — for a K-flat `L` it is `comparison 𝒪[0] L` followed
  by `Q` of `tensorComplexFlipIso 𝒪[0] L ≫ tensorComplexUnitIso L`;
* the right side by `flatSingleLeftUnitTrans_app_Q` — for *any* `L` it is `comparisonLeft 𝒪[0]
  L` followed by `Q` of `mapBifunctorSingleLeftNatIso 𝒪 |>.app L ≫ (degreewise
  unitSheafTensorNatIso) ≫ mapHomologicalComplexIdIso`.

The second of those is pure localization plumbing: `flatSingleTensorIso_hom_app_Q` and
`flatSingleLifting_hom_app_eq` for the first factor, and
`DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso_hom_app_Q` and
`DCAG.DerivedGlueing.mapDerivedCategoryIdIso_hom_app_Q` for the other two — both of those
isomorphisms are lifted along `DerivedCategory.Q` rather than along `Qh`, so
`CategoryTheory.Localization.liftNatTrans_app` applies to each directly — after which the two
adjacent pairs of `CategoryTheory.Functor.mapDerivedCategoryFactors` cancel.  Two syntactic
obstructions in that computation are removed here, each by `rfl`:
`flatSingleLifting_hom_app_eq` separates the three factors of the lifting datum's component,
and `lifting_iso_eq_mapDerivedCategoryFactors` identifies the lifting isomorphism that
`liftNatTrans_app` produces with `CategoryTheory.Functor.mapDerivedCategoryFactors`, the two
being the same isomorphism but not syntactically so.

Those two lemmas and `flatSingleLeftUnitTrans_eq` carry the flat unit's two
`CategoryTheory.Limits.PreservesFiniteLimits`/`CategoryTheory.Limits.PreservesFiniteColimits`
instances as binders of the section they live in, not as `letI` in their statements.  A `letI`
in a statement makes the statement a `let`-expression, and then the instance exists only inside
it: the equation cannot be stated — let alone rewritten with — in any ambient context, because
the instance that elaborates `CategoryTheory.Functor.mapDerivedCategoryFactors` on the
right-hand side is not in scope there.  Section binders are sound because both classes are
`Prop`-valued, so a binder is definitionally the specific instance
`preservesFiniteLimits_sheafTensorObj` that the type of `flatSingleLifting` bakes in, and all
three lemmas still hold by `rfl`.  `flatSingleLeftUnitTrans` keeps its own `letI` on purpose, so
that `LeftUnitFlatSingleAgree` carries no instance hypothesis; `leftUnitFlatSingleAgree`
discharges the binders by `letI` and proof irrelevance matches them to it.

Granted those two descriptions, `comparisonLeft 𝒪[0] L = comparison 𝒪[0] L` for K-flat `L` by
`comparisonLeft_eq_comparison`, so the agreement at a K-flat `L` is exactly the total-complex
identity `tensorComplexFlipIso_tensorComplexUnitIso`, and the passage from K-flat `L` to an
arbitrary object of `D(𝒪)` is the naturality of both transformations along
`AlgebraicGeometry.RingedSite.kFlatModelIso`, as in `rightUnitIso_hom_eq`.

**The total-complex identity.**  It is unit-free once the common degreewise unit law is
cancelled from both sides: it says that the Koszul flip exchanges the single-row collapse
`CochainComplex.KFlatBifunctor.totalSingleIso` with the single-column collapse
`HomologicalComplex.mapBifunctorSingleLeftIso`, which is
`tensorComplexFlipIso_totalSingleIso`.  Its proof is the naturality of the tensor braiding.
The degreewise description of `totalSingleIso` that it needs is
`CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f`, with its single-column mirror
`HomologicalComplex.singleLeftι_singleLeftXIso_hom`.  Writing both sides at the summand of
bidegree `(0, n)`, the only one that does not vanish by
`HomologicalComplex.isZero_obj_obj_single_obj_X_left`, the identity becomes

`(β.hom.app (𝒪[0]_0)).app L^n ≫ (𝒪 ⊗ -)(L^n).map σ.hom =
  (β.map σ.hom).app L^n ≫ (β.hom.app 𝒪).app L^n`,

for `β` the tensor braiding `DCAG.SheafOfModules.Tensor.sheafTensorBraiding` and `σ` the
identification `HomologicalComplex.singleObjXSelf` of the degree-zero term of `𝒪[0]` with `𝒪`:
the two legs of `β`'s naturality square at `σ.hom`.  Nothing else is left — the Koszul sign does
not appear, since `ComplexShape.σ` of the shape `ComplexShape.up ℤ` is `(p * q).negOnePow` and
both summands touched here have an index equal to zero, and the common degreewise unit law
`DCAG.SheafOfModules.sheafTensorUnitNatIso` cancels because
`DCAG.SheafOfModules.unitSheafTensorNatIso` is *defined* as the braiding followed by it.

**Two spellings, and how each is crossed.**  `DCAG.SheafOfModules.Tensor.tensorComplex` is
`CategoryTheory.Functor.map₂HomologicalComplex` while the collapses are stated for
`HomologicalComplex.mapBifunctor`; a `rfl` bridge splitting `tensorComplexFlipIso` *at a
component* (`.hom.f m`) is rejected on those two spellings, but splitting the whole composite's
degree-`j` component at once is accepted, which is what `tensorComplexFlipIso_totalSingleIso`
does.  Separately, `HomologicalComplex.singleLeftι` is stated for `(CochainComplex.singleFunctor
_ 0).obj 𝒪` and `unitComplex` for `(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 𝒪`;
these are definitionally equal at default transparency but *not* at reducible transparency, so
`exact` bridges them and `rw` and `simp only` do not — the step through
`singleLeftι_singleLeftXIso_hom` is therefore whiskered with `CategoryTheory.eq_whisker` as a
term instead of rewritten.  The same choice is forced three more times, at each associativity
step where a composite's source is spelled one way on the left and the other on the right: a
`calc` block cannot be used there at all, because the two `Quiver.Hom` types are not
syntactically equal and `Trans Eq Eq` is not found.

**The sheaf-level left unitor.**  The sheaf-level left unit law used here is the existing
`DCAG.SheafOfModules.unitSheafTensorNatIso`, which is *defined* as the tensor braiding
followed by the right unit law.  That it is the honest left unitor — the one with a description
on local sections — is
`SheafOfModules.sheafTensorBraiding_comp_tensorSheafUnitRightIso`, the braided coherence law
`β ≫ ρ = λ` for the re-seated monoidal structure.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedTensor.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [hTensorAdditive : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-! ## The Koszul flip exchanges the two collapses -/

/-- **The Koszul flip exchanges the single-row collapse with the single-column collapse.**  Both
sides are maps out of `Tot(𝒪[0] ⊗_𝒪 L)`, so both are determined by their restriction to each
summand, and all summands of bidegree `(i, j)` with `i ≠ 0` vanish by
`HomologicalComplex.isZero_obj_obj_single_obj_X_left`.  At the summand of bidegree `(0, n)` the
left side is the braiding at the degree-zero term of `𝒪[0]` followed by the comparison
`CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f`, and the right side is
`HomologicalComplex.singleLeftι_singleLeftXIso_hom` followed by the braiding at `𝒪`: the two
legs of the naturality square of the tensor braiding at
`HomologicalComplex.singleObjXSelf`.  No Koszul sign appears, since `ComplexShape.σ` of
`ComplexShape.up ℤ` is `(p * q).negOnePow` and both summands touched carry an index `0`. -/
lemma tensorComplexFlipIso_totalSingleIso (L : CochainComplex (Modules X.O) ℤ) :
    (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
        (CochainComplex.KFlatBifunctor.totalSingleIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom =
      (HomologicalComplex.mapBifunctorSingleLeftNatIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.app L ≫
        ((NatIso.mapHomologicalComplex
            ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).app
              (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
            (ComplexShape.up ℤ)).app L).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = n := by simpa using hij
    -- `DCAG.SheafOfModules.Tensor.tensorComplexFlipIso` is built from `map₂HomologicalComplex`
    -- and the collapses from `mapBifunctor`; the two spellings are separated once here, at the
    -- level of the degree-`j` component of the whole composite, rather than once per factor.
    have hdecomp : ((DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
          (CochainComplex.KFlatBifunctor.totalSingleIso
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom).f j =
        ((HomologicalComplex.mapBifunctorNatIso (unitComplex X) L (ComplexShape.up ℤ)
              (DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O)).hom.f j ≫
            (HomologicalComplex.mapBifunctorFlipIso L (unitComplex X)
              (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
              (ComplexShape.up ℤ)).hom.f j) ≫
          (CochainComplex.KFlatBifunctor.totalSingleIso
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.f j := rfl
    have hright : (((HomologicalComplex.mapBifunctorSingleLeftNatIso
              (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
              (_root_.SheafOfModules.unit
                (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.app L) ≫
            ((NatIso.mapHomologicalComplex
              ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).app
                (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
              (ComplexShape.up ℤ)).app L).hom).f j =
        (HomologicalComplex.singleLeftXIso (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L j).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).app (L.X j) := rfl
    -- `singleLeftι` is stated for `(CochainComplex.singleFunctor _ 0).obj 𝒪` and `unitComplex`
    -- for `(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj 𝒪`; those are equal at
    -- default transparency but not at reducible, so the step is whiskered as a term rather
    -- than rewritten.
    have hRval : HomologicalComplex.ιMapBifunctor (unitComplex X) L
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
            (ComplexShape.up ℤ) 0 j j hij ≫
          (HomologicalComplex.singleLeftXIso (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
              (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L j).hom ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app
              (_root_.SheafOfModules.unit
                (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).app (L.X j) =
        ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app ((unitComplex X).X 0)).app
          (L.X j) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj (L.X j)).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom := by
      rw [← Category.assoc]
      exact (HomologicalComplex.singleLeftι_singleLeftXIso_hom
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L j =≫
          ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).app (L.X j)).trans
        (NatTrans.congr_app ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.naturality
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom) (L.X j))
    rw [hdecomp, hright, Category.assoc,
      HomologicalComplex.ι_mapBifunctorNatIso_hom_assoc,
      HomologicalComplex.ι_mapBifunctorFlipIso_hom_assoc,
      show (ComplexShape.up ℤ).σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) j 0 = 1 by simp,
      one_smul, CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f]
    exact hRval.symm
  · exact (HomologicalComplex.isZero_obj_obj_single_obj_X_left
      (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L i j hi).eq_of_src
        _ _

/-- **The total-complex identity behind `LeftUnitFlatSingleAgree`:** the Koszul flip followed by
the unit law of total complexes is the single-column collapse followed by the degreewise
sheaf-level left unit law.  The degreewise right unit law is common to both sides — the left
unit law `DCAG.SheafOfModules.unitSheafTensorNatIso` is *defined* as the braiding followed by
it — so this is `tensorComplexFlipIso_totalSingleIso` whiskered with
`DCAG.SheafOfModules.rowComplexUnitIso`.

The three associativity steps are supplied as terms rather than rewritten: the source of the
left side is spelled with `DCAG.SheafOfModules.Tensor.tensorComplex` and that of the right
side with `CategoryTheory.Functor.map₂HomologicalComplex`, so the two `Quiver.Hom` types are
equal only up to unfolding and a `calc` block cannot find its `Trans` instance. -/
lemma tensorComplexFlipIso_tensorComplexUnitIso (L : CochainComplex (Modules X.O) ℤ) :
    (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
        (DCAG.SheafOfModules.tensorComplexUnitIso X.O L).hom =
      (HomologicalComplex.mapBifunctorSingleLeftNatIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.app L ≫
        ((NatIso.mapHomologicalComplex (DCAG.SheafOfModules.unitSheafTensorNatIso (Y := X))
            (ComplexShape.up ℤ)).app L).hom ≫
          ((Functor.mapHomologicalComplexIdIso (Modules X.O) (ComplexShape.up ℤ)).app L).hom := by
  refine (Category.assoc _ _ _).symm.trans
    ((tensorComplexFlipIso_totalSingleIso X L =≫
      (DCAG.SheafOfModules.rowComplexUnitIso X.O L).hom).trans ?_)
  exact Category.assoc _ _ _

namespace DerivedTensorProduct

variable (T : DerivedTensorProduct X.O)

/-- **The left unit constraint of a derived tensor product as a natural transformation**
`𝒪[0] ⊗^L_𝒪 - ⟶ id`: the commutativity constraint at the unit followed by the unit constraint
on the right, both of which are natural. -/
def leftUnitTrans : T.tensor.obj (unitObject X) ⟶ 𝟭 (DerivedModules X.O) :=
  (braidingTrans X T).app (unitObject X) ≫ rightUnitTrans X T

/-- **The left unit constraint is the transformation `leftUnitTrans` at that object.**  Both
factors are their own transformations there, by `braidingIso_hom_eq` and
`rightUnitIso_hom_eq`, and `leftUnitIso` is their composite by definition. -/
lemma leftUnitTrans_app (A : DerivedModules X.O) :
    (leftUnitTrans X T).app A = (T.leftUnitIso X A).hom := by
  rw [leftUnitTrans, NatTrans.comp_app, ← braidingIso_hom_eq, ← rightUnitIso_hom_eq]
  rfl

/-- **At the class of a K-flat complex the left unit constraint is model-free**: it is the
K-flat comparison of `(𝒪[0], L)` followed by the Koszul flip of total complexes and the unit
law of total complexes.  The comparison of the exchanged pair that the commutativity constraint
ends with is cancelled by the one the unit constraint on the right begins with, those two being
equal by `comparisonRight_eq_comparison`. -/
lemma leftUnitTrans_app_Q (L : CochainComplex (Modules X.O) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) :
    (leftUnitTrans X T).app (DerivedCategory.Q.obj L) =
      (T.comparison (unitComplex X) L
          (DCAG.SheafOfModules.isKFlat_single_unit X.O) hL).hom ≫
        DerivedCategory.Q.map
          ((DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
            (DCAG.SheafOfModules.tensorComplexUnitIso X.O L).hom) := by
  have hb : ((braidingTrans X T).app (unitObject X)).app (DerivedCategory.Q.obj L) =
      (T.comparison (unitComplex X) L
          (DCAG.SheafOfModules.isKFlat_single_unit X.O) hL).hom ≫
        DerivedCategory.Q.map
            (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
          (T.comparison L (unitComplex X) hL
            (DCAG.SheafOfModules.isKFlat_single_unit X.O)).inv :=
    braidingTrans_app_app X T (unitComplex X) L
      (DCAG.SheafOfModules.isKFlat_single_unit X.O) hL
  rw [leftUnitTrans, NatTrans.comp_app, hb, rightUnitTrans_app_Q,
    T.comparisonRight_eq_comparison L (unitComplex X) hL
      (DCAG.SheafOfModules.isKFlat_single_unit X.O),
    DerivedCategory.Q.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end DerivedTensorProduct

end DCAG.DerivedTensor.RingedSite

end

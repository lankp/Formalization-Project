/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsPhi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.EilenbergWatts
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Equalizers
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Indization.ParallelPair
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Linear
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# Eilenberg-Watts runs on the functor of the affine case of Tag 0EX3 (b)

The proof of [Stacks, Tag 0EX3] (b) reduces to `Y' = Spec R'` and there considers the
endofunctor of `R'`-modules

> `Φ(M) = H^d(X', F' ⊗_{𝒪_{X'}} (f')^* M~)`

asserts that it is right exact and commutes with direct sums, and concludes by Eilenberg-Watts
that it is tensoring with `Φ(R') = H^d(X', F')`. The source constructs **no global sheaf map**
for (b): the reduction to an affine base is what makes the statement an `R'`-module statement,
and the affine case therefore needs neither an open-restriction comparison nor a canonical map
on sheaves.

This file assembles `Φ` and runs `DCAG.EilenbergWatts.iso` on it. `Φ` factors as

> `T ⋙ H^d(X', -) ⋙ restrictScalars`

where `T : ModuleCat R' ⥤ QCoh(X')` is the geometric factor `M ↦ F' ⊗ (f')^* M~` and the tail
is `DCAG.AlgebraicGeometry.TopDegreeBaseChange.qcohCohomology` followed by restriction of
scalars along `R' ⟶ Γ(X', ⊤)`. **The geometric factor is taken as an argument, together with
the four properties Eilenberg-Watts needs of it.** What is proved here is that those four
properties of `T` plus the four properties of the cohomological tail — the two in
`SchemeTheory.LimitsOfSchemes.CohomologyLinear` and the two in
`SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses` — give the four
properties of `Φ`, and hence the Eilenberg-Watts isomorphism.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeFunctor`: `Φ`, as an endofunctor
  of `ModuleCat R'`, built from a geometric factor `T`.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.linear_restrictScalars`: restriction of scalars
  along an algebra map is linear over the base ring. This is the tail of `Φ`.
* `additive_affineTopDegreeFunctor`, `linear_affineTopDegreeFunctor`,
  `preservesColimitsOfShape_discrete_affineTopDegreeFunctor` and
  `preservesFiniteColimits_affineTopDegreeFunctor`: the four hypotheses of
  `DCAG.EilenbergWatts.iso`, for `Φ`.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeFunctorIso`: **Eilenberg-Watts
  for `Φ`.** `Φ` is tensoring with the `R'`-module `Φ(R')`. This is the conclusion the affine
  case of [Stacks, Tag 0EX3] (b) rests on.

## Implementation notes

*What is not here, stated precisely.* The geometric factor `T` is not constructed. Its
underlying formula is `tilde.functor ⋙ Scheme.Modules.pullback f' ⋙ tensorLeftFunctor F'`,
whose values are quasi-coherent by `AlgebraicGeometry.tilde`'s own instance,
`AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent` and
`AlgebraicGeometry.tensorSheaf_isQuasicoherent`, so the lift through
`CategoryTheory.ObjectProperty.lift` is available; and its additivity, right exactness and
preservation of direct sums are available from the three factors, `tilde` being a left adjoint
(`AlgebraicGeometry.tilde.adjunction`), `Scheme.Modules.pullback` likewise, and
`DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits` giving the tensor factor.
Its **`R'`-linearity** comes in three named pieces: `Functor.Linear R`
for `AlgebraicGeometry.tilde.functor` is
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.linear_tildeFunctor`, and the pullback
and tensor halves are `over_pullback_linear` and `tensorLeft_linear` in
`SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic`.

*Two spellings of the ring of global functions.* `moduleGlobalSections` is valued in
`ModuleCat Γ(X, ⊤)`, the `CommRingCat` spelling, while `AlgebraicGeometry.baseRingToSections`
returns a map into the `RingCat` spelling `X.ringCatSheaf.obj.obj (op ⊤)`. The two carriers are
definitionally equal and instance search does not cross between them, so the algebra structure
is named once at the `Γ` spelling — which is what
`DCAG.Cohomology.AffineBase.baseSectionsAlgebra` already does — and the restriction of
scalars is taken along `algebraMap` rather than along `baseRingToSections` directly.

*Declared types for the composites.* Three of the four hypotheses assemble by instance search
only after both factors of `qcohCohomology` are named with a declared type through
`X.Modules`: the inclusion of the quasi-coherent modules reaches the middle category as
`SheafOfModules X.ringCatSheaf` and the cohomology functor reaches it as `X.Modules`, and the
composite instances do not fire across that gap. This is the documented transparency cure and
no transparency option is set.

*Two Eilenberg-Watts theorems in the library, and this file names both.*
`DCAG.EilenbergWatts.iso`
(`SchemeTheory.LimitsOfSchemes.EilenbergWatts`) gives the natural
isomorphism `tensorLeft (F R) ≅ F` for one functor. `ModuleCat.tensorFunctorEquivalence`,
which carries [Stacks, Tag 0GNV], gives
the *equivalence* between modules over `A ⊗_R B` and the functors themselves, which is strictly
more: it is natural in the functor as well. Their hypotheses coincide --
`ModuleCat.IsLinearRightExactAndPreservesDirectSums R A B` unfolds to `F.Linear R`,
`PreservesFiniteColimits F` and `∀ J, PreservesColimitsOfShape (Discrete J) F` -- so anything
that feeds one feeds the other, and the two overlap. That is recorded here as a theorem rather
than as a comment so that the overlap is machine-checkable.

*No `@[stacks]` attribute.* `Φ` is an object inside the proof of [Stacks, Tag 0EX3] (b), not a
conclusion of the tag, and the Eilenberg-Watts step is the one the source leaves to the reader
and that `SchemeTheory.LimitsOfSchemes.EilenbergWatts` already
carries. The Tag 0GNV attribute is on
`ModuleCat.tensorFunctorEquivalence`, where it belongs; the membership statement below is not a
member of a covering set for it.

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-- **Restriction of scalars along an algebra map is linear over the base ring.** The `R`-action
on a morphism of `S`-modules is multiplication by `algebraMap R S`, which is what the `R`-action
on the restricted module is too, so the two sides agree on the nose. -/
theorem linear_restrictScalars (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Functor.Linear R (ModuleCat.restrictScalars.{u} (algebraMap R S)) := by
  rw [Functor.linear_iff]
  intro M r
  apply ModuleCat.hom_ext
  rfl

variable (R : Type u) [CommRing R] (W : Over (Spec (.of R))) (d : ℕ)

attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

/-- **The functor `Φ` of the affine case of [Stacks, Tag 0EX3] (b)**,
`M ↦ H^d(X', F' ⊗ (f')^* M~)`, as an endofunctor of `ModuleCat R'`. The geometric factor `T`,
which carries `M` to the quasi-coherent module `F' ⊗ (f')^* M~`, is an argument; the tail is the
degree-`d` cohomology of `X'` followed by restriction of scalars along the structure morphism
read at the top open. -/
def affineTopDegreeFunctor
    (T : ModuleCat.{u} R ⥤
      (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  T ⋙ qcohCohomology W.left d ⋙ ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))

section Hypotheses

variable (T : ModuleCat.{u} R ⥤
  (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory)

/-- **The first hypothesis of `DCAG.EilenbergWatts.iso` for `Φ`.** -/
theorem additive_affineTopDegreeFunctor [T.Additive] :
    (affineTopDegreeFunctor R W d T).Additive := by
  unfold affineTopDegreeFunctor
  infer_instance

/-- **The second hypothesis of `DCAG.EilenbergWatts.iso` for `Φ`**: `R`-linearity. The
cohomological half is `DCAG.Cohomology.AffineBase.linear_rightDerived_moduleGlobalSections`
and the tail is `linear_restrictScalars`. -/
theorem linear_affineTopDegreeFunctor
    (hT : letI : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
      Functor.Linear R T) :
    Functor.Linear R (affineTopDegreeFunctor R W d T) := by
  let _ : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
  let _ : Linear R W.left.Modules := modulesLinear R W
  have hT' := hT
  -- Both factors of `qcohCohomology` are named with a declared type through `W.left.Modules`:
  -- without that the middle category is reached by two spellings and the composite instance
  -- does not fire.
  let iotaP : (SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory ⥤
      W.left.Modules := ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)
  let H : W.left.Modules ⥤ ModuleCat.{u} Γ(W.left, ⊤) :=
    (moduleGlobalSections W.left).rightDerived d
  have hι : Functor.Linear R iotaP := inferInstanceAs (Functor.Linear R
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent W.left.ringCatSheaf)))
  have hH : Functor.Linear R H := linear_rightDerived_moduleGlobalSections R W d
  have hqc : Functor.Linear R (qcohCohomology W.left d) :=
    show Functor.Linear R (iotaP ⋙ H) from inferInstance
  have hrs : Functor.Linear R (ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))) :=
    linear_restrictScalars R Γ(W.left, ⊤)
  unfold affineTopDegreeFunctor
  infer_instance

/-- **The fourth hypothesis of `DCAG.EilenbergWatts.iso` for `Φ`**: `Φ` commutes with
arbitrary direct sums. The cohomological half is
`preservesColimitsOfShape_discrete_qcohCohomology`, which is [Stacks, Tag 01FF] carried to the
`ModuleCat`-valued functor and from directed colimits to coproducts. -/
theorem preservesColimitsOfShape_discrete_affineTopDegreeFunctor
    [CompactSpace (W.left : Type u)] [QuasiSeparatedSpace (W.left : Type u)]
    (hT : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) T) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (affineTopDegreeFunctor R W d T) := by
  have ha := hT J
  have hb := preservesColimitsOfShape_discrete_qcohCohomology W.left d J
  unfold affineTopDegreeFunctor
  infer_instance

/-- **The third hypothesis of `DCAG.EilenbergWatts.iso` for `Φ`**: `Φ` is right exact. The
cohomological half is `preservesFiniteColimits_qcohCohomology`, whose input is the top-degree
vanishing that conclusion (a) of [Stacks, Tag 0EX3] supplies through [Stacks, Tag 01XK]. -/
theorem preservesFiniteColimits_affineTopDegreeFunctor [PreservesFiniteColimits T]
    (hvan : ∀ F : W.left.Modules, F.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj F)) :
    PreservesFiniteColimits (affineTopDegreeFunctor R W d T) := by
  have h := preservesFiniteColimits_qcohCohomology W.left d hvan
  unfold affineTopDegreeFunctor
  infer_instance

/-- **Eilenberg-Watts for the functor of the affine case of [Stacks, Tag 0EX3] (b).** `Φ` is
tensoring with the `R`-module `Φ(R)`, which is the conclusion the source draws from

> *"Any right exact `R'`-linear functor `Mod_{R'} → Mod_{R'}` which commutes with direct sums is
> given by tensoring with an `R'`-module (omitted; left as exercise for the reader)."*

The exercise is `DCAG.EilenbergWatts.iso`; what is checked here is that the geometric factor's
four properties and the cohomological tail's four properties compose to the four it asks for.
Over an affine base the vanishing hypothesis is supplied unconditionally by
`DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation.isZero_cohomology_of_lt`, and the two
finiteness hypotheses on the space by `compactSpace_X'` and `quasiSeparatedSpace_X'`. -/
def affineTopDegreeFunctorIso
    [T.Additive] [PreservesFiniteColimits T]
    (hTsum : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) T)
    (hTlin : letI : Linear R (SheafOfModules.{u} W.left.ringCatSheaf) := modulesLinear R W
      Functor.Linear R T)
    (hvan : ∀ F : W.left.Modules, F.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj F))
    [CompactSpace (W.left : Type u)] [QuasiSeparatedSpace (W.left : Type u)] :
    MonoidalCategory.tensorLeft
        ((affineTopDegreeFunctor R W d T).obj (ModuleCat.of R R)) ≅
      affineTopDegreeFunctor R W d T :=
  haveI := additive_affineTopDegreeFunctor R W d T
  haveI := linear_affineTopDegreeFunctor R W d T hTlin
  haveI := fun J : Type u =>
    preservesColimitsOfShape_discrete_affineTopDegreeFunctor R W d T hTsum J
  haveI := preservesFiniteColimits_affineTopDegreeFunctor R W d T hvan
  DCAG.EilenbergWatts.iso (affineTopDegreeFunctor R W d T)

end Hypotheses

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

end

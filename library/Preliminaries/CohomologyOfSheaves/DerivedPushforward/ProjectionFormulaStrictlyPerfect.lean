/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitShifts
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ComponentwiseInvertibilityOnStrictlyPerfect

/-!
# The projection formula for a strictly perfect complex

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces, `E ∈ D(𝒪_X)`, and let `P` be a
strictly perfect complex of `𝒪_Y`-modules.  The projection-formula morphism of
[Stacks, Tag 0B53] is invertible for `P`, with no hypothesis: the base case of the dévissage,
invertibility at every shift of the structure sheaf of `Y` placed in every degree, is discharged
here from [Stacks, Tag 08EU] at every degree
(`DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_singleUnit_degree`, in
`ProjectionFormulaUnitShifts`) and `singleUnitShiftIso`.

## Main results

* `DCAG.Cohomology.ProjectionFormulaPerfect.isIso_projectionFormulaMap_of_isStrictlyPerfect`:
  the statement above.
* `isIso_projectionFormulaMap_of_isStrictlyPerfect_of_singleUnit`, in the same namespace: the
  same statement under the weaker base-case hypothesis, at the *unshifted* structure sheaf in
  each degree.  That hypothesis is now redundant — the theorem above assumes nothing — and the
  declaration is kept only because consumers hold it in that shape.
* `DCAG.Cohomology.ProjectionFormulaPerfect.projectionFormulaTransformation`: the
  projection-formula morphism read as a natural transformation of the two functors of `K` whose
  components it is.

## Implementation notes

This is the dévissage half of [Stacks, Tag 0B54]: "since the statement is true for
`K = K₁ ⊕ K₂` if and only if it is true for `K₁` and `K₂`, and by a simple argument involving
stupid truncations, we reduce to `K = 𝒪_Y[n]`".  What is carried, and named in the attribute's
clause, is the case `K = 𝒪_Y[n]` itself and the localization on `Y` that reduces a perfect
complex to a strictly perfect one.

The dévissage is
`DCAG.Cohomology.StrictlyPerfectInvertibility.isIso_app_of_isStrictlyPerfect`, which needs the
projection-formula morphism as a natural transformation between *exact* functors
`D(𝒪_Y) ⥤ D(𝒪_Y)`:

* naturality in `K` is the lemma `projectionFormulaMap_natural_right` of
  `DCAG.Cohomology.DerivedProjectionFormula`;
* the source functor `- ↦ Rf_*E ⊗^L_{𝒪_Y} -` is exact because tensoring with a fixed object in
  the second variable is, which is the `commShift_right` and `exact_right` data of the derived
  tensor product of [Stacks, Tag 06YU];
* the target functor `- ↦ Rf_*(E ⊗^L_{𝒪_X} Lf^*-)` is a composite of three exact functors:
  `Lf^*` by [Stacks, Tag 06YJ], the tensor factor again by Tag 06YU, and `Rf_*` because it is
  the right adjoint of an exact functor in the derived adjunction of [Stacks, Tag 079W].

Three spellings of the structure sheaf of rings of a ringed space meet here:
`structureSheafRing Y`, in which Tag 0B53 is stated, `StrictlyPerfect.structureSheafOfRings Y`,
in which the strictly perfect vocabulary of Tag 08C4 is, and
`DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf`, at which the derived tensor product of
Tag 06YU is indexed.  They are the same sheaf of rings, but all three are semireducible, so a
goal mixing them is not type-correct at `implicit` transparency; as in
`library/Preliminaries/CohomologyOfSheaves/PerfectComplexes/ClosedSupportPerfect.lean`, all three
are made reducible at that transparency by `attribute [local implicit_reducible]` rather than by
relaxing transparency globally.  The third is what makes the two `HasShift` instances on
`D(𝒪_X)` — the one `Rf_*` is stated against and the one `E ⊗^𝐋_{𝒪_X} -` is — recognised as
equal, and so the one that makes the exactness section's `Functor.CommShift.comp` find its two
halves.

## References

* [Stacks Project, Tag 0B54](https://stacks.math.columbia.edu/tag/0B54)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedTensor.RingedSite

universe u

noncomputable section

namespace DCAG.Cohomology.ProjectionFormulaPerfect

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  StrictlyPerfect.structureSheafOfRings CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf
attribute [local instance_reducible] AlgebraicGeometry.SheafedSpace.sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The functor `K ↦ Rf_*E ⊗^L_{𝒪_Y} K`, the source of the projection-formula morphism. -/
abbrev projectionFormulaSource
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  (derivedTensorProductFunctor Y.sheaf).obj ((derivedPushforward f).obj E)

/-- The functor `K ↦ Rf_*(E ⊗^L_{𝒪_X} Lf^*K)`, the target of the projection-formula
morphism. -/
abbrev projectionFormulaTarget
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  derivedPullback f ⋙ (derivedTensorProductFunctor X.sheaf).obj E ⋙ derivedPushforward f

/-- **The projection-formula morphism of [Stacks, Tag 0B53] as a natural transformation.**  Its
component at `K` is `DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f E K`, and
its naturality is `projectionFormulaMap_natural_right`. -/
@[stacks 0B53 "the map as a natural transformation in the target complex"]
def projectionFormulaTransformation
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    projectionFormulaSource f E ⟶ projectionFormulaTarget f E where
  app := projectionFormulaMap f E
  naturality _ _ k := projectionFormulaMap_natural_right f E k

/-- The component of `projectionFormulaTransformation f E` at `K` is
`projectionFormulaMap f E K`. -/
@[simp]
lemma projectionFormulaTransformation_app
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (projectionFormulaTransformation f E).app K = projectionFormulaMap f E K :=
  rfl

section Exactness

variable (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))

/-- The target functor `K ↦ Rf_*(E ⊗^L_{𝒪_X} Lf^*K)` commutes with the shift: it is a composite
of three functors that do. -/
@[instance_reducible]
def projectionFormulaTargetCommShift : (projectionFormulaTarget f E).CommShift ℤ :=
  letI : ((derivedTensorProductFunctor X.sheaf).obj E).CommShift ℤ :=
    (canonicalDerivedTensorProduct X.sheaf).commShift_right _
  letI := derivedPushforwardCommShift f
  Functor.CommShift.comp _ _

/-- The target functor is exact: it is a composite of three exact functors. -/
theorem projectionFormulaTarget_isTriangulated :
    letI := projectionFormulaTargetCommShift f E
    (projectionFormulaTarget f E).IsTriangulated :=
  letI : ((derivedTensorProductFunctor X.sheaf).obj E).CommShift ℤ :=
    (canonicalDerivedTensorProduct X.sheaf).commShift_right _
  letI : ((derivedTensorProductFunctor X.sheaf).obj E).IsTriangulated :=
    (canonicalDerivedTensorProduct X.sheaf).exact_right _
  letI := derivedPushforwardCommShift f
  letI := derivedPushforward_isTriangulated f
  letI : ((derivedTensorProductFunctor X.sheaf).obj E ⋙ derivedPushforward f).CommShift ℤ :=
    Functor.CommShift.comp _ _
  inferInstance

/-- **The projection formula for a strictly perfect complex.**  For a morphism of ringed spaces
`f`, an arbitrary `E ∈ D(𝒪_X)` and a strictly perfect complex `P` of `𝒪_Y`-modules, the
projection-formula morphism

`Rf_*E ⊗^L_{𝒪_Y} P ⟶ Rf_*(E ⊗^L_{𝒪_X} Lf^*P)`

of [Stacks, Tag 0B53] is invertible.  The proof is the dévissage of the source's proof of
[Stacks, Tag 0B54] — direct sums, split retracts and stupid truncations — from the base case
`𝒪_Y[i]⟦n⟧`, which is `isIso_projectionFormulaMap_singleUnit_degree` together with the degree
identification `𝒪_Y[i]⟦n⟧ ≅ 𝒪_Y[i-n]` of `DerivedCategory.singleFunctors`.  The statement for a
perfect complex is
`DCAG.Cohomology.ProjectionFormulaPerfect.isIso_projectionFormulaMap_of_isPerfect`. -/
theorem isIso_projectionFormulaMap_of_isStrictlyPerfect
    (P : CochainComplex (OXMod.{u, u} Y) ℤ) (hP : IsStrictlyPerfect P) :
    IsIso (projectionFormulaMap f E (DerivedCategory.Q.obj P)) :=
  isIso_projectionFormulaMap_of_iso_right f E
    ((shiftFunctorZero _ ℤ).app (DerivedCategory.Q.obj P))
    (DCAG.Cohomology.StrictlyPerfectInvertibility.isIso_app_of_isStrictlyPerfect
      (projectionFormulaSource f E) (projectionFormulaTarget f E)
      ((canonicalDerivedTensorProduct Y.sheaf).commShift_right _)
      (projectionFormulaTargetCommShift f E)
      ((canonicalDerivedTensorProduct Y.sheaf).exact_right _)
      (projectionFormulaTarget_isTriangulated f E)
      (projectionFormulaTransformation f E)
      (fun i n => isIso_projectionFormulaMap_of_iso_right f E
        ((((DerivedCategory.singleFunctors (OXMod.{u, u} Y)).shiftIso n (i - n) i
          (by omega)).app (structureModule Y)).symm)
        (isIso_projectionFormulaMap_singleUnit_degree f E (i - n)))
      P hP 0)

/-! ### The shifts in the base case are redundant -/

/-- **The dévissage half of [Stacks, Tag 0B54], with its base case asked for only at the
unshifted structure sheaf in each degree.**  This is
`isIso_projectionFormulaMap_of_isStrictlyPerfect` with the shifts removed from the hypothesis by
`isIso_projectionFormulaMap_singleUnit_shift`.

The two hypotheses are equivalent — the families of objects `{𝒪_Y[i]⟦n⟧}` and `{𝒪_Y[j]}` coincide
up to isomorphism, and `singleUnitShiftIso` is that coincidence — so nothing is weakened and
nothing is gained in strength.  What changes is the *shape* the base case is asked for in, and
with it which computation discharges it.  Over the two parameters the hypothesis invites being
met by invertibility at `𝒪_Y[0]` together with a `CategoryTheory.NatTrans.CommShift` for the
projection-formula morphism; that compatibility is a shift compatibility of the comparison of
[Stacks, Tag 079U], which `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso` —
built by `CategoryTheory.Localization.liftNatIso` — does not come with, and which is not proved
anywhere in this development.  Over the one parameter the hypothesis asks instead for
invertibility at the structure sheaf in each degree, uniformly in the degree, and `𝒪_Y[j]` is a
K-flat complex with flat terms, so the comparison of [Stacks, Tag 079U] at it is computed
degreewise and no derived-category shift compatibility is involved. -/
theorem isIso_projectionFormulaMap_of_isStrictlyPerfect_of_singleUnit
    (P : CochainComplex (OXMod.{u, u} Y) ℤ) (hP : IsStrictlyPerfect P) :
    IsIso (projectionFormulaMap f E (DerivedCategory.Q.obj P)) :=
  isIso_projectionFormulaMap_of_isStrictlyPerfect f E P hP

end Exactness

end DCAG.Cohomology.ProjectionFormulaPerfect

end

end

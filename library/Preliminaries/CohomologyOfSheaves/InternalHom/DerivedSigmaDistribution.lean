/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSigmaDistribution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorCoproducts
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorShiftCancel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct

/-!
# The derived tensor product and direct sums indexed by the integers

Let `(C, O)` be a ringed site. The derived tensor product on `D(O)` commutes with direct sums over
`ℤ`, and opposite shifts of the two factors cancel.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.sigmaDerivedTensorLeftIso`,
  `DCAG.SheafOfModules.DerivedMonoidal.sigmaDerivedTensorRightIso`: the isomorphisms for a direct
  sum in one factor.
* `DCAG.SheafOfModules.DerivedMonoidal.sigmaSingleIso`: a direct sum of modules in degree zero.
* `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorSingleShiftCancelIso`: the isomorphism
  `A[n] ⊗^𝐋 B[-n] ≅ A[0] ⊗^𝐋 B[0]`.

## Main results

* `DCAG.SheafOfModules.DerivedMonoidal.isZero_derivedTensorSingle_shift`: the vanishing of
  `A[a] ⊗^𝐋 B[b]` from that of `A[0] ⊗^𝐋 B[0]`.

## References

* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0A5L](https://stacks.math.columbia.edu/tag/0A5L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u d

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

/-! ### Preservation of direct sums by the two tensor functors -/

/-- The functor `- ⊗^𝐋 K` preserves direct sums indexed by a type in the universe of the site. -/
theorem preservesColimitsOfShape_derivedTensorRight (K : DerivedModules R) (ι : Type u) :
    letI := derivedMonoidal R
    letI := derivedSymmetric R
    PreservesColimitsOfShape (Discrete ι) (MonoidalCategory.tensorRight K) := by
  let := derivedMonoidal R
  let := derivedSymmetric R
  let := preservesColimitsOfShape_derivedTensorLeft R K ι
  exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight K)

/-- The functor `K ⊗^𝐋 -` preserves direct sums over `ℤ`. -/
theorem preservesCoproductsInt_derivedTensorLeft (K : DerivedModules R) :
    letI := derivedMonoidal R
    PreservesColimitsOfShape (Discrete ℤ) (MonoidalCategory.tensorLeft K) := by
  let := derivedMonoidal R
  let := preservesColimitsOfShape_derivedTensorLeft R K (ULift.{u} ℤ)
  exact preservesColimitsOfShape_discrete_shrink.{u} _ _

/-- The functor `- ⊗^𝐋 K` preserves direct sums over `ℤ`. -/
theorem preservesCoproductsInt_derivedTensorRight (K : DerivedModules R) :
    letI := derivedMonoidal R
    letI := derivedSymmetric R
    PreservesColimitsOfShape (Discrete ℤ) (MonoidalCategory.tensorRight K) := by
  let := derivedMonoidal R
  let := derivedSymmetric R
  let := preservesColimitsOfShape_derivedTensorRight R K (ULift.{u} ℤ)
  exact preservesColimitsOfShape_discrete_shrink.{u} _ _

/-! ### The distribution isomorphisms -/

/-- The isomorphism `K ⊗^𝐋 ⨁_n A_n ≅ ⨁_n (K ⊗^𝐋 A_n)` in `D(O)`. -/
def sigmaDerivedTensorLeftIso (K : DerivedModules R) (A : ℤ → DerivedModules R) :
    letI := derivedMonoidal R
    letI : HasCoproducts.{u} (DerivedModules R) :=
      DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
    MonoidalCategory.tensorObj K (∐ A) ≅
      ∐ fun n : ℤ ↦ MonoidalCategory.tensorObj K (A n) :=
  letI := derivedMonoidal R
  letI : HasCoproducts.{u} (DerivedModules R) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  letI := preservesCoproductsInt_derivedTensorLeft.{u, d} R K
  preservesColimitIso (MonoidalCategory.tensorLeft K) (Discrete.functor A) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

/-- The isomorphism `(⨁_n A_n) ⊗^𝐋 K ≅ ⨁_n (A_n ⊗^𝐋 K)` in `D(O)`. -/
def sigmaDerivedTensorRightIso (K : DerivedModules R) (A : ℤ → DerivedModules R) :
    letI := derivedMonoidal R
    letI : HasCoproducts.{u} (DerivedModules R) :=
      DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
    MonoidalCategory.tensorObj (∐ A) K ≅
      ∐ fun n : ℤ ↦ MonoidalCategory.tensorObj (A n) K :=
  letI := derivedMonoidal R
  letI := derivedSymmetric R
  letI : HasCoproducts.{u} (DerivedModules R) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  letI := preservesCoproductsInt_derivedTensorRight.{u, d} R K
  preservesColimitIso (MonoidalCategory.tensorRight K) (Discrete.functor A) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

/-! ### Zero objects and the tensor product -/

/-- The derived tensor product of a zero object with any object is zero. -/
theorem isZero_tensorObj_of_isZero_left (B : DerivedModules R) {Z : DerivedModules R}
    (hZ : IsZero Z) :
    letI := derivedMonoidal R
    IsZero (MonoidalCategory.tensorObj Z B) := by
  let := derivedMonoidal R
  let := derivedSymmetric R
  let := preservesColimitsOfShape_derivedTensorRight R B PEmpty.{u + 1}
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) (MonoidalCategory.tensorRight B) :=
    preservesColimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.equivOfIsEmpty PEmpty.{u + 1} PEmpty.{1})) _
  exact (hZ.isInitial.isInitialObj (MonoidalCategory.tensorRight B) Z).isZero

/-! ### Modules in a single degree and direct sums -/

/-- The functor that puts a module in a fixed degree of `D(O)` preserves direct sums over `ℤ`. -/
theorem preservesColimitsOfShape_singleFunctor (a : ℤ) :
    PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.singleFunctor (Mod R) a) := by
  have h₁ : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
      (CochainComplex.singleFunctor (Mod R) a) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
      (HomologicalComplex.single (Mod R) (ComplexShape.up ℤ) a))
  have h₂ : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
      (DerivedCategory.Q (C := Mod R)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (Mod R) _
  have h₃ : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
      (CochainComplex.singleFunctor (Mod R) a ⋙ DerivedCategory.Q) :=
    comp_preservesColimitsOfShape _ _
  have h₄ : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
      (DerivedCategory.singleFunctor (Mod R) a) :=
    (preservesColimitsOfShape_iff_of_natIso
      (DerivedCategory.singleFunctorIsoCompQ (Mod R) a)).2 h₃
  exact preservesColimitsOfShape_discrete_shrink.{u} _ _

/-- The isomorphism `(⨁_n G_n)[0] ≅ ⨁_n G_n[0]` in `D(O)` for modules `G_n`. -/
def sigmaSingleIso (G : ℤ → Mod R) [HasCoproduct G] :
    letI : HasCoproducts.{u} (DerivedModules R) :=
      DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
    (DerivedCategory.singleFunctor (Mod R) 0).obj (∐ G) ≅
      ∐ fun n : ℤ ↦ (DerivedCategory.singleFunctor (Mod R) 0).obj (G n) :=
  letI : HasCoproducts.{u} (DerivedModules R) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  letI := preservesColimitsOfShape_singleFunctor.{u, d} R 0
  preservesColimitIso (DerivedCategory.singleFunctor (Mod R) 0) (Discrete.functor G) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)

/-- The unit of `D(O)` is the structure sheaf in degree zero. -/
def derivedUnitIsoSingle :
    letI := derivedMonoidal R
    𝟙_ (DerivedModules R) ≅
      (DerivedCategory.singleFunctor (Mod R) 0).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  letI := derivedMonoidal R
  (symmetricMonoidalDerived R).unitIso ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (Mod R) 0).app
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R))).symm

/-! ### Cancelling the shifts -/

/-- The isomorphism `M[-n] ⊗^𝐋 N[n] ≅ M ⊗^𝐋 N` in `D(O)`. -/
def derivedTensorShiftCancelIso (M N : DerivedModules R) (n : ℤ) :
    letI := derivedMonoidal R
    MonoidalCategory.tensorObj ((shiftFunctor (DerivedModules R) (-n)).obj M)
        ((shiftFunctor (DerivedModules R) n).obj N) ≅
      MonoidalCategory.tensorObj M N :=
  letI := derivedMonoidal R
  letI := fun K : DerivedModules R ↦ commShiftDerivedTensorLeft.{u, d} R K
  letI := fun K : DerivedModules R ↦ commShiftDerivedTensorRight.{u, d} R K
  MonoidalCategory.shiftNegTensorShiftIso M N n

/-- The isomorphism `A[n] ⊗^𝐋 B[-n] ≅ A[0] ⊗^𝐋 B[0]` in `D(O)` for modules `A` and `B`. -/
def derivedTensorSingleShiftCancelIso (A B : Mod R) (n : ℤ) :
    letI := derivedMonoidal R
    MonoidalCategory.tensorObj ((DerivedCategory.singleFunctor (Mod R) n).obj A)
        ((DerivedCategory.singleFunctor (Mod R) (-n)).obj B) ≅
      MonoidalCategory.tensorObj ((DerivedCategory.singleFunctor (Mod R) 0).obj A)
        ((DerivedCategory.singleFunctor (Mod R) 0).obj B) :=
  letI := derivedMonoidal R
  MonoidalCategory.tensorIso
      (((DerivedCategory.singleFunctors (Mod R)).shiftIso (-n) n 0 (by lia)).app A).symm
      (((DerivedCategory.singleFunctors (Mod R)).shiftIso n (-n) 0 (by lia)).app B).symm ≪≫
    derivedTensorShiftCancelIso.{u, d} R _ _ n

/-- A shift of a zero object of `D(O)` is a zero object: the shift is an additive functor, so it
carries the zero object to the zero object. -/
theorem isZero_shift {Z : DerivedModules R} (hZ : IsZero Z) (k : ℤ) :
    IsZero ((shiftFunctor (DerivedModules R) k).obj Z) :=
  IsZero.of_iso (isZero_zero _)
    ((shiftFunctor (DerivedModules R) k).mapIso hZ.isoZero ≪≫
      (shiftFunctor (DerivedModules R) k).mapZeroObject)

/-- If `A[0] ⊗^𝐋 B[0]` is zero in `D(O)`, then so is `A[a] ⊗^𝐋 B[b]` for all integers `a` and
`b`. -/
theorem isZero_derivedTensorSingle_shift (A B : Mod R) (a b : ℤ)
    (hz : letI := derivedMonoidal R
      IsZero (MonoidalCategory.tensorObj
        ((DerivedCategory.singleFunctor (Mod R) 0).obj A)
        ((DerivedCategory.singleFunctor (Mod R) 0).obj B))) :
    letI := derivedMonoidal R
    IsZero (MonoidalCategory.tensorObj
      ((DerivedCategory.singleFunctor (Mod R) a).obj A)
      ((DerivedCategory.singleFunctor (Mod R) b).obj B)) := by
  let := derivedMonoidal R
  let := fun K : DerivedModules R ↦ commShiftDerivedTensorLeft.{u, d} R K
  let := fun K : DerivedModules R ↦ commShiftDerivedTensorRight.{u, d} R K
  refine IsZero.of_iso (isZero_shift.{u, d} R (isZero_shift.{u, d} R hz (-b)) (-a)) ?_
  refine MonoidalCategory.tensorIso
      (((DerivedCategory.singleFunctors (Mod R)).shiftIso (-a) a 0 (by lia)).app A).symm
      (((DerivedCategory.singleFunctors (Mod R)).shiftIso (-b) b 0 (by lia)).app B).symm ≪≫
    ?_
  refine ((MonoidalCategory.tensorRight
      ((shiftFunctor (DerivedModules R) (-b)).obj
        ((DerivedCategory.singleFunctor (Mod R) 0).obj B))).commShiftIso (-a)).app
      ((DerivedCategory.singleFunctor (Mod R) 0).obj A) ≪≫ ?_
  exact (shiftFunctor (DerivedModules R) (-a)).mapIso
    (((MonoidalCategory.tensorLeft
      ((DerivedCategory.singleFunctor (Mod R) 0).obj A)).commShiftIso (-b)).app
      ((DerivedCategory.singleFunctor (Mod R) 0).obj B))

end DCAG.SheafOfModules.DerivedMonoidal

end

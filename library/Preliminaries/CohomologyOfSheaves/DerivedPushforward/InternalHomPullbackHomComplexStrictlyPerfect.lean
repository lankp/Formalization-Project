/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
InternalHomPullbackHomComplexStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexCoherence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackComplexMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackHomComplexRetract
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackModelAbstract
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit

/-!
# The comparison of pullback and internal Hom complexes for bounded complexes

Let `h : X ⟶ Y` be a morphism of ringed spaces. Let `E` be a bounded complex whose terms are direct
summands of finite free `O_Y`-modules. Then `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an
isomorphism of complexes for every `F`. This holds for the shifts of `O_Y`, for direct summands of
finite sums of them, and by induction on the length of `E`.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.isIso_pullbackHomComplexMap_of_degreewiseSplit`: the
  statement on short exact sequences that split in each degree.
* `DCAG.Cohomology.DerivedInternalHomPullback.isIso_pullbackHomComplexMap_of_isFiniteFreeSummand`:
  the statement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Prod DCAG.Topology.SheafTensorAdditiveOnOpens
open DCAG.Cohomology.DerivedPullbackTensor

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local implicit_reducible] structureSheafRing DCAG.KFlat.modulePullback
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal

attribute [local instance] hasMapBifunctorSpace

/-! ### Tensoring with a shift of the structure sheaf -/

section ShiftedUnit

variable (Z : RingedSpace.{u, u})

/-- The right unit constraint of the total tensor complex, as an isomorphism of functors. -/
def rightUnitorNatIsoComplex :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).map₂CochainComplex).flip.obj
        (𝟙_ (CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)) ≅
      𝟭 _ :=
  NatIso.ofComponents
    (fun W : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ => ρ_ W)
    (fun g ↦ MonoidalCategory.rightUnitor_naturality g)

/-- Tensoring on the right by a shift of the structure sheaf in degree zero is an equivalence. -/
instance isEquivalence_tensorRightOf_shiftedUnitComplex (m : ℤ) :
    (DCAG.ProjectionFormula.tensorRightOf
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))
      ((𝟙_ (CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ))⟦m⟧)).IsEquivalence :=
  Functor.isEquivalence_tensorRightOf_shiftedUnit
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).map₂CochainComplex) _
    (rightUnitorNatIsoComplex Z) m

end ShiftedUnit

section PullbackShiftedUnit

variable {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)

/-- The pullback of a shift of the structure sheaf in degree zero is that shift of the structure
sheaf. -/
def pullbackShiftedUnitIso (m : ℤ) :
    (pullbackComplex h).obj ((𝟙_ (CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))⟦m⟧) ≅
      (𝟙_ (CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ))⟦m⟧ :=
  ((pullbackComplex h).commShiftIso m).app _ ≪≫
    (shiftFunctor _ m).mapIso (CategoryTheory.Functor.Monoidal.εIso (pullbackComplex h)).symm

/-- Tensoring on the right by the pullback of a shift of the structure sheaf is an
equivalence. -/
instance isEquivalence_tensorRightOf_pullbackShiftedUnit (m : ℤ) :
    (DCAG.ProjectionFormula.tensorRightOf
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))
      ((pullbackComplex h).obj ((𝟙_ (CochainComplex
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))⟦m⟧))).IsEquivalence :=
  Functor.isEquivalence_tensorRightOf_of_iso
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).map₂HomologicalComplexReg
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (pullbackShiftedUnitIso h m) inferInstance

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism if `E` is a shift
of `O_Y`. -/
theorem isIso_pullbackHomComplexMap_shiftedUnit (m : ℤ)
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h ((𝟙_ (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))⟦m⟧) F) :=
  Transpose.isIso_homComparison_of_isEquivalence (pullbackComplex h)
    (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite Y))
    (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite X))
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))
    (AlgebraicGeometry.RingedSite.curryHomEquivPair
      (AlgebraicGeometry.RingedSpace.toRingedSite Y))
    (AlgebraicGeometry.RingedSite.curryHomEquivPair
      (AlgebraicGeometry.RingedSpace.toRingedSite X))
    (pullbackTensorComplexNatIso h)
    (curryHomEquivPair_naturality_source Y) (curryHomEquivPair_naturality_source X)
    ((𝟙_ (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))⟦m⟧) F

end PullbackShiftedUnit

/-! ### Bounded complexes -/

section Devissage

variable {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)

/-- A zero source gives an isomorphism, both complexes being zero. -/
theorem isIso_pullbackHomComplexMap_of_isZero
    {E : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ}
    (hE : IsZero E)
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h E F) :=
  ⟨⟨0, ((pullbackComplex h).map_isZero
      (AlgebraicGeometry.RingedSite.sheafHomComplex_isZero_of_isZero
        (AlgebraicGeometry.RingedSpace.toRingedSite Y) hE F)).eq_of_src _ _,
    (AlgebraicGeometry.RingedSite.sheafHomComplex_isZero_of_isZero
      (AlgebraicGeometry.RingedSpace.toRingedSite X) ((pullbackComplex h).map_isZero hE)
        ((pullbackComplex h).obj F)).eq_of_src _ _⟩⟩

/-- The comparison along a short complex of sources, as a morphism of short complexes from the
pullback of the internal Hom row to the internal Hom row of the pullback. -/
def pullbackHomShortComplexMap
    (S : ShortComplex (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (AlgebraicGeometry.RingedSite.internalHomShortComplex
        (AlgebraicGeometry.RingedSpace.toRingedSite Y) S F).map (pullbackComplex h) ⟶
      AlgebraicGeometry.RingedSite.internalHomShortComplex
        (AlgebraicGeometry.RingedSpace.toRingedSite X) (S.map (pullbackComplex h))
        ((pullbackComplex h).obj F) where
  τ₁ := pullbackHomComplexMap h S.X₃ F
  τ₂ := pullbackHomComplexMap h S.X₂ F
  τ₃ := pullbackHomComplexMap h S.X₁ F
  comm₁₂ := (pullbackHomComplexMap_naturality_source h S.g F).symm
  comm₂₃ := (pullbackHomComplexMap_naturality_source h S.f F).symm

/-- Let `S` be a short complex of complexes that is split in each degree. If
`h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism for `S.X₁` and `S.X₃`, then it is
one for `S.X₂`. -/
theorem isIso_pullbackHomComplexMap_of_degreewiseSplit
    (S : ShortComplex (CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ))
    (σ : ∀ p : ℤ, (S.map (HomologicalComplex.eval _ _ p)).Splitting)
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (h₁ : IsIso (pullbackHomComplexMap h S.X₁ F)) (h₃ : IsIso (pullbackHomComplexMap h S.X₃ F)) :
    IsIso (pullbackHomComplexMap h S.X₂ F) := by
  have hS₁ : ((AlgebraicGeometry.RingedSite.internalHomShortComplex
      (AlgebraicGeometry.RingedSpace.toRingedSite Y) S F).map (pullbackComplex h)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n ↦
      ((AlgebraicGeometry.RingedSite.internalHomTermwiseSplitting
        (AlgebraicGeometry.RingedSpace.toRingedSite Y) S F σ n).map
          (DCAG.KFlat.modulePullback h)).shortExact)
  have hS₂ : (AlgebraicGeometry.RingedSite.internalHomShortComplex
      (AlgebraicGeometry.RingedSpace.toRingedSite X) (S.map (pullbackComplex h))
        ((pullbackComplex h).obj F)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n ↦
      (AlgebraicGeometry.RingedSite.internalHomTermwiseSplitting
        (AlgebraicGeometry.RingedSpace.toRingedSite X) (S.map (pullbackComplex h))
          ((pullbackComplex h).obj F)
          (fun p ↦ (σ p).map (DCAG.KFlat.modulePullback h)) n).shortExact)
  have : IsIso (pullbackHomShortComplexMap h S F).τ₁ := h₃
  have : IsIso (pullbackHomShortComplexMap h S F).τ₃ := h₁
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ (pullbackHomShortComplexMap h S F) hS₁ hS₂

end Devissage

section FiniteFree

variable {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)

/-- Sheaves of modules on a ringed space have finite biproducts, being abelian. -/
local instance hasFiniteBiproducts_modules (Z : RingedSpace.{u, u}) :
    HasFiniteBiproducts (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism if `E` is `O_Y`
placed in one degree. -/
theorem isIso_pullbackHomComplexMap_single_unit (k : ℤ)
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h
      ((HomologicalComplex.single (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)
        (ComplexShape.up ℤ) k).obj
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
            (AlgebraicGeometry.RingedSpace.toRingedSite Y).O))) F) := by
  let e := ((CochainComplex.singleFunctors
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)).shiftIso (-k) k 0
      (by lia)).app (𝟙_ (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))
  exact isIso_pullbackHomComplexMap_of_retract h F e.inv e.hom e.inv_hom_id
    (isIso_pullbackHomComplexMap_shiftedUnit h (-k) F)

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism if `E` is a finite
free module placed in one degree. -/
theorem isIso_pullbackHomComplexMap_single_unitPower (k : ℤ) (r : ℕ)
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h
      ((HomologicalComplex.single (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)
        (ComplexShape.up ℤ) k).obj
          (AlgebraicGeometry.RingedSite.unitPower
            (AlgebraicGeometry.RingedSpace.toRingedSite Y) r)) F) := by
  let Sg := HomologicalComplex.single
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) (ComplexShape.up ℤ) k
  induction r with
  | zero =>
    exact isIso_pullbackHomComplexMap_of_isZero h (Sg.map_isZero (isZero_zero _)) F
  | succ r ih =>
    let T := (AlgebraicGeometry.RingedSite.unitPowerShortComplex
      (AlgebraicGeometry.RingedSpace.toRingedSite Y) r).map Sg
    have hT (p : ℤ) : (T.map (HomologicalComplex.eval _ _ p)).Splitting :=
      ((ShortComplex.Splitting.ofHasBinaryBiproduct
        (AlgebraicGeometry.RingedSite.unitPower (AlgebraicGeometry.RingedSpace.toRingedSite Y) r)
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
          (AlgebraicGeometry.RingedSpace.toRingedSite Y).O))).map Sg).map _
    exact isIso_pullbackHomComplexMap_of_degreewiseSplit h T hT F ih
      (isIso_pullbackHomComplexMap_single_unit h k F)

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism if `E` is a direct
summand of a finite free `O_Y`-module, placed in one degree. -/
theorem isIso_pullbackHomComplexMap_single_of_isFiniteFreeSummand (k : ℤ)
    {A : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y}
    (hA : AlgebraicGeometry.RingedSite.IsFiniteFreeSummand
      (AlgebraicGeometry.RingedSpace.toRingedSite Y) A)
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h
      ((HomologicalComplex.single (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)
        (ComplexShape.up ℤ) k).obj A) F) := by
  obtain ⟨r, ⟨ρ⟩⟩ := hA
  let ρ' := ρ.map (HomologicalComplex.single
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) (ComplexShape.up ℤ) k)
  exact isIso_pullbackHomComplexMap_of_retract h F ρ'.i ρ'.r ρ'.retract
    (isIso_pullbackHomComplexMap_single_unitPower h k r F)

open AlgebraicGeometry.RingedSite in
/-- Let `E` be a complex that is zero in degree `a - 1`. The projection of `E` to its term in degree
`a` and its kernel form a sequence that is split in each degree. -/
private def bottomProjectionSplitting
    (E : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) (a : ℤ)
    (ha : IsZero (E.X (a - 1))) (i : ℤ) :
    ((ShortComplex.mk (kernel.ι (CochainComplex.bottomProjection E a ha))
      (CochainComplex.bottomProjection E a ha)
      (kernel.condition _)).map (HomologicalComplex.eval _ _ i)).Splitting :=
  if hi : i = a then by
    subst i
    exact ShortComplex.Splitting.ofIsZeroOfIsIso _
      (CochainComplex.isZero_kernel_bottomProjection_X_self E a ha)
      (CochainComplex.isIso_bottomProjection_f_self E a ha)
  else ShortComplex.Splitting.ofIsIsoOfIsZero _
    (CochainComplex.isIso_kernel_ι_bottomProjection_f E a ha i hi)
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (E.X a) i hi)

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism if `E` is zero
outside `[a, a + r)` and each of its terms is a direct summand of a finite free `O_Y`-module. -/
theorem isIso_pullbackHomComplexMap_of_bounded (r : ℕ) (a : ℤ)
    (E : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hlo : ∀ i, i < a → IsZero (E.X i)) (hhi : ∀ i, a + r ≤ i → IsZero (E.X i))
    (hterm : ∀ i, AlgebraicGeometry.RingedSite.IsFiniteFreeSummand
      (AlgebraicGeometry.RingedSpace.toRingedSite Y) (E.X i))
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h E F) := by
  induction r generalizing a E with
  | zero =>
    refine isIso_pullbackHomComplexMap_of_isZero h
      (AlgebraicGeometry.RingedSite.complex_isZero_of_terms E fun i ↦ ?_) F
    by_cases hi : i < a
    · exact hlo i hi
    · exact hhi i (by push_cast; lia)
  | succ r ih =>
    have ha : IsZero (E.X (a - 1)) := hlo (a - 1) (by lia)
    set p := CochainComplex.bottomProjection E a ha
    have hz : IsZero ((kernel p).X a) :=
      CochainComplex.isZero_kernel_bottomProjection_X_self E a ha
    have e (i : ℤ) (hi : i ≠ a) : (kernel p).X i ≅ E.X i :=
      have := CochainComplex.isIso_kernel_ι_bottomProjection_f E a ha i hi
      asIso ((kernel.ι p).f i)
    refine isIso_pullbackHomComplexMap_of_degreewiseSplit h
      (ShortComplex.mk (kernel.ι p) p (kernel.condition p)) (bottomProjectionSplitting E a ha) F
      (ih (a + 1) (kernel p) (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i ↦ ?_)
      (isIso_pullbackHomComplexMap_single_of_isFiniteFreeSummand h a (hterm a) F)
    · obtain rfl | hia := eq_or_ne i a
      · exact hz
      · exact (hlo i (by lia)).of_iso (e i hia)
    · exact (hhi i (by push_cast; lia)).of_iso (e i (by lia))
    · obtain rfl | hia := eq_or_ne i a
      · exact AlgebraicGeometry.RingedSite.IsFiniteFreeSummand.of_isZero _ hz
      · exact AlgebraicGeometry.RingedSite.IsFiniteFreeSummand.of_iso _ (e i hia) (hterm i)

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an isomorphism if `E` is bounded
and each of its terms is a direct summand of a finite free `O_Y`-module. -/
theorem isIso_pullbackHomComplexMap_of_isFiniteFreeSummand
    (E : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i, AlgebraicGeometry.RingedSite.IsFiniteFreeSummand
      (AlgebraicGeometry.RingedSpace.toRingedSite Y) (E.X i))
    (F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    IsIso (pullbackHomComplexMap h E F) := by
  obtain ⟨a, ha⟩ := hbdd.bddBelow
  obtain ⟨b, hb⟩ := hbdd.bddAbove
  refine isIso_pullbackHomComplexMap_of_bounded h (b - a + 1).toNat a E ?_ ?_ hterm F
  · intro i hi
    by_contra hz
    have := ha hz
    lia
  · intro i hi
    by_contra hz
    have := hb hz
    lia

end FiniteFree

end DCAG.Cohomology.DerivedInternalHomPullback

end

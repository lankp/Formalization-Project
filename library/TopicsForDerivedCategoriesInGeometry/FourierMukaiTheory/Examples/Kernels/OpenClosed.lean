/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.MonoKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ConnectedComponents.Decomposition
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NonzeroObjects
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PerfectAtPoint
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.PreservationCriterion
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.TorIndependent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentAscent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PartnersEquivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Restriction
import TopicsForDerivedCategoriesInGeometry.Perfectness.FibreBounds
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StructureSheaf
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect
import TriangulatedCategories.EquivalenceOn

/-!
# Kernels over a base with two parts

Let `X` be a Noetherian algebraic space and `V ⊆ |X|` open and closed, with open subspace
`j : U ⟶ X`.

* The kernel on `X ×_X X` whose transform is `- ⊗^L Rj_*𝒪_U` lies in `D^b_coh`, is relatively
  perfect over both factors, and has `FM(K) = fm(K) = V`.
* The kernel `𝒪` on `U ×_X X ≅ U` has the transform `Rj_*`, which is fully faithful on `D^b_coh`,
  and not an equivalence if `V` is not everything.

An example is `X = Spec (ℤ × ℤ)`.

## Main definitions

* `DCAG.Examples.partObj`: the object `Rj_*𝒪_U`.
* `DCAG.Examples.partKernel`: the kernel of `- ⊗^L Rj_*𝒪_U`.

## Main results

* `DCAG.Examples.dbCoh_and_isRelPerfOver_partKernel` and
  `DCAG.Examples.FMLocus_partKernel`: the first kernel and its loci.
* `DCAG.Examples.fullyFaithfulOn_and_not_isEquivalenceOn_transformOver_structureObj`: the
  second kernel.
* `DCAG.Examples.fibreTransform_structureObj`: its base changes to closed points.
* `DCAG.Examples.exists_isNoetherianSpace_isClopen_nonempty_compl_nonempty`: the example
  `Spec (ℤ × ℤ)`.

### Hypotheses shown to hold together

* [GL26, Theorems 1.2, 12.3 and 12.9, Corollary 12.4]: a kernel in `D^b_coh`, relatively perfect
  over both factors, whose locus is neither empty nor everything.
* [GL26, Theorems 1.6 and 10.13, Lemma 10.9, Propositions 10.11 and 10.12]: a transform that is
  fully faithful and not an equivalence.
* [Lan26k, Lemma 6.9 (2)]: an open and closed subspace that is neither empty nor everything.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform DCAG.Openness DCAG.RelativelyPerfect

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {V : Set (Pts X)}

/-! ### The structure sheaf of an open and closed subspace -/

/-- For an open subset `V ⊆ |X|` with open subspace `j : U ⟶ X`, the object `Rj_*𝒪_U`. -/
abbrev partObj (hV : IsOpen V) : D B S hS X :=
  (push (openPointsSubspaceHom B S hS _ V hV)).obj (IntegralTransform.structureObj
    (openPointsSubspace B S hS _ V hV))

variable (hV : IsClopen V)

/-- The open subspace of an open and closed subset has closed image. -/
theorem isClosed_range_openPointsSubspaceHom :
    IsClosed (Set.range (ptsMap (openPointsSubspaceHom B S hS _ V hV.isOpen))) := by
  rw [Openness.range_ptsMap_openPointsSubspaceHom]
  exact hV.isClosed

/-- For `V ⊆ |X|` open and closed, `Rj_*𝒪_U` lies in `D^b_coh(X)`. -/
theorem dbCoh_partObj : DbCoh X (partObj hV.isOpen) :=
  AlgebraicSpace.dbCoh_push _ (Openness.isOpenImmersion_openPointsSubspaceHom V hV.isOpen)
    (isClosed_range_openPointsSubspaceHom hV) (Elliptic.dbCoh_structureObj _)

/-- The derived fibre of `Rj_*𝒪_U` at a point of `V` is the structure sheaf. -/
theorem nonempty_pull_partObj_iso (x : Representative X) (hx : x.point ∈ V) :
    Nonempty ((pull x.hom).obj (partObj hV.isOpen) ≅ IntegralTransform.structureObj x.space) := by
  let j := openPointsSubspaceHom B S hS _ V hV.isOpen
  have hr : Set.range (ptsMap x.hom) ⊆ V := by
    rintro _ ⟨q, rfl⟩
    rwa [BaseChange.ptsMap_hom_eq]
  let y := Openness.openPointsSubspaceLift V hV.isOpen x.hom hr
  have hy : y ≫ j = x.hom := Openness.openPointsSubspaceLift_ι V hV.isOpen x.hom hr
  have := AlgebraicSpace.isIso_counit_app_of_isOpenImmersion j
    (Openness.isOpenImmersion_openPointsSubspaceHom V hV.isOpen)
      (isClosed_range_openPointsSubspaceHom hV)
    (IntegralTransform.structureObj (openPointsSubspace B S hS _ V hV.isOpen))
  let c : (pull j).obj (partObj hV.isOpen) ≅ IntegralTransform.structureObj _ :=
    asIso ((pullPushAdj j).counit.app _)
  exact ⟨eqToIso (congrArg (fun g ↦ (pull g).obj (partObj hV.isOpen)) hy.symm) ≪≫
    (BaseChange.pullComp B S hS y j).app _ ≪≫ (pull y).mapIso c ≪≫
    smallEtaleDerivedModulePullbackUnitIso y⟩

/-- For `V ⊆ |X|` open and closed, the objects `Rj_*A` are supported on `V`. -/
theorem cohomologySupportedOn_push_openPointsSubspaceHom
    (A : D B S hS (openPointsSubspace B S hS _ V hV.isOpen)) :
    CohomologySupportedOn B S hS X.1 X.2 V
      ((push (openPointsSubspaceHom B S hS _ V hV.isOpen)).obj A) :=
  WeakApproximability.cohomologySupportedOn_push V (openPointsSubspaceHom B S hS _ V hV.isOpen)
    hV.isClosed
    ((AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ _).2 fun q _ ↦
      (Openness.range_ptsMap_openPointsSubspaceHom V hV.isOpen).subset ⟨q, rfl⟩)

/-- The derived fibre of `Rj_*𝒪_U` at a point outside `V` is zero. -/
theorem isZero_pull_partObj (x : Representative X) (hx : x.point ∉ V) :
    IsZero ((pull x.hom).obj (partObj hV.isOpen)) := by
  refine isZero_smallEtaleDerivedModulePullback_of_disjoint x.hom V _
    (cohomologySupportedOn_push_openPointsSubspaceHom hV _) (Set.disjoint_left.2 ?_)
  rintro _ ⟨q, rfl⟩ h
  exact hx (BaseChange.ptsMap_hom_eq x q ▸ h)

/-- For `X` quasi-compact and `V ⊆ |X|` open and closed, `Rj_*𝒪_U` is perfect. -/
theorem perf_partObj (hX : IsQuasiCompactSpace B S hS X.1) : Perf X (partObj hV.isOpen) := by
  refine DCAG.Perfectness.perf_of_fibreBounded hX (dbCoh_partObj hV).1
    (dbCoh_partObj hV).2 fun x ↦ ?_
  by_cases hx : x.point ∈ V
  · obtain ⟨e⟩ := nonempty_pull_partObj_iso hV x hx
    exact Perfectness.dbqc_of_iso e.symm (Elliptic.dbCoh_structureObj _).1
  · exact (dbCoh_of_isZero (isZero_pull_partObj hV x hx)).1

/-! ### The locus of a kernel over a base with two parts -/

/-- For `V ⊆ |X|` open with open subspace `j : U ⟶ X`, the kernel on `X ×_X X` whose integral
transform is `- ⊗^L Rj_*𝒪_U`. -/
abbrev partKernel (hV : IsOpen V) : D B S hS (pullback (𝟙 X) (𝟙 X)) :=
  (pull (pullback.fst (𝟙 X) (𝟙 X))).obj (partObj hV)

/-- For `X` Noetherian and `V ⊆ |X|` open and closed, the kernel `partKernel` lies in `D^b_coh` and
is relatively perfect over both factors. -/
theorem dbCoh_and_isRelPerfOver_partKernel (hX : IsNoetherianSpace X) :
    DbCoh _ (partKernel hV.isOpen) ∧ IsRelPerfOverFst (𝟙 X) (𝟙 X) (partKernel hV.isOpen) ∧
      IsRelPerfOverSnd (𝟙 X) (𝟙 X) (partKernel hV.isOpen) := by
  have h1 := isProperHom_id X
  have hW := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd (𝟙 X) (𝟙 X)) hX
    (BaseChange.isProperHom_snd h1)
  have hK : DbCoh _ (partKernel hV.isOpen) :=
    AlgebraicSpace.dbCoh_pull (Openness.isFlatHom_of_iso (asIso (pullback.fst (𝟙 X) (𝟙 X))))
      (dbCoh_partObj hV)
  have hP := perf_partObj hV hX.1
  let e := transformOverPullFstIso (𝟙 X) (partObj hV.isOpen)
  have h := BaseChange.isRelativelyPerfect_iff_transformOver_preserves (𝟙 X) (𝟙 X) hX h1 h1 _
    (AlgebraicSpace.dminusCoh_of_dbCoh hW hK)
  refine ⟨hK, h.1.2 fun A hA ↦ ?_, h.2.2 fun A hA ↦ ?_⟩
  · exact (DbCoh X).prop_of_iso (((tensorBraiding X).app _).app A ≪≫ (e.app A).symm)
      (AlgebraicSpace.dbCoh_tensorObj_of_perf hX.1 hP hA)
  · exact RingedSite.IsPerfect.of_iso _ (RelativelyQuasiPerfect.perf_tensorObj hA hP) (e.app A).symm

/-- The fibre of the transform of `partKernel` at `x : Spec k ⟶ X` is `- ⊗^L Lx^*Rj_*𝒪_U`, on
`X ×_X Spec k ≅ Spec k`. -/
def fibreTransformPartKernelIso (hV : IsOpen V) (x : Representative X) :
    IntegralTransform.fibreTransform (𝟙 X) (𝟙 X) x.hom (partKernel hV) ≅
      (tensor (pullback (𝟙 X) x.hom)).flip.obj
        ((pull (pullback.snd (𝟙 X) x.hom)).obj ((pull x.hom).obj (partObj hV))) :=
  transformOverMapIso _ _ (((BaseChange.pullComp B S hS _ _).app _).symm ≪≫
      eqToIso (by rw [BaseChange.cubeMap_fst, Category.assoc, ← pullback.condition,
        Category.comp_id]) ≪≫
      (BaseChange.pullComp B S hS _ x.hom).app _ ≪≫ (BaseChange.pullComp B S hS _ _).app _) ≪≫
    transformOverPullFstIso (pullback.snd (𝟙 X) x.hom) _

/-- The fibre of the transform of `partKernel` at a point of `V` is an equivalence. -/
theorem isEquivalenceOn_fibreTransform_partKernel (x : Representative X) (hx : x.point ∈ V) :
    IsEquivalenceOn (Dqc _) (Dqc _)
      (IntegralTransform.fibreTransform (𝟙 X) (𝟙 X) x.hom (partKernel hV.isOpen)) := by
  obtain ⟨i⟩ := nonempty_pull_partObj_iso hV x hx
  let e : IntegralTransform.fibreTransform (𝟙 X) (𝟙 X) x.hom (partKernel hV.isOpen) ≅ 𝟭 _ :=
    fibreTransformPartKernelIso hV.isOpen x ≪≫
      (tensor _).flip.mapIso ((pull (pullback.snd (𝟙 X) x.hom)).mapIso i ≪≫
        smallEtaleDerivedModulePullbackUnitIso (pullback.snd (𝟙 X) x.hom)) ≪≫
      tensorRightUnitorOfBraiding _
  exact Openness.isEquivalenceOn_dqc_of_iso (𝟭 _)
    (Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (Dqc _).ι e.symm)

/-- The fibre of the transform of `partKernel` at a point outside `V` is zero, hence not fully
faithful. -/
theorem not_fullyFaithfulOn_fibreTransform_partKernel
    (x : Representative X) (hx : x.point ∉ V) :
    ¬ FullyFaithfulOn (Dqc _) (Dqc _)
      (IntegralTransform.fibreTransform (𝟙 X) (𝟙 X) x.hom (partKernel hV.isOpen)) := by
  have : Nonempty (Pts (pullback (𝟙 X) x.hom)) :=
    ⟨ptsMap (inv (pullback.snd (𝟙 X) x.hom)) ((schemePointsHomeomorph B S hS
      (x.siteObject B S hS X.1)).symm (default : Spec (.of x.carrier)))⟩
  obtain ⟨E, hE, hE0⟩ := (exists_dbCoh_not_isZero_iff _).2 this
  have hz : IsZero ((IntegralTransform.fibreTransform (𝟙 X) (𝟙 X) x.hom (partKernel hV.isOpen)).obj
    E) :=
    (isZero_tensorObj_right E (isZero_pull_obj (pullback.snd (𝟙 X) x.hom)
      (isZero_pull_partObj hV x hx))).of_iso ((fibreTransformPartKernelIso hV.isOpen x).app _)
  intro h
  exact hE0 ((IsZero.iff_id_eq_zero _).2
    (((Equivalence.fullyFaithfulOn_iff.1 h).2 _ _ hE.1.2 hE.1.2).1 (hz.eq_of_src _ _)))

/-- **A locus that is neither empty nor everything.**  Let `V ⊆ |X|` be open and closed.  For the
kernel `partKernel`, which lies in `D^b_coh` and is relatively perfect over both factors if `X` is
Noetherian (`dbCoh_and_isRelPerfOver_partKernel`), `FM(K) = fm(K) = V`. -/
theorem FMLocus_partKernel :
    FMLocus (𝟙 X) (𝟙 X) (partKernel hV.isOpen) = V ∧
      fmLocus (𝟙 X) (𝟙 X) (partKernel hV.isOpen) = V := by
  have h₁ : fmLocus (𝟙 X) (𝟙 X) (partKernel hV.isOpen) ⊆ V := by
    rintro p ⟨x, rfl, hx⟩
    by_contra hp
    exact not_fullyFaithfulOn_fibreTransform_partKernel hV x hp hx
  have h₂ : V ⊆ FMLocus (𝟙 X) (𝟙 X) (partKernel hV.isOpen) := fun p hp ↦ by
    obtain ⟨x, rfl⟩ := Representative.exists_represents p
    exact ⟨x, rfl, isEquivalenceOn_fibreTransform_partKernel hV x hp⟩
  have h₃ := FMLocus_subset_fmLocus (𝟙 X) (𝟙 X) (partKernel hV.isOpen)
  exact ⟨(h₃.trans h₁).antisymm h₂, h₁.antisymm (h₂.trans h₃)⟩

/-! ### A fully faithful transform that is not an equivalence -/

/-- For `V ⊆ |X|` open with open subspace `j : U ⟶ X`, the integral transform over `X` from `U` to
`X` with kernel `𝒪` on `U ×_X X ≅ U` is `Rj_*`. -/
def transformOverStructureObjIso (hV : IsOpen V) :
    transformOver (openPointsSubspaceHom B S hS _ V hV) (𝟙 X) (IntegralTransform.structureObj _) ≅
      push (openPointsSubspaceHom B S hS _ V hV) :=
  let j := openPointsSubspaceHom B S hS _ V hV
  let p := pullback.fst j (𝟙 X)
  transformOverMapIso j (𝟙 X) (smallEtaleDerivedModulePullbackUnitIso p).symm ≪≫
    eqToIso (congrArg (fun q ↦ spanTransform p q ((pull p).obj (IntegralTransform.structureObj _)))
      (pullback.condition.trans (Category.comp_id _)).symm) ≪≫
    eqToIso
      (congrArg (fun q ↦ spanTransform q (p ≫ j) ((pull p).obj (IntegralTransform.structureObj _)))
      (Category.comp_id p).symm) ≪≫
    spanTransformPullIso p (𝟙 _) j (IntegralTransform.structureObj _) ≪≫
    Functor.isoWhiskerRight ((DerivedPullbackComposition.canonical B S hS).idIso _) _ ≪≫
      Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerRight (tensorRightUnitorOfBraiding _) _ ≪≫ Functor.leftUnitor _

/-- **A fully faithful transform that is not an equivalence.**  Let `X` be a Noetherian algebraic
space and `V ⊆ |X|` open and closed, not everything, with open subspace `j : U ⟶ X`.  The integral
transform over `X` from `U` to `X` with kernel `𝒪` is fully faithful on `D^b_coh`, and it is not an
equivalence there: a perfect complex supported at a closed point outside `V` is not in its essential
image. -/
theorem fullyFaithfulOn_and_not_isEquivalenceOn_transformOver_structureObj
    (hX : IsNoetherianSpace X) (hne : Vᶜ.Nonempty) :
    FullyFaithfulOn (DbCoh _) (DbCoh X)
      (transformOver (openPointsSubspaceHom B S hS _ V hV.isOpen) (𝟙 X)
        (IntegralTransform.structureObj _)) ∧
      ¬ IsEquivalenceOn (DbCoh _) (DbCoh X)
        (transformOver (openPointsSubspaceHom B S hS _ V hV.isOpen)
        (𝟙 X)
        (IntegralTransform.structureObj _)) := by
  let j := openPointsSubspaceHom B S hS _ V hV.isOpen
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom V hV.isOpen
  have hc := isClosed_range_openPointsSubspaceHom hV
  let e := transformOverStructureObjIso hV.isOpen
  constructor
  · obtain ⟨_, _, -⟩ := AlgebraicSpace.pushDbCoh_full_faithful_isTriangulated j hj hc
    have h : FullyFaithfulOn (DbCoh _) (DbCoh X) (push j) :=
      ⟨fun A hA ↦ AlgebraicSpace.dbCoh_push j hj hc hA, ‹_›, ‹_›⟩
    exact Openness.fullyFaithfulOn_conj (𝟭 _) (𝟭 _)
      (e ≪≫ (Functor.rightUnitor _).symm ≪≫ (Functor.leftUnitor _).symm) (fun _ h ↦ h)
      (fun _ h ↦ h) h
  · intro h
    obtain ⟨x, hxV, hx⟩ := AlgebraicSpace.exists_isClosedPt_of_isClosed hX hV.isOpen.isClosed_compl
      hne
    obtain ⟨P, hP, hPx⟩ := AlgebraicSpace.exists_perf_supp_eq_singleton hX hx
    obtain ⟨A, -, ⟨i⟩⟩ := (Equivalence.isEquivalenceOn_iff.1 h).2 P
      (Perfectness.perf_le_dbCoh hX.1 P hP)
    have hs : CohomologySupportedOn B S hS X.1 X.2 V P :=
      (isClosedUnderIsomorphisms_cohomologySupportedOn X _).of_iso (i ≪≫ e.app A).symm
        (cohomologySupportedOn_push_openPointsSubspaceHom hV A)
    exact hxV ((AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ _).1 hs (hPx ▸ rfl))

/-- Let `X` be a Noetherian algebraic space and `V ⊆ |X|` open and closed, not everything, with open
subspace `j : U ⟶ X`.  The kernel `𝒪` on `U ×_X X` is relatively perfect over both factors.  Its
base change to every closed point of `X` defines a fully faithful functor on `D^b_coh`, and there is
a closed point at which this functor is not an equivalence, whichever representative of the point
is taken. -/
theorem fibreTransform_structureObj (hX : IsNoetherianSpace X) (hne : Vᶜ.Nonempty) :
    let j := openPointsSubspaceHom B S hS _ V hV.isOpen
    let K := IntegralTransform.structureObj (pullback j (𝟙 X))
    (IsRelPerfOverFst j (𝟙 X) K ∧ IsRelPerfOverSnd j (𝟙 X) K) ∧
      (∀ x : Representative X, IsClosedPt x.point → IsFiniteTypeHom x.hom →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform j (𝟙 X) x.hom K)) ∧
      ∃ p : Pts X, IsClosedPt p ∧ ∀ x : Representative X, x.Represents p →
        ¬ IsEquivalenceOn (DbCoh _) (DbCoh _)
          (IntegralTransform.fibreTransform j (𝟙 X) x.hom K) := by
  intro j K
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom V hV.isOpen
  have hc := isClosed_range_openPointsSubspaceHom hV
  have hp : IsProperHom j := isProper_of_isClosedImmersion B S hS
    (openPointsSubspace B S hS _ V hV.isOpen).2 X.2 _
    (isClosedImmersion_of_isOpenImmersion_of_isClosed_range_pointsMap B S hS j.hom hj hc)
  have hfl : IsFlatHom j := isFlatHom_of_isOpenImmersion j hj
  have h₁ : IsRelPerfOverFst j (𝟙 X) K := isRelativelyPerfect_structureObj_of_isFlatHom _
    (Openness.isFlatHom_of_iso (asIso (pullback.fst j (𝟙 X))))
  have h₂ : IsRelPerfOverSnd j (𝟙 X) K :=
    isRelativelyPerfect_structureObj_of_isFlatHom _ (BaseChange.isFlatHom_snd j (𝟙 X) hfl)
  have t := Equivalence.tfae_descentAscent_closedFibres j (𝟙 X) hX hp hfl (isProperHom_id X)
    (isFlatHom_id X) K (Elliptic.dbCoh_structureObj _) h₁ h₂
  obtain ⟨hff, hne⟩ :=
    fullyFaithfulOn_and_not_isEquivalenceOn_transformOver_structureObj hV hX hne
  have h := ((t true).out 1 3).not.1 hne
  push Not at h
  exact ⟨⟨h₁, h₂⟩, ((t false).out 1 2).1 hff, h⟩

/-! ### A base with two parts -/

/-- The spectrum of a ring with an idempotent `e` other than `0` and `1`, for example
`ℤ × ℤ`, has a subset of points that is open and closed, and neither empty nor everything. -/
theorem exists_isClopen_nonempty_compl_nonempty (T : BigFppfOver B S hS) {R : Type u} [CommRing R]
    (i : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R)) {e : R} (he : IsIdempotentElem e)
    (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ∃ V : Set (Pts (AlgebraicGeometry.yonedaSpace B S hS T)),
      IsClopen V ∧ V.Nonempty ∧ Vᶜ.Nonempty := by
  let φ : Pts (AlgebraicGeometry.yonedaSpace B S hS T) ≃ₜ PrimeSpectrum R :=
    (schemePointsHomeomorph B S hS T).trans (Scheme.homeoOfIso i)
  refine ⟨φ ⁻¹' PrimeSpectrum.basicOpen e,
    (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩).preimage φ.continuous, ?_, ?_⟩
  · refine Set.Nonempty.preimage (Set.nonempty_iff_ne_empty.2 fun h ↦ h0 ?_) φ.surjective
    exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem he .zero
      (by rw [PrimeSpectrum.basicOpen_zero]; exact TopologicalSpace.Opens.ext h)
  · rw [← Set.preimage_compl]
    refine Set.Nonempty.preimage (Set.nonempty_compl.2 fun h ↦ h1 ?_) φ.surjective
    exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem he .one
      (by rw [PrimeSpectrum.basicOpen_one]; exact TopologicalSpace.Opens.ext h)

/-- The algebraic space `Spec (ℤ × ℤ)` is Noetherian and has a subset of points that is open and
closed, and neither empty nor everything.  So the results of this file apply to it. -/
theorem exists_isNoetherianSpace_isClopen_nonempty_compl_nonempty :
    ∃ (B : BigFppfSite.{0}) (S : Scheme.{0}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
      (V : Set (Pts X)), IsNoetherianSpace X ∧ IsClopen V ∧ V.Nonempty ∧
        Vᶜ.Nonempty := by
  obtain ⟨B, hS⟩ := BigFppfSite.exists_contains (Spec (.of (ℤ × ℤ)))
  let T : BigFppfOver B _ hS := Over.mk (𝟙 (B.obj hS))
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B _ hS).obj T) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of (ℤ × ℤ))))
  obtain ⟨V, hV⟩ := exists_isClopen_nonempty_compl_nonempty T (R := ℤ × ℤ) (Iso.refl _)
    (e := (1, 0)) (by simp [IsIdempotentElem]) (by simp) (by simp)
  exact ⟨B, _, hS, _, V, isNoetherian_yoneda_of_isNoetherian T, hV⟩

end DCAG.Examples

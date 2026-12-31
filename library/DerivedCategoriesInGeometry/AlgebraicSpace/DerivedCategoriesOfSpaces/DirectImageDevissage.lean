/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.CompactGeneration.SquareQcqs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreQuasiFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardInduction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCoherator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import Preliminaries.Categories.Adjunction.CounitMatesComposition
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Dévissage of direct images

Let `P` be a triangulated subcategory of `D(𝒪_Z)`.  For `m : Y ⟶ Z` we consider the condition that
`Rm_*M` lies in `P` for every `M ∈ D_qc(Y)`.  It passes to `k ≫ m` for `k` quasi-compact and
quasi-separated, across elementary distinguished squares, and from the members of a finite open
covering to the whole space.

## Main definitions

* `PushMem P m`: `Rm_*M ∈ P` for every `M ∈ D_qc(Y)`.

## Main results

* `PushMem.comp`: the condition for `m` implies the condition for `k ≫ m`.
* `pushMem_of_isElementaryDistinguishedSquare`: the condition across an elementary distinguished
  square.
* `pushMem_of_forall_openPointsSubspace`: the condition from the members of a finite open covering.
* `pushMem_of_forall_isAffineSpace`: it suffices to check affine étale objects.

## References

* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP),
  [Tag 08JK](https://stacks.math.columbia.edu/tag/08JK)

## Tags

derived direct image, quasi-coherent, elementary distinguished square, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Z : AlgebraicSpaces B S hS}
  (P : ObjectProperty (DerivedCategory (Space.Modules.{u, u} B S hS Z.1 Z.2)))

/-- The derived direct image along `m : Y ⟶ Z` sends `D_qc(Y)` into `P`. -/
def PushMem {Y : AlgebraicSpaces B S hS} (m : Y ⟶ Z) : Prop :=
  ∀ M : D B S hS Y, Dqc Y M → P ((push m).obj M)

/-- `Rm_*` sends `D_qc(Y)` into `P` if and only if `Rm_*M` is in `P` for every `M` in `D_qc(Y)`. -/
theorem pushMem_iff {Y : AlgebraicSpaces B S hS} {m : Y ⟶ Z} :
    PushMem P m ↔ ∀ M : D B S hS Y, Dqc Y M → P ((push m).obj M) :=
  .rfl

variable {P}

/-- If `Rm_*` sends `D_qc(Y)` into `P`, so does `R(k ≫ m)_*` for `k : Y' ⟶ Y` quasi-compact and
quasi-separated. -/
theorem PushMem.comp [P.IsClosedUnderIsomorphisms] {Y Y' : AlgebraicSpaces B S hS} {m : Y ⟶ Z}
    (hm : PushMem P m) (k : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS k.hom)
    (hqs : IsQuasiSeparated B S hS k.hom) : PushMem P (k ≫ m) := by
  intro M hM
  let e : push (k ≫ m) ≅ push k ⋙ push m := (BaseChange.pullPseudofunctor B S hS).pushComp k m
  have hk : Dqc Y ((push k).obj M) :=
    qcohDerived_derivedModulePushforward_obj B S hS k hqc hqs M hM
  exact P.prop_of_iso (e.app M).symm (hm _ hk)

/-- The condition for `m : Y ⟶ Z` implies the condition for `k ≫ m` if `k` is an isomorphism. -/
theorem PushMem.comp_of_isIso [P.IsClosedUnderIsomorphisms] {Y Y' : AlgebraicSpaces B S hS}
    {m : Y ⟶ Z} (hm : PushMem P m) (k : Y' ⟶ Y) (hk : IsIso k.hom) : PushMem P (k ≫ m) :=
  hm.comp k (isQuasiCompact_of_isIso B S hS k.hom)
    (isQuasiSeparated_of_mono B S hS k.hom (IsIso.mono_of_iso k.hom))

/-- **The condition across an elementary distinguished square** (Stacks 08JK): let `(U ⊆ W, V ⟶ W)`
be an elementary distinguished square and `m : W ⟶ Z`.  If `Rm_*` sends `D_qc(U)`, `D_qc(V)` and
`D_qc(U ×_W V)` into the triangulated subcategory `P`, it sends `D_qc(W)` into `P`. -/
theorem pushMem_of_isElementaryDistinguishedSquare [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1}
    {fV : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (m : W ⟶ Z)
    (hU : PushMem P (edsOpenHom B S hS hsq ≫ m)) (hV : PushMem P (edsEtaleHom B S hS hsq ≫ m))
    (hUV : PushMem P (edsInterHom B S hS hsq ≫ m)) : PushMem P m := fun M hM ↦
  prop_derivedPushforward_of_square B S hS hsq m P (derivedModulePushforward B S hS m)
    (derivedModulePushforwardUnit B S hS m)
    _ (derivedModulePushforwardUnit B S hS (edsOpenHom B S hS hsq ≫ m))
    _ (derivedModulePushforwardUnit B S hS (edsEtaleHom B S hS hsq ≫ m))
    _ (derivedModulePushforwardUnit B S hS (edsInterHom B S hS hsq ≫ m)) M
    (hU _ (derivedQuasicoherent_etaleModulePullback B S hS _ _ M hM))
    (hV _ (derivedQuasicoherent_etaleModulePullback B S hS _ _ M hM))
    (hUV _ (derivedQuasicoherent_etaleModulePullback B S hS _ _ M hM))

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-separated and `U`
quasi-compact, and let `m : W ⟶ Z`.  If the direct images along the restrictions of `m` to `U` and
to `V` send `D_qc` into `P`, then so does the direct image along `m`. -/
theorem pushMem_of_isElementaryDistinguishedSquare_of_isQuasiCompactSpace [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hWqs : IsQuasiSeparatedSpace W)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor) (m : W ⟶ Z)
    (hU : PushMem P (edsOpenHom B S hS hsq ≫ m)) (hV : PushMem P (edsEtaleHom B S hS hsq ≫ m)) :
    PushMem P m := by
  refine pushMem_of_isElementaryDistinguishedSquare hsq m hU hV ?_
  have hqc : IsQuasiCompact B S hS (edsSnd B S hS hsq).hom := isQuasiCompact_of_isPullback B S hS
    ((isPullback_edsInter B S hS hsq).map (ObjectProperty.ι _))
    (isQuasiCompact_edsOpenHom (hsq := hsq) B S hS hWqs hUqc)
  have h := hV.comp (edsSnd B S hS hsq) hqc (isQuasiSeparated_edsSnd B S hS hsq)
  rwa [← Category.assoc, ← (isPullback_edsInter B S hS hsq).w] at h

/-- **Two open subspaces**: if the condition holds on quasi-compact open subspaces `U` and `V` of a
quasi-separated `T`, it holds on a quasi-compact open subspace whose set of points is their
union. -/
theorem exists_isOpenSubspace_pushMem_union [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {T : AlgebraicSpaces B S hS}
    (hTqs : IsQuasiSeparatedSpace T) (m : T ⟶ Z) {U V : Subfunctor T.1}
    (hU : IsOpenSubspace B S hS U) (hV : IsOpenSubspace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) (hVqc : IsQuasiCompactSpace B S hS V.toFunctor)
    (hUP : PushMem P ((ObjectProperty.homMk U.ι : (⟨_, hU.1⟩ : AlgebraicSpaces B S hS) ⟶ T) ≫ m))
    (hVP : PushMem P ((ObjectProperty.homMk V.ι : (⟨_, hV.1⟩ : AlgebraicSpaces B S hS) ⟶ T) ≫ m)) :
    ∃ (W : Subfunctor T.1) (hW : IsOpenSubspace B S hS W), IsQuasiCompactSpace B S hS W.toFunctor ∧
      Set.range (pointsMap B S hS _ W.ι) =
        Set.range (pointsMap B S hS _ U.ι) ∪ Set.range (pointsMap B S hS _ V.ι) ∧
      PushMem P
        ((ObjectProperty.homMk W.ι : (⟨_, hW.1⟩ : AlgebraicSpaces B S hS) ⟶ T) ≫ m) := by
  obtain ⟨W, hW, hUW, f, hr, hf, hsq⟩ := open_union_square B S hS T.2 U V hU hV
  have hWqc : IsQuasiCompactSpace B S hS W.toFunctor :=
    isQuasiCompactSpace_of_isCompact_range B S hS T.2 hW (by
      rw [hr]
      exact @IsCompact.union _ (pointTopology B S hS T.1) _ _
        (pointsRange_isCompact B S hS hU.1 _ hUqc)
        (pointsRange_isCompact B S hS hV.1 _ hVqc))
  let W' : AlgebraicSpaces B S hS := ⟨W.toFunctor, hW.1⟩
  let j : W' ⟶ T := ObjectProperty.homMk W.ι
  have : Mono (Subfunctor.homOfLe hUW) := inferInstance
  let r := asIso (Subfunctor.toRange (Subfunctor.homOfLe hUW))
  let i : (Subfunctor.range (Subfunctor.homOfLe hUW)).toFunctor ⟶ U.toFunctor := r.inv
  have hi : IsIso i := r.isIso_inv
  have hrι : i ≫ U.ι = (Subfunctor.range (Subfunctor.homOfLe hUW)).ι ≫ W.ι :=
    (Iso.inv_comp_eq r).2 (by
      rw [← Category.assoc]
      exact (congrArg (· ≫ W.ι) (Subfunctor.toRange_ι _)).trans (Subfunctor.homOfLe_ι hUW) |>.symm)
  refine ⟨W, hW, hWqc, hr, pushMem_of_isElementaryDistinguishedSquare_of_isQuasiCompactSpace
    (W := W') hsq (isAbsolutelyQuasiSeparated_of_isOpenSubspace B S hS hTqs W
      hW)
    (hUqc.of_iso B S hS r) (j ≫ m) ?_ ?_⟩
  · let k : edsOpen B S hS (W := W') hsq ⟶ (⟨_, hU.1⟩ : AlgebraicSpaces B S hS) :=
      ObjectProperty.homMk i
    have h := hUP.comp_of_isIso k hi
    have e : k ≫ ObjectProperty.homMk U.ι = edsOpenHom B S hS (W := W') hsq ≫ j :=
      ObjectProperty.hom_ext _ hrι
    rwa [← Category.assoc, e, Category.assoc] at h
  · have e : edsEtaleHom B S hS (W := W') hsq ≫ j = ObjectProperty.homMk V.ι :=
      ObjectProperty.hom_ext _ hf
    rwa [← Category.assoc, e]

/-- **A finite open covering**: if the condition holds on the members of a finite covering of a
quasi-separated `T` by quasi-compact open subspaces, it holds on `T`. -/
theorem pushMem_of_forall_openPointsSubspace [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {T : AlgebraicSpaces B S hS}
    (hTqs : IsQuasiSeparatedSpace T) (m : T ⟶ Z) {I : Type*} [Finite I]
    [Nonempty I] (U : I → Subfunctor T.1) (hU : ∀ i, IsOpenSubspace B S hS (U i))
    (hUqc : ∀ i, IsQuasiCompactSpace B S hS (U i).toFunctor)
    (hcov : ⋃ i, Set.range (pointsMap B S hS _ (U i).ι) = Set.univ)
    (hP : ∀ i, PushMem P
      ((ObjectProperty.homMk (U i).ι : (⟨_, (hU i).1⟩ : AlgebraicSpaces B S hS) ⟶ T) ≫ m)) :
    PushMem P m := by
  have key (s : Finset I) (hs : s.Nonempty) : ∃ (W : Subfunctor T.1)
      (hW : IsOpenSubspace B S hS W), IsQuasiCompactSpace B S hS W.toFunctor ∧
      Set.range (pointsMap B S hS _ W.ι) = ⋃ i ∈ s, Set.range (pointsMap B S hS _ (U i).ι) ∧
      PushMem P
        ((ObjectProperty.homMk W.ι : (⟨_, hW.1⟩ : AlgebraicSpaces B S hS) ⟶ T) ≫ m) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => exact ⟨U i, hU i, hUqc i, by simp, hP i⟩
    | cons i s hi _ ih =>
      obtain ⟨W, hW, hWqc, hr, hWP⟩ := ih
      obtain ⟨W', hW', hWqc', hr', hWP'⟩ := exists_isOpenSubspace_pushMem_union hTqs m (hU i) hW
        (hUqc i) hWqc (hP i) hWP
      exact ⟨W', hW', hWqc', by rw [hr', hr]; simp, hWP'⟩
  have := Fintype.ofFinite I
  obtain ⟨W, hW, -, hr, hWP⟩ := key Finset.univ Finset.univ_nonempty
  obtain rfl : W = ⊤ := openSubspace_eq_of_pointsMap_range_eq B S hS T.2 W ⊤ hW
    (isOpenSubspace_top T.2) (by
      rw [hr, Set.range_eq_univ.2 (bijective_pointsMap_of_isIso B S hS (⊤ : Subfunctor T.1).ι).2]
      simpa using hcov)
  have h := hWP.comp_of_isIso (ObjectProperty.homMk (inv (⊤ : Subfunctor T.1).ι))
    (IsIso.inv_isIso (f := (⊤ : Subfunctor T.1).ι))
  have e : (ObjectProperty.homMk (inv (⊤ : Subfunctor T.1).ι) :
      T ⟶ (⟨_, hW.1⟩ : AlgebraicSpaces B S hS)) ≫ ObjectProperty.homMk (⊤ : Subfunctor T.1).ι =
      𝟙 T := ObjectProperty.hom_ext _ (IsIso.inv_hom_id _)
  rwa [← Category.assoc, e, Category.id_comp] at h

/-- **Reduction to affine étale objects** (Stacks 08GP): let `m : X ⟶ Z` with `X` quasi-compact and
quasi-separated.  If `R(y ≫ m)_*` sends `D_qc(Y)` into the triangulated subcategory `P` for every
affine `Y` étale over `X` along `y`, then `Rm_*` sends `D_qc(X)` into `P`. -/
theorem pushMem_of_forall_isAffineSpace [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (m : X ⟶ Z) (h : ∀ (Y : AlgebraicSpaces B S hS) (y : Y ⟶ X), IsEtale B S hS y.hom →
      IsAffineSpace B S hS Y.1 → PushMem P (y ≫ m)) : PushMem P m := fun M hM ↦
  prop_derivedPushforward_of_affine B S hS hXqc hXqs m P
    (fun Y ↦ QcohDerived B S hS Y)
    (fun e he E hE ↦ derivedQuasicoherent_etaleModulePullback B S hS e he E hE)
    (fun Y y hy hYa E hE R α _ ↦ P.prop_of_iso
      ((Functor.rightDerivedUnique (derivedModulePushforward B S hS (y ≫ m)) R
        (derivedModulePushforwardUnit B S hS (y ≫ m)) α
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))).app E) (h Y y hy hYa E hE))
    M hM (derivedModulePushforward B S hS m) (derivedModulePushforwardUnit B S hS m)

end DCAG.AlgebraicSpace

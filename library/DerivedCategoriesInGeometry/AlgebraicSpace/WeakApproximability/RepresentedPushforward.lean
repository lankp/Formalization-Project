/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.C1764Prereq.RepresentedRightAdjointHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedQuasicoherentDerivedSquare
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
public import Preliminaries.Tags.Attribute

/-!
# The derived pushforward along a morphism of schemes, over algebraic spaces

For a morphism `g₀ : T'₀ ⟶ T₀` of schemes, the pushforward `R(h_g)_*` on `D_qc` of the represented
algebraic spaces corresponds to `R(g₀)_*` on `D_QCoh` of the schemes (Stacks 08GH) under the
equivalences `D_QCoh(𝒪_{T₀}) ≌ D_qc(h_T)` of Stacks 071Q, which are `t`-exact.  So the bound of
Lipman's Proposition 3.9.2 for `g₀` holds for `h_g`.

## Main results

* `DCAG.WeakApproximability.isZero_representedZariskiPullback_iff`: the comparison of
  the Zariski topos of the scheme `T₀` with the small étale topos of `h_T` reflects zero on
  quasi-coherent modules.
* `DCAG.WeakApproximability.isLE_representedDuality_iff`: the equivalence of Stacks 071Q
  preserves and reflects `D^{≤ n}`.
* `DCAG.WeakApproximability.exists_nonneg_forall_isLE_push_representedSpaceMap`: Lipman's
  Proposition 3.9.2 for a morphism represented by schemes.

## References

* [Lip09] J. Lipman, *Notes on derived functors and Grothendieck duality*, Proposition 3.9.2.
* Stacks Project, Tags 071Q, 08D5, 08GH.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance 100] HasDerivedCategory.standard
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

-- Not local: Stacks 08GH imports
-- `Preliminaries.CommutativeAlgebra.SheavesOfRings.CotangentComplex`, whose
-- instances `Sheaf.hasSheafifyAddCommGrpCat` and `Sheaf.wEqualsLocallyBijectiveAddCommGrpCat` match
-- the small étale site with an undetermined universe.  The instances of that site come first here
-- and in every file that imports this one.  All four are proofs of propositions.
attribute [instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

open AlgebraicGeometry.Space AlgebraicGeometry.C1764Prereq

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.WeakApproximability

variable (T : BigFppfOver B S hS)

/-- `ε^*` (the comparison of the Zariski topos of the scheme `T₀` with the small étale topos of
`h_T`) kills a quasi-coherent module only if it is zero: the unit `F ⟶ ε_*ε^*F` is an isomorphism
on quasi-coherent modules (Stacks 03DX). -/
theorem isZero_representedZariskiPullback_iff
    (N : ((BigFppfOver.toScheme B S hS).obj T).Modules) (hN : N.IsQuasicoherent) :
    IsZero ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T).obj N) ↔
      IsZero N :=
  isZero_representedZariskiModulePullback_obj_iff hN

/-- The equivalence `D_QCoh(𝒪_{T₀}) ≌ D_qc(h_T)` of Stacks 071Q preserves and reflects `D^{≤ n}`: in
each degree the cohomology sheaf of the image of `M` is `ε^*` of that of `M`
(`representedDualityHomologyIso`), and `ε^*` reflects zero on quasi-coherent modules. -/
theorem isLE_representedDuality_iff
    (M : DCAG.Duality.quasiCoherentDerivedCategory ((BigFppfOver.toScheme B S hS).obj T))
    (n : ℤ) :
    ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj.IsLE n ↔
      M.obj.IsLE n := by
  rw [DerivedCategory.isLE_iff, DerivedCategory.isLE_iff]
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ (isZero_representedZariskiPullback_iff T _ (M.property i)).1
        (h.of_iso (representedDualityHomologyIso T M i).symm),
      fun h ↦ ((isZero_representedZariskiPullback_iff T _ (M.property i)).2 h).of_iso
        (representedDualityHomologyIso T M i)⟩

end DCAG.WeakApproximability

namespace DCAG.WeakApproximability

open DCAG.AlgebraicSpace

/-- **Lipman, Proposition 3.9.2**, for a morphism of algebraic spaces represented by a morphism
`g₀ : T'₀ ⟶ T₀` of schemes, quasi-compact and quasi-separated with `T₀` quasi-compact: there is
`r ≥ 0` with `R(h_g)_* D^{≤ 0}_qc(h_{T'}) ⊆ D^{≤ r}(h_T)`.

The bound for the morphism of schemes `g₀` is AxiomMath's
`DCAG.Duality.exists_isLE_derivedPushforward_obj_anyModel` (Stacks 08D5 (2)); `R(g₀)_*` and
`R(h_g)_*` correspond by Stacks 08GH (`representedQuasicoherentDerivedPushforwardIso`). -/
@[paper Lip09 "3.9.2" "(3.9.2.3)"]
theorem exists_nonneg_forall_isLE_push_representedSpaceMap {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (hqc : IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom)
    (hqs : IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom)
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map g)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map g)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)] :
    ∃ r : ℤ, 0 ≤ r ∧ ∀ E : D B S hS (representedSpace T'), Dqc (representedSpace T') E →
      E.IsLE 0 → ((push (representedSpaceMap B S hS g)).obj E).IsLE r := by
  obtain ⟨N, hN⟩ := DCAG.Duality.exists_isLE_derivedPushforward_obj_anyModel
    ((BigFppfOver.toScheme B S hS).map g)
  refine ⟨max N 0, le_max_right _ _, fun E hE h0 ↦ ?_⟩
  have hiso {X : AlgebraicSpaces B S hS} {F G : D B S hS X} (e : F ≅ G) (n : ℤ) (h : F.IsLE n) :
      G.IsLE n := DerivedCategory.TStructure.t.isLE_of_iso e n
  let e' := representedDualityQuasicoherentDerivedEquivalence B S hS T'
  let E' : Space.QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace T').1
    (representedSpace T').2 := ⟨E, hE⟩
  -- `E` corresponds to `K ∈ D^{≤ 0}_QCoh(𝒪_{T'₀})`
  let K := e'.inverse.obj E'
  have hK : K.obj.IsLE 0 := (DCAG.WeakApproximability.isLE_representedDuality_iff T' K 0).1
    (hiso ((ObjectProperty.ι _).mapIso (e'.counitIso.app E')).symm 0 h0)
  -- the bound for `g₀`
  have h1 := hN K.obj K.property 0 hK
  -- `R(h_g)_* E` corresponds to `R(g₀)_* K`
  let i := (representedQuasicoherentDerivedPushforwardIso g hqc hqs).app K ≪≫
    (quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hqc hqs).mapIso
      (e'.counitIso.app E')
  have h2 := (DCAG.WeakApproximability.isLE_representedDuality_iff T
    ((DCAG.Duality.quasiCoherentDerivedPushforward ((BigFppfOver.toScheme B S hS).map g)
      (isQuasicoherent_homology_derivedPushforward_representedSchemeMap g hqc hqs)).obj K)
    (0 + N)).2 h1
  have h3 : ((push (representedSpaceMap B S hS g)).obj E).IsLE (0 + N) :=
    hiso ((ObjectProperty.ι _).mapIso i) (0 + N) h2
  exact DerivedCategory.TStructure.t.isLE_of_le _ (0 + N) (max N 0) (by simp)

end DCAG.WeakApproximability

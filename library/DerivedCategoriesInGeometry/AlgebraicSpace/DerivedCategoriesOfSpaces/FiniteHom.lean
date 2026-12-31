/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import AlgebraicSpaceTheory.AlgebraicSpaces.Quot.PicardDescent.BaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedCoherentScheme
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Linear
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ProperFiniteHom
public import SchemeTheory.Varieties.Smooth.Regular
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Finite-dimensional spaces of morphisms on a smooth proper space

For an algebraic space `X` represented by a scheme that is smooth and proper over a field `k`, the
space of morphisms between two objects of `D^b_coh(X)` is finite-dimensional. This applies to the
product `X ×_k X` of the space represented by a smooth proper scheme with itself, which is
represented by the product of schemes.

## Main definitions

* `DCAG.AlgebraicSpace.schemeSpacePullbackIso`: the space represented by a fibre product of
  schemes is the fibre product of the spaces represented by the schemes.

## Main results

* `DCAG.AlgebraicSpace.finiteDimensional_hom_dbCoh_schemeSpace`,
  `DCAG.AlgebraicSpace.finiteDimensional_hom_dbCoh_pullback`: the two finiteness statements.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space represented by a fibre product of schemes is the fibre product of the spaces
represented by the schemes (AxiomMath's
`AlgebraicGeometry.Space.isPullback_schemeSpaceFunctor_map`). -/
def schemeSpacePullbackIso {P T₁ T₂ : BigFppfOver B S hS} (q₁ : T₁ ⟶ P) (q₂ : T₂ ⟶ P) :
    schemeSpace (hS := hS) (pullback q₁ q₂) ≅ pullback (schemeSpaceMap q₁) (schemeSpaceMap q₂) :=
  (isPullback_schemeSpaceFunctor_map (IsPullback.of_hasPullback q₁ q₂)).isoPullback

variable (k : Type u) [Field k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k))

/-- **`Hom(K, L)` is finite-dimensional** for `K` and `L` in `D^b_coh(X)`, for the space `X`
represented by a scheme that is smooth and proper over a field `k`. -/
theorem finiteDimensional_hom_dbCoh_schemeSpace {W : BigFppfOver B S hS} (r : W ⟶ P)
    [Smooth ((BigFppfOver.toScheme B S hS).map r ≫ p)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map r ≫ p)]
    {K L : D B S hS (schemeSpace W)} (hK : DbCoh _ K) (hL : DbCoh _ L) :
    letI := modulesLinearOver k p (schemeSpaceMap (hS := hS) r)
    FiniteDimensional k (K ⟶ L) := by
  let X : Over (Spec (.of k)) := Over.mk ((BigFppfOver.toScheme B S hS).map r ≫ p)
  have : _root_.AlgebraicGeometry.IsProper X.hom := ‹_›
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj W) :=
    isNoetherian_of_locallyOfFiniteType X.hom
  have : Smooth X.hom := ‹_›
  have hX : IsRegular X.left := isRegular_of_smooth_over_field X.hom
  let _ := modulesLinearOver k p (schemeSpaceMap (hS := hS) r)
  let : Linear k ((BigFppfOver.toScheme B S hS).obj W).Modules :=
    AlgebraicGeometry.modulesLinear k X
  let E := boundedCoherentAssociated W
  have : (schemeAssociated W).Linear k := linear_schemeAssociated W k p r
  let K₀ := E.objPreimage ⟨K, hK⟩
  let L₀ := E.objPreimage ⟨L, hL⟩
  have h : FiniteDimensional k (K₀.obj ⟶ L₀.obj⟦(0 : ℤ)⟧) :=
    finiteDimensional_hom_shift_of_isRegular X hX K₀.property L₀.property 0
  have h₁ : FiniteDimensional k (K₀.obj ⟶ L₀.obj) :=
    h.equiv (Linear.homCongr k (Iso.refl _) ((shiftFunctorZero _ ℤ).app L₀.obj))
  have h₂ : FiniteDimensional k
      ((schemeAssociated W).obj K₀.obj ⟶ (schemeAssociated W).obj L₀.obj) :=
    Module.Finite.of_surjective ((schemeAssociated W).mapLinearMap k) fun f ↦ by
      obtain ⟨g, hg⟩ := E.map_surjective (X := K₀) (Y := L₀) (ObjectProperty.homMk f)
      exact ⟨g.hom, congr_arg (fun f ↦ f.hom) hg⟩
  exact h₂.equiv (Linear.homCongr k ((DbCoh _).ι.mapIso (E.objObjPreimageIso ⟨K, hK⟩))
    ((DbCoh _).ι.mapIso (E.objObjPreimageIso ⟨L, hL⟩)))

/-- If `p` is an isomorphism and `q ≫ p` is smooth and proper, then `T ×_P T ⟶ T ⟶ P` followed by
`p` is smooth and proper. -/
private lemma smooth_and_isProper_map_pullback_snd_comp [IsIso p]
    {T : BigFppfOver B S hS} (q : T ⟶ P)
    [Smooth ((BigFppfOver.toScheme B S hS).map q ≫ p)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map q ≫ p)] :
    Smooth ((BigFppfOver.toScheme B S hS).map (pullback.snd q q ≫ q) ≫ p) ∧
      _root_.AlgebraicGeometry.IsProper
        ((BigFppfOver.toScheme B S hS).map (pullback.snd q q ≫ q) ≫ p) := by
  let F := BigFppfOver.toScheme B S hS
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have hqp : (F.map q ≫ p) ≫ inv p = F.map q := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hq : Smooth (F.map q) := hqp ▸ inferInstance
  have hq' : _root_.AlgebraicGeometry.IsProper (F.map q) := hqp ▸ inferInstance
  have sq : IsPullback (F.map (pullback.fst q q)) (F.map (pullback.snd q q)) (F.map q)
      (F.map q) := (IsPullback.of_hasPullback q q).map F
  have hs : Smooth (F.map (pullback.snd q q)) := MorphismProperty.of_isPullback sq hq
  have hs' : _root_.AlgebraicGeometry.IsProper (F.map (pullback.snd q q)) :=
    MorphismProperty.of_isPullback sq hq'
  rw [Functor.map_comp, Category.assoc]
  exact ⟨inferInstance, inferInstance⟩

/-- **`Hom(K, L)` is finite-dimensional** for `K` and `L` in `D^b_coh(X ×_k X)`, for the space `X`
represented by a scheme that is smooth and proper over a field `k`. -/
theorem finiteDimensional_hom_dbCoh_pullback [IsIso p] {T : BigFppfOver B S hS} (q : T ⟶ P)
    [Smooth ((BigFppfOver.toScheme B S hS).map q ≫ p)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map q ≫ p)]
    {K L : D B S hS (pullback (schemeSpaceMap (hS := hS) q) (schemeSpaceMap q))}
    (hK : DbCoh _ K) (hL : DbCoh _ L) :
    letI := modulesLinearOver k p
      (pullback.snd (schemeSpaceMap (hS := hS) q) (schemeSpaceMap q) ≫ schemeSpaceMap q)
    FiniteDimensional k (K ⟶ L) := by
  let r : pullback q q ⟶ P := pullback.snd q q ≫ q
  obtain ⟨_, _⟩ := smooth_and_isProper_map_pullback_snd_comp k p q
  let e := schemeSpacePullbackIso (hS := hS) q q
  let h := pullback.snd (schemeSpaceMap (hS := hS) q) (schemeSpaceMap q) ≫ schemeSpaceMap q
  have he : e.hom ≫ h = schemeSpaceMap (hS := hS) r := by
    refine (Category.assoc _ _ _).symm.trans ((congr_arg (· ≫ schemeSpaceMap q)
      (isPullback_schemeSpaceFunctor_map (hS := hS)
        (IsPullback.of_hasPullback q q)).isoPullback_hom_snd).trans ?_)
    exact ((schemeSpaceFunctor B S hS).map_comp (pullback.snd q q) q).symm
  let _ := modulesLinearOver k p h
  let _ := modulesLinearOver k p (schemeSpaceMap (hS := hS) r)
  have : (pull e.hom).Linear k := linear_pull k p e.hom h he
  have := finiteDimensional_hom_dbCoh_schemeSpace k p r (Openness.dbCoh_pull_iso e hK)
    (Openness.dbCoh_pull_iso e hL)
  exact FiniteDimensional.of_injective ((pull e.hom).mapLinearMap k) (pull e.hom).map_injective

end DCAG.AlgebraicSpace

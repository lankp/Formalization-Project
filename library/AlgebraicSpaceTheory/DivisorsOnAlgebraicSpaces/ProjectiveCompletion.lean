/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenSubspaceSiteFactorization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.LinearFormQuotient
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.CanonicalSectionRegular
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ProjectiveBundle.SchemePoints
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapSurjectivityLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspaceAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.InvertibleModuleEpi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.Categories.RelativelyRepresentable
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSiteFiniteCoproducts

/-!
# The spectrum of a symmetric algebra is open in a projective bundle

Let `𝒢` be a quasi-coherent module on an algebraic space `X`.  A point of the spectrum `𝐀(𝒢)` of its
symmetric algebra over `x : T ⟶ X` is a linear form `ℓ` on `x^*𝒢`, and a point of the projective
bundle `𝐏(𝒢 ⊕ 𝒪_X)` over `x` is an invertible quotient of `x^*(𝒢 ⊕ 𝒪_X)`.  The morphism
`ℓ ↦ (ℓ, 1)` is an open immersion `𝐀(𝒢) ⟶ 𝐏(𝒢 ⊕ 𝒪_X)` over `X`; its image is the locus where `𝒪_X`
generates the quotient.

## Main definitions

* `AlgebraicGeometry.Space.toCompletion`: the morphism `𝐀(𝒢) ⟶ 𝐏(𝒢 ⊕ 𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.exists_comp_toCompletion_eq_iff`: the points of the image.
* `AlgebraicGeometry.Space.isOpenImmersion_toCompletion`: the morphism is an open immersion.
* `AlgebraicGeometry.Space.toCompletion_comp`: it is a morphism over `X`.

## References

* [Nee23, proof of Lemma 6.9]
* [Stacks, Tags 01O4, 0B4I and 0D2Y]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry (yonedaSpace)

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y Z : AlgebraicSpaces B S hS}

attribute [local instance 5000] SheafOfModules.instAbelian in
/-- The module `𝒢 ⊕ 𝒪_X` is of finite presentation when `𝒢` is. -/
theorem isFinitePresentationOnSite_addUnit (X : AlgebraicSpaces B S hS)
    (G : Modules.{u, u} B S hS X.1 X.2) (hG : SheafOfModules.IsFinitePresentationOnSite G) :
    SheafOfModules.IsFinitePresentationOnSite (addUnit X.2 G) :=
  SheafOfModules.IsFinitePresentationOnSite.biprod hG
    (DCAG.SheafOfModules.isFinitePresentationOnSite_of_isInvertible
      (structureRingPresheaf_isSheaf B S hS X.1 X.2) (structureModule X)
      (isInvertibleModule_structureModule X))

variable (G : Modules.{u, u} B S hS X.1 X.2) (hG : G.IsQuasicoherentOnSite)
  (hA : AlgebraSheaf.SectionsBelowCutoff B S hS (symmetricAlgebraSheaf B S hS X G))
  (hE : (addUnit X.2 G).IsQuasicoherentOnSite) (hb : SymmetricAlgebraBounded X (addUnit X.2 G))

/-- The linear form of a point of `𝐀(𝒢)` over a scheme point `x` of `X`. -/
def pointLinearForm {T : BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.1)
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1)
    (ha : a ≫ (symmetricSpec G hG hA).obj.hom.hom = x) :
    (modulePullback B S hS (pointHom x)).obj G ⟶ structureModule (yonedaSpace B S hS T) :=
  linearFormEquiv G hG hA (pointHom x) (Over.homMk (ObjectProperty.homMk a)
    (ObjectProperty.hom_ext _ ha))

/-- The linear form of the restriction of a point of `𝐀(𝒢)`. -/
theorem pointLinearForm_comp {T T' : BigFppfOver B S hS} (h : T' ⟶ T) (x : yoneda.obj T ⟶ X.1)
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1)
    (ha : a ≫ (symmetricSpec G hG hA).obj.hom.hom = x)
    (ha' : (yoneda.map h ≫ a) ≫ (symmetricSpec G hG hA).obj.hom.hom = yoneda.map h ≫ x) :
    pointLinearForm G hG hA (yoneda.map h ≫ x) (yoneda.map h ≫ a) ha' =
      linearFormPullback (ObjectProperty.homMk (yoneda.map h) :
        yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T) (pointHom x)
        (pointLinearForm G hG hA x a ha) := by
  let k : yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T := ObjectProperty.homMk (yoneda.map h)
  let b : Over.mk (pointHom x) ⟶ (symmetricSpec G hG hA).obj :=
    Over.homMk (ObjectProperty.homMk a) (ObjectProperty.hom_ext _ ha)
  refine Eq.trans ?_ (linearFormEquiv_homMk_comp G hG hA k (pointHom x) b)
  exact congrArg (linearFormEquiv G hG hA (k ≫ pointHom x)) (Over.OverMorphism.ext rfl)

/-- Every linear form is the linear form of a point of `𝐀(𝒢)`. -/
theorem exists_pointLinearForm_eq {T : BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.1)
    (l : (modulePullback B S hS (pointHom x)).obj G ⟶ structureModule (yonedaSpace B S hS T)) :
    ∃ a ha, pointLinearForm G hG hA x a ha = l := by
  let b := (linearFormEquiv G hG hA (pointHom x)).symm l
  refine ⟨b.left.hom, congrArg InducedCategory.Hom.hom (Over.w b), ?_⟩
  exact (linearFormEquiv G hG hA (pointHom x)).apply_symm_apply l

/-- A point of `𝐀(𝒢)` is determined by its linear form. -/
theorem eq_of_pointLinearForm_eq {T : BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.1)
    {a a' : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1}
    (ha : a ≫ (symmetricSpec G hG hA).obj.hom.hom = x)
    (ha' : a' ≫ (symmetricSpec G hG hA).obj.hom.hom = x)
    (h : pointLinearForm G hG hA x a ha = pointLinearForm G hG hA x a' ha') : a = a' :=
  congrArg (fun b : Over.mk (pointHom x) ⟶ (symmetricSpec G hG hA).obj ↦ b.left.hom)
    ((linearFormEquiv G hG hA (pointHom x)).injective h)

/-- The point of `𝐏(𝒢 ⊕ 𝒪_X)` over `x` attached to a linear form `ℓ` on `x^*𝒢`: the quotient
`(ℓ, 1)`. -/
def linearFormPoint {T : BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.1)
    (l : (modulePullback B S hS (pointHom x)).obj G ⟶ structureModule (yonedaSpace B S hS T)) :
    {u : yoneda.obj T ⟶ (relativeProjSymmetricAlgebra X (addUnit X.2 G) hE hb).1 //
      u ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom = x} :=
  (pointsEquivInvertibleQuotientClass X (addUnit X.2 G) hE hb T x).symm
    (Quotient.mk _ (addUnitQuotient (pointHom x) l))

/-- The restriction of the point `(ℓ, 1)` of `𝐏(𝒢 ⊕ 𝒪_X)`. -/
theorem map_comp_linearFormPoint {T T' : BigFppfOver B S hS} (h : T' ⟶ T)
    (x : yoneda.obj T ⟶ X.1)
    (l : (modulePullback B S hS (pointHom x)).obj G ⟶ structureModule (yonedaSpace B S hS T)) :
    yoneda.map h ≫ (linearFormPoint G hE hb x l).1 =
      (linearFormPoint G hE hb (yoneda.map h ≫ x) (linearFormPullback
        (ObjectProperty.homMk (yoneda.map h) : yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T)
          (pointHom x) l)).1 := by
  let u := linearFormPoint G hE hb x l
  have hu : (yoneda.map h ≫ u.1) ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom =
      yoneda.map h ≫ x := (Category.assoc _ _ _).trans (congrArg (yoneda.map h ≫ ·) u.2)
  suffices H : (⟨yoneda.map h ≫ u.1, hu⟩ : {v : yoneda.obj T' ⟶
      (relativeProjSymmetricAlgebra X (addUnit X.2 G) hE hb).1 //
        v ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom = yoneda.map h ≫ x}) =
      linearFormPoint G hE hb (yoneda.map h ≫ x) (linearFormPullback
        (ObjectProperty.homMk (yoneda.map h) : yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T)
          (pointHom x) l) from congrArg Subtype.val H
  refine (Equiv.eq_symm_apply _).2 ?_
  refine (pointsEquivInvertibleQuotientClass_natural X (addUnit X.2 G) hE hb x h u).trans ?_
  rw [show pointsEquivInvertibleQuotientClass X (addUnit X.2 G) hE hb T x u =
    Quotient.mk _ (addUnitQuotient (pointHom x) l) from Equiv.apply_symm_apply _ _,
    invertibleQuotientBaseChangeClass_mk]
  exact Quotient.sound (addUnitQuotient_baseChange _ (pointHom x) l)

/-- The point of `𝐏(𝒢 ⊕ 𝒪_X)` attached to a point of `𝐀(𝒢)`. -/
def pointToCompletion {T : BigFppfOver B S hS}
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1) :
    yoneda.obj T ⟶ (relativeProjSymmetricAlgebra X (addUnit X.2 G) hE hb).1 :=
  (linearFormPoint G hE hb (a ≫ (symmetricSpec G hG hA).obj.hom.hom)
    (pointLinearForm G hG hA _ a rfl)).1

/-- The point of `𝐏(𝒢 ⊕ 𝒪_X)` attached to a point of `𝐀(𝒢)` over `x`. -/
theorem pointToCompletion_eq {T : BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.1)
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1)
    (ha : a ≫ (symmetricSpec G hG hA).obj.hom.hom = x) :
    pointToCompletion G hG hA hE hb a =
      (linearFormPoint G hE hb x (pointLinearForm G hG hA x a ha)).1 := by
  subst ha
  rfl

/-- The point of `𝐏(𝒢 ⊕ 𝒪_X)` attached to a point of `𝐀(𝒢)` is natural in the point. -/
theorem map_comp_pointToCompletion {T T' : BigFppfOver B S hS} (h : T' ⟶ T)
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1) :
    yoneda.map h ≫ pointToCompletion G hG hA hE hb a =
      pointToCompletion G hG hA hE hb (yoneda.map h ≫ a) := by
  rw [pointToCompletion_eq G hG hA hE hb (yoneda.map h ≫ a ≫ (symmetricSpec G hG hA).obj.hom.hom)
    (yoneda.map h ≫ a) (Category.assoc _ _ _), pointLinearForm_comp G hG hA h _ a rfl]
  exact map_comp_linearFormPoint G hE hb h _ _

/-- **The morphism `𝐀(𝒢) ⟶ 𝐏(𝒢 ⊕ 𝒪_X)`**: a linear form `ℓ` goes to the quotient `(ℓ, 1)`. -/
def toCompletion : (symmetricSpec G hG hA).obj.left ⟶
    relativeProjSymmetricAlgebra X (addUnit X.2 G) hE hb :=
  ObjectProperty.homMk
    { app T := ↾fun s ↦ yonedaEquiv (pointToCompletion G hG hA hE hb (yonedaEquiv.symm s))
      naturality T T' h := by
        ext s
        refine (congrArg (fun a ↦ yonedaEquiv (pointToCompletion G hG hA hE hb a))
          (yonedaEquiv_symm_map h s)).trans ?_
        rw [← map_comp_pointToCompletion]
        exact (yonedaEquiv_naturality' _ h).symm }

/-- The morphism `𝐀(𝒢) ⟶ 𝐏(𝒢 ⊕ 𝒪_X)` on points. -/
theorem comp_toCompletion {T : BigFppfOver B S hS}
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1) :
    a ≫ (toCompletion G hG hA hE hb).hom = pointToCompletion G hG hA hE hb a := by
  apply yonedaEquiv.injective
  refine (yonedaEquiv_comp a _).trans ?_
  exact congrArg (fun b ↦ yonedaEquiv (pointToCompletion G hG hA hE hb b))
    (yonedaEquiv.symm_apply_apply a)

/-- The point of `𝐏(𝒢 ⊕ 𝒪_X)` attached to a point of `𝐀(𝒢)` lies over the same point of `X`. -/
theorem pointToCompletion_comp {T : BigFppfOver B S hS}
    (a : yoneda.obj T ⟶ (symmetricSpec G hG hA).obj.left.1) :
    pointToCompletion G hG hA hE hb a ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom =
      a ≫ (symmetricSpec G hG hA).obj.hom.hom :=
  (linearFormPoint G hE hb (a ≫ (symmetricSpec G hG hA).obj.hom.hom)
    (pointLinearForm G hG hA _ a rfl)).2

/-- **The points of `𝐏(𝒢 ⊕ 𝒪_X)` in `𝐀(𝒢)`** are the invertible quotients whose restriction to
`x^*𝒪_X` is an isomorphism. -/
theorem exists_comp_toCompletion_eq_iff {T : BigFppfOver B S hS} (x : yoneda.obj T ⟶ X.1)
    (p : {u : yoneda.obj T ⟶ (relativeProjSymmetricAlgebra X (addUnit X.2 G) hE hb).1 //
      u ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom = x})
    (Q : InvertibleQuotient (yonedaSpace B S hS T)
      ((modulePullback B S hS (pointHom x)).obj (addUnit X.2 G)))
    (hQ : pointsEquivInvertibleQuotientClass X (addUnit X.2 G) hE hb T x p = Quotient.mk _ Q) :
    (∃ a, a ≫ (toCompletion G hG hA hE hb).hom = p.1) ↔
      IsIso ((modulePullback B S hS (pointHom x)).map (addUnitInr X.2 G) ≫ Q.q) := by
  rw [← exists_addUnitQuotient_isEquivalent_iff]
  constructor
  · rintro ⟨a, ha⟩
    rw [comp_toCompletion] at ha
    have hx : a ≫ (symmetricSpec G hG hA).obj.hom.hom = x := by
      rw [← pointToCompletion_comp G hG hA hE hb, ha, p.2]
    have h : Quotient.mk (invertibleQuotientSetoid _ _)
        (addUnitQuotient (pointHom x) (pointLinearForm G hG hA x a hx)) = Quotient.mk _ Q := by
      rw [← hQ, ← Equiv.symm_apply_eq]
      exact Subtype.ext ((pointToCompletion_eq G hG hA hE hb x a hx).symm.trans ha)
    exact ⟨_, Quotient.exact h⟩
  · rintro ⟨l, hl⟩
    obtain ⟨a, ha, rfl⟩ := exists_pointLinearForm_eq G hG hA x l
    refine ⟨a, ?_⟩
    rw [comp_toCompletion, pointToCompletion_eq G hG hA hE hb x a ha]
    refine congrArg Subtype.val ((Equiv.symm_apply_eq _).2 ?_)
    exact (Quotient.sound hl).trans hQ.symm

/-- A map of invertible modules is an isomorphism after a further inverse image exactly when that
inverse image is surjective. -/
theorem isIso_map_comp_modulePullbackCompInv_iff (f : Z ⟶ Y) (x : Y ⟶ X)
    {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N) {L : Modules.{u, u} B S hS Y.1 Y.2}
    (q : (modulePullback B S hS x).obj N ⟶ L) (hM : IsInvertibleModule X M)
    (hL : IsInvertibleModule Y L) :
    IsIso ((modulePullback B S hS (f ≫ x)).map φ ≫ modulePullbackCompInv B S hS f x N ≫
      (modulePullback B S hS f).map q) ↔
      Epi ((modulePullback B S hS f).map ((modulePullback B S hS x).map φ ≫ q)) := by
  have h2 : IsIso (modulePullbackCompInv B S hS f x M) :=
    ((modulePullbackCompIso B S hS f x).app M).isIso_inv
  rw [← Category.assoc, map_comp_modulePullbackCompInv, Category.assoc, ← Functor.map_comp,
    isIso_comp_left_iff]
  refine ⟨fun h ↦ IsIso.epi_of_iso _, fun h ↦ ?_⟩
  exact isIso_of_epi_of_isInvertibleModule
    (isInvertibleModule_modulePullback f _ (isInvertibleModule_modulePullback x _ hM))
    (isInvertibleModule_modulePullback f _ hL) _

/-- The restriction to `𝒪_X` of the inverse image of an invertible quotient of `𝒢 ⊕ 𝒪_X` is an
isomorphism exactly when the inverse image of its restriction to `𝒪_X` is surjective. -/
theorem isIso_map_addUnitInr_comp_baseChange_iff (f : Z ⟶ Y) (x : Y ⟶ X)
    (Q : InvertibleQuotient Y ((modulePullback B S hS x).obj (addUnit X.2 G))) :
    IsIso ((modulePullback B S hS (f ≫ x)).map (addUnitInr X.2 G) ≫ (Q.baseChange f
      ((modulePullbackCompIso B S hS f x).app (addUnit X.2 G)).symm).q) ↔
      Epi ((modulePullback B S hS f).map
        ((modulePullback B S hS x).map (addUnitInr X.2 G) ≫ Q.q)) :=
  isIso_map_comp_modulePullbackCompInv_iff f x (addUnitInr X.2 G) Q.q
    (DCAG.SheafOfModules.isInvertible_unit _ _) Q.invertible

/-- The morphism `𝐀(𝒢) ⟶ 𝐏(𝒢 ⊕ 𝒪_X)` is a monomorphism. -/
theorem mono_toCompletion : Mono (toCompletion G hG hA hE hb).hom := by
  suffices ∀ T, Mono ((toCompletion G hG hA hE hb).hom.app T) from NatTrans.mono_of_mono_app _
  refine fun T ↦ (mono_iff_injective _).2 fun s s' h ↦ yonedaEquiv.symm.injective ?_
  have h' : pointToCompletion G hG hA hE hb (yonedaEquiv.symm s) =
      pointToCompletion G hG hA hE hb (yonedaEquiv.symm s') := yonedaEquiv.injective h
  have hx := (pointToCompletion_comp G hG hA hE hb (yonedaEquiv.symm s)).symm.trans
    ((congrArg (· ≫ _) h').trans (pointToCompletion_comp G hG hA hE hb (yonedaEquiv.symm s')))
  refine eq_of_pointLinearForm_eq G hG hA _ rfl hx.symm ?_
  rw [pointToCompletion_eq G hG hA hE hb _ _ rfl,
    pointToCompletion_eq G hG hA hE hb _ _ hx.symm] at h'
  exact eq_of_addUnitQuotient_isEquivalent _
    (Quotient.exact ((Equiv.symm _).injective (Subtype.ext h')))

/-- The restriction along `k` of a point of `𝐏(𝒢 ⊕ 𝒪_X)` is in `𝐀(𝒢)` exactly when the inverse image
along `k` of the restriction of the quotient to `𝒪_X` is surjective. -/
theorem exists_comp_toCompletion_eq_map_comp_iff {T T' : BigFppfOver B S hS} (k : T' ⟶ T)
    (x : yoneda.obj T ⟶ X.1)
    (p : {u : yoneda.obj T ⟶ (relativeProjSymmetricAlgebra X (addUnit X.2 G) hE hb).1 //
      u ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom = x})
    (Q : InvertibleQuotient (yonedaSpace B S hS T)
      ((modulePullback B S hS (pointHom x)).obj (addUnit X.2 G)))
    (hQ : pointsEquivInvertibleQuotientClass X (addUnit X.2 G) hE hb T x p = Quotient.mk _ Q) :
    (∃ a, a ≫ (toCompletion G hG hA hE hb).hom = yoneda.map k ≫ p.1) ↔
      Epi ((modulePullback B S hS (ObjectProperty.homMk (yoneda.map k) :
        yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T)).map
          ((modulePullback B S hS (pointHom x)).map (addUnitInr X.2 G) ≫ Q.q)) := by
  have hp := pointsEquivInvertibleQuotientClass_natural X (addUnit X.2 G) hE hb x k p
  rw [hQ, invertibleQuotientBaseChangeClass_mk] at hp
  have e₁ := exists_comp_toCompletion_eq_iff G hG hA hE hb (yoneda.map k ≫ x) _ _ hp
  have e₂ := isIso_map_addUnitInr_comp_baseChange_iff G (ObjectProperty.homMk (yoneda.map k) :
    yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T) (pointHom x) Q
  exact e₁.trans e₂

/-- The locus where a map of invertible modules on a scheme of the site is surjective is an open
subscheme (AxiomMath's `exists_factor_surjectivityLocus_iff`). -/
theorem exists_isOpenImmersion_forall_epi_iff {T : BigFppfOver B S hS}
    {M L : Modules.{u, u} B S hS (yonedaSpace B S hS T).1 (yonedaSpace B S hS T).2}
    (hM : IsInvertibleModule _ M) (hL : IsInvertibleModule _ L) (v : M ⟶ L) :
    ∃ (V : BigFppfOver B S hS) (s : V ⟶ T),
      MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u})
        (BigFppfOver.toScheme B S hS) s ∧ Mono s ∧ ∀ (T' : BigFppfOver B S hS) (k : T' ⟶ T),
          Epi ((modulePullback B S hS (ObjectProperty.homMk (yoneda.map k) :
            yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T)).map v) ↔ ∃ t : T' ⟶ V, t ≫ s = k := by
  have := isQuasicoherentOnSite_of_isInvertibleModule _ M hM
  have := isQuasicoherentOnSite_of_isInvertibleModule _ L hL
  have hft : SheafOfModules.IsFiniteTypeOnSite L := by
    have : L.IsFinitePresentationOnSite :=
      DCAG.SheafOfModules.isFinitePresentationOnSite_of_isInvertible
        (structureRingPresheaf_isSheaf B S hS _ _) L hL
    infer_instance
  obtain ⟨V, s, hs, hV⟩ := exists_isOpenImmersion_forall_factorsThrough_iff B S hS
    (surjectivityLocus v) (isOpenSubspace_surjectivityLocus v hft).2
  refine ⟨V, s, hs, (BigFppfOver.toScheme B S hS).mono_of_mono_map
    (AlgebraicGeometry.IsOpenImmersion.le_monomorphisms _ hs), fun T' k ↦ ?_⟩
  have e := (exists_factor_surjectivityLocus_iff v hft (yoneda.map k)).symm.trans (hV T' k).symm
  convert e

/-- **`𝐀(𝒢)` is open in `𝐏(𝒢 ⊕ 𝒪_X)`**: the morphism `ℓ ↦ (ℓ, 1)` is an open immersion. -/
theorem isOpenImmersion_toCompletion :
    IsOpenImmersion B S hS (toCompletion G hG hA hE hb).hom := by
  have := mono_toCompletion G hG hA hE hb
  refine MorphismProperty.presheaf_of_forall_exists_comp_eq_iff _ fun T p ↦ ?_
  let x : yoneda.obj T ⟶ X.1 := p ≫ (projectiveBundleπ X (addUnit X.2 G) hE hb).hom
  obtain ⟨Q, hQ⟩ := Quotient.exists_rep
    (pointsEquivInvertibleQuotientClass X (addUnit X.2 G) hE hb T x ⟨p, rfl⟩)
  obtain ⟨V, s, hs, hm, hV⟩ := exists_isOpenImmersion_forall_epi_iff
    (isInvertibleModule_modulePullback (pointHom x) (structureModule X)
      (DCAG.SheafOfModules.isInvertible_unit _ _)) Q.invertible
    ((modulePullback B S hS (pointHom x)).map (addUnitInr X.2 G) ≫ Q.q)
  exact ⟨V, s, hs, hm, fun T' k ↦ (exists_comp_toCompletion_eq_map_comp_iff G hG hA hE hb k x
    ⟨p, rfl⟩ Q hQ.symm).trans (hV T' k)⟩

/-- The morphism `𝐀(𝒢) ⟶ 𝐏(𝒢 ⊕ 𝒪_X)` is a morphism over `X`. -/
theorem toCompletion_comp :
    toCompletion G hG hA hE hb ≫ projectiveBundleπ X (addUnit X.2 G) hE hb =
      (symmetricSpec G hG hA).obj.hom := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun T ↦ ?_))
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  have h := pointToCompletion_comp G hG hA hE hb (yonedaEquiv.symm s)
  rw [← comp_toCompletion, Category.assoc] at h
  have h' := congrArg yonedaEquiv h
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  exact h'

end AlgebraicGeometry.Space

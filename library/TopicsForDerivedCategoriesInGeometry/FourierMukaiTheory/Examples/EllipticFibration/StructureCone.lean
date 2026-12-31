/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Characterizations

/-!
# The cone of `𝒪 ⟶ Rg_*𝒪` and its base change along a Tor independent square

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11
(`sec:autoequivalence`).  GL26 works with the cone `C_f` of the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` (Lemma 11.1, `lem:ideal_sheaf_relatively_perfect`) and with the ideal
sheaf `𝓘_{Δ_f} = C_f[-1]` of the diagonal (proof of Theorem 1.7,
`thm:elliptic_fibration_autoequivalence`), and with its base change (Proposition 11.4,
`prop:derived_pullback_ideal_sheaf`).  This file sets up these objects for an arbitrary morphism
`g : X ⟶ Y` of algebraic spaces and proves the base-change statement in that generality.

## Main definitions

* `structureUnit g : 𝒪_Y ⟶ Rg_*𝒪_X`: the unit of `Lg^* ⊣ Rg_*` at `𝒪_Y`, followed by
  `Rg_*(Lg^*𝒪_Y ≅ 𝒪_X)`;
* `structureCone g`: a cone of `structureUnit g`, with its distinguished triangle
  `𝒪_Y ⟶ Rg_*𝒪_X ⟶ structureCone g ⟶ 𝒪_Y[1]` (`structureConeTriangle_distinguished`).

## Main results

* `nonempty_pull_structureCone_iso`: for a cartesian square `g' ≫ f = f' ≫ g` of algebraic spaces
  with `f` quasi-compact and quasi-separated and `X`, `Y'` Tor independent over `Y`,
  `Lg^* C_f ≅ C_{f'}`.

## Implementation notes

### Remark on the cone

A cone of a morphism in a triangulated category is unique up to a non-unique isomorphism;
`structureCone g` is the one chosen by `Classical.choose`, and every statement about it here is
invariant under isomorphism.

## References

* [GL26] Lemma 11.1, Theorem 1.7, Proposition 11.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IP, 08IR, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace DCAG.IntegralTransform.Elliptic

open DCAG.BaseChange DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The unit `𝒪_Y ⟶ Rg_*𝒪_X` and its cone -/

section Cone

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- The existence of a distinguished triangle on `structureUnit g` (axiom TR1). -/
theorem exists_structureCone :
    ∃ (C : D B S hS Y) (v : (push g).obj (structureObj X) ⟶ C) (w : C ⟶ (structureObj Y)⟦(1 : ℤ)⟧),
      Triangle.mk (structureUnit g) v w ∈ distTriang (D B S hS Y) :=
  distinguished_cocone_triangle _

/-- **The cone `C_g` of `𝒪_Y ⟶ Rg_*𝒪_X`** (chosen; unique up to isomorphism). -/
def structureCone : D B S hS Y :=
  (exists_structureCone g).choose

/-- The second morphism `Rg_*𝒪_X ⟶ C_g` of the triangle of `C_g`. -/
def structureConeMor₂ : (push g).obj (structureObj X) ⟶ structureCone g :=
  (exists_structureCone g).choose_spec.choose

/-- The third morphism `C_g ⟶ 𝒪_Y[1]` of the triangle of `C_g`. -/
def structureConeMor₃ : structureCone g ⟶ (structureObj Y)⟦(1 : ℤ)⟧ :=
  (exists_structureCone g).choose_spec.choose_spec.choose

/-- The triangle `𝒪_Y ⟶ Rg_*𝒪_X ⟶ C_g ⟶ 𝒪_Y[1]`. -/
def structureConeTriangle : Triangle (D B S hS Y) :=
  Triangle.mk (structureUnit g) (structureConeMor₂ g) (structureConeMor₃ g)

/-- The triangle `𝒪_Y ⟶ Rg_*𝒪_X ⟶ structureCone g ⟶ 𝒪_Y[1]` is distinguished. -/
theorem structureConeTriangle_distinguished :
    structureConeTriangle g ∈ distTriang (D B S hS Y) :=
  (exists_structureCone g).choose_spec.choose_spec.choose_spec

/-- The triangle `𝒪_Y ⟶ Rg_*𝒪_X ⟶ C_g ⟶ 𝒪_Y[1]`, given by its three morphisms, is
distinguished. -/
theorem mk_structureUnit_distinguished :
    Triangle.mk (structureUnit g) (structureConeMor₂ g) (structureConeMor₃ g) ∈
      distTriang (D B S hS Y) :=
  structureConeTriangle_distinguished g

end Cone

/-! ### Base change of the unit -/

section Abstract

variable {A : Type*} {B' : Type*} {A' : Type*} {B'' : Type*} [Category* A] [Category* B']
  [Category* A'] [Category* B''] {Lf : A ⥤ B'} {Rf : B' ⥤ A} {Lf' : A' ⥤ B''} {Rf' : B'' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B' ⥤ B''} {Lc : A ⥤ B''}

/-- **The unit followed by the base change map** (for abstract adjunctions; Mathlib's
`unit_mateEquiv` for AxiomMath's `BaseChange.map`, the mate of `eg.hom ≫ ef.inv`): for `M`,
`Lg(η_M) ≫ BaseChange.map (Lf M) = η'_{Lg M} ≫ Rf'((eg.hom ≫ ef.inv)_M)`.  Proved here for
abstract categories, so that the kernel never unfolds the derived categories of the instance. -/
theorem unit_baseChangeMap (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc)
    (ef : Lf ⋙ Lg' ≅ Lc) (M : A) :
    Lg.map (adjf.unit.app M) ≫ DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef (Lf.obj M) =
      adjf'.unit.app (Lg.obj M) ≫ Rf'.map ((eg.hom ≫ ef.inv).app M) :=
  unit_mateEquiv adjf adjf' (DCAG.CategoryTheory.BaseChange.pullbackComparison eg ef) M

/-- `unit_baseChangeMap` for the transposes `a : M ⟶ Rf N` of `u : Lf M ⟶ N` and `a' : M' ⟶ Rf' N'`
of `u' : Lf' M' ⟶ N'`: the base change map at `N` carries `Lg a` to `a'`, when `u` and `u'` are
compatible with the comparison of the two composites of left adjoints. -/
theorem map_comp_baseChangeMap_comp (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc)
    (ef : Lf ⋙ Lg' ≅ Lc) {M : A} {N : B'} {M' : A'} {N' : B''} {u : Lf.obj M ⟶ N}
    {v : Lg.obj M ⟶ M'} {u' : Lf'.obj M' ⟶ N'} {v' : Lg'.obj N ⟶ N'} {a : M ⟶ Rf.obj N}
    {a' : M' ⟶ Rf'.obj N'} (ha : a = adjf.unit.app M ≫ Rf.map u)
    (ha' : a' = adjf'.unit.app M' ≫ Rf'.map u')
    (h : (eg.hom ≫ ef.inv).app M ≫ Lg'.map u ≫ v' = Lf'.map v ≫ u') :
    Lg.map a ≫ DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef N ≫ Rf'.map v' =
      v ≫ a' := by
  have hnat := DCAG.CategoryTheory.BaseChange.map_naturality adjf adjf' eg ef u
  have hunit := adjf'.unit.naturality v
  simp only [Functor.id_map, Functor.comp_map] at hunit
  rw [ha, ha', Functor.map_comp, Category.assoc, reassoc_of% hnat,
    reassoc_of% (unit_baseChangeMap adjf adjf' eg ef M), reassoc_of% hunit, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, h]

/-- For natural isomorphisms `c₁ : F₁ ≅ G`, `c₂ : F₂ ≅ G'` and `e : G' ≅ G`, morphisms out of
`F₁ M` and `F₂ M` which come from one morphism out of `G M` correspond under the comparison
`F₁ ≅ F₂`. -/
theorem hom_comp_trans_inv_app_comp {F₁ F₂ G G' : A ⥤ B''} (c₁ : F₁ ≅ G) (c₂ : F₂ ≅ G')
    (e : G' ≅ G) {M : A} {N : B''} {p : G.obj M ⟶ N} {p' : G'.obj M ⟶ N} {q₁ : F₁.obj M ⟶ N}
    {q₂ : F₂.obj M ⟶ N} (h₁ : c₁.hom.app M ≫ p = q₁) (h₂ : c₂.hom.app M ≫ p' = q₂)
    (he : e.hom.app M ≫ p = p') : (c₁.hom ≫ (c₂ ≪≫ e).inv).app M ≫ q₂ = q₁ := by
  subst h₁ h₂ he
  simp

end Abstract

section BaseChange

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- Transport of `L(-)^*𝒪 ≅ 𝒪` along an equality of morphisms. -/
theorem eqToHom_app_pullStructureIso {h h' : X' ⟶ Y} (e : h = h') :
    (eqToHom (congrArg (fun f ↦ pull f) e)).app (structureObj Y) ≫ (pullStructureIso h').hom =
      (pullStructureIso h).hom := by
  subst e
  simp

/-- **The units commute with base change**: for a commutative square `g' ≫ f = f' ≫ g`, the
square formed by `Lg^*` of the unit `𝒪_Y ⟶ Rf_*𝒪_X`, the unit `𝒪_{Y'} ⟶ Rf'_*𝒪_{X'}`,
`Lg^*𝒪_Y ≅ 𝒪_{Y'}` and the base change map followed by `Rf'_*(L(g')^*𝒪_X ≅ 𝒪_{X'})` commutes.
From Mathlib's `unit_mateEquiv` and AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp` (Stacks 0D6D at
`𝒪`). -/
theorem structureUnit_baseChange (w : g' ≫ f = f' ≫ g) :
    (pull g).map (structureUnit f) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w (structureObj X) ≫
          (push f').map (pullStructureIso g').hom =
      (pullStructureIso g).hom ≫ structureUnit f' := by
  have he : (eqToIso (congrArg (fun f ↦ pull f) w)).hom.app (structureObj Y) ≫
      (pullStructureIso (f' ≫ g)).hom = (pullStructureIso (g' ≫ f)).hom := by
    rw [eqToIso.hom, eqToHom_app_pullStructureIso w]
  -- the composition isomorphisms as variables: with `let` the kernel unfolds them
  obtain ⟨c₁, hc₁⟩ : ∃ c : pull g ⋙ pull f' ≅ pull (f' ≫ g),
    c = smallEtaleDerivedModulePullbackCompIso B S hS f' g := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : pull f ⋙ pull g' ≅ pull (g' ≫ f),
    c = smallEtaleDerivedModulePullbackCompIso B S hS g' f := ⟨_, rfl⟩
  have hmap : smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w (structureObj X) =
      DCAG.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f') c₁
        (c₂ ≪≫ eqToIso (congrArg (fun f ↦ pull f) w)) (structureObj X) := by
    subst hc₁ hc₂
    rw [pullPushAdj_eq, pullPushAdj_eq]
    rfl
  -- the unit compatibilities of `L(-)^*𝒪 ≅ 𝒪` with the two composition isomorphisms
  have h₁ : c₁.hom.app (structureObj Y) ≫ (pullStructureIso (f' ≫ g)).hom =
      (pull f').map (pullStructureIso g).hom ≫ (pullStructureIso f').hom := by
    subst hc₁
    exact smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp f' g
  have h₂ : c₂.hom.app (structureObj Y) ≫ (pullStructureIso (g' ≫ f)).hom =
      (pull g').map (pullStructureIso f).hom ≫ (pullStructureIso g').hom := by
    subst hc₂
    exact smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp g' f
  rw [hmap]
  exact map_comp_baseChangeMap_comp (pullPushAdj f) (pullPushAdj f') c₁ _
    (IntegralTransform.Elliptic.structureUnit_eq f) (IntegralTransform.Elliptic.structureUnit_eq f')
    (hom_comp_trans_inv_app_comp c₁ c₂ _ h₁ h₂ he)

/-- `Lg^*` maps the triangle of `C_f` to a distinguished triangle (`Lg^*` is exact, AxiomMath's
instance `isTriangulated_smallEtaleDerivedModulePullback`). -/
theorem pull_structureConeTriangle_distinguished (f : X ⟶ Y) (g : Y' ⟶ Y) :
    (pull g).mapTriangle.obj (structureConeTriangle f) ∈ distTriang (D B S hS Y') :=
  (pull g).map_distinguished _ (structureConeTriangle_distinguished f)

/-- **Base change of the cone of `𝒪 ⟶ Rf_*𝒪` along a Tor independent square**: for a cartesian
square `g' ≫ f = f' ≫ g` of algebraic spaces with `f` quasi-compact and quasi-separated and `X`,
`Y'` Tor independent over `Y` (Stacks 08IP), `Lg^* C_f ≅ C_{f'}`.  The proof uses Stacks 08IR
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`) and
`smallEtaleDerivedModulePullbackCompIso_hom_app_unit_comp`.  (Module docstring, "Proof".) -/
theorem nonempty_pull_structureCone_iso
    (sq : IsPullback g' f' f g) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom) :
    Nonempty ((pull g).obj (structureCone f) ≅ structureCone f') := by
  have hθ := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq hqc hqs hTor _
    (Dqc_structureObj X)
  let e₂ : (pull g).obj ((push f).obj (structureObj X)) ≅ (push f').obj (structureObj X') :=
    asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w (structureObj X)) ≪≫
      (push f').mapIso (pullStructureIso g')
  let e : Arrow.mk ((pull g).mapTriangle.obj (structureConeTriangle f)).mor₁ ≅
      Arrow.mk (structureConeTriangle f').mor₁ :=
    Arrow.isoMk (pullStructureIso g) e₂ (structureUnit_baseChange sq.w).symm
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _
    (pull_structureConeTriangle_distinguished f g) (structureConeTriangle_distinguished f') e
  exact ⟨Triangle.π₃.mapIso e'⟩

end BaseChange

end DCAG.Examples.Elliptic

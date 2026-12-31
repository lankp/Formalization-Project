/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# The derived pullback on endomorphisms of the structure sheaf

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`).

For a morphism `g : X ⟶ Y` of algebraic spaces, the derived pullback `Lg^*`, read on `𝒪[0]` through
`Lg^*𝒪_Y[0] ≅ 𝒪_X[0]` (`pullStructureIso`), is the pullback of modules `g^*`, read on `𝒪` through
`g^*𝒪_Y ≅ 𝒪_X` (AxiomMath's `pullbackModulesObjUnitIso`): `conj_pull_single_map`.

## Main results

* `DCAG.Examples.Elliptic.conj_map_eq`: conjugating a functor by an identification natural
  at one map: if `η : L(sY uY) ≅ sX(P uY)` commutes with `L(sY s₀)` and `sX(P s₀)`, and `ε` is `η`
  followed by `sX ν`, then conjugating `L(sY s₀)` by `ε` is `sX(ν⁻¹ ≫ P s₀ ≫ ν)`.
* `DCAG.Examples.Elliptic.map_comp_hom_eq`: naturality at one map of a composite
  identification: `L(sY u) ≅ sX(P u)`, built from `sY ≅ cY ⋙ QY`, an identification `fl : L(QY(cY
  u)) ≅ QX(PC(cY u))` natural at `s₀`, an isomorphism `cY ⋙ PC ≅ P ⋙ cX` and `sX ≅ cX ⋙ QX` (for
  the derived pullback: the single functors through `Q`, `flatPullbackIso`, and the degreewise
  pullback of single complexes).
* `DCAG.Examples.Elliptic.conj_eq_of_comp_transpose`: conjugation through the transpose of
  an isomorphism: for an adjunction `L ⊣ R`, an isomorphism `ν : uX ≅ L uY` whose inverse is `P`,
  and endomorphisms `s₀` of `uY`, `m` of `uX`, if `s₀ ≫ v = v ≫ R m` for the transpose `v` of `P`,
  then `ν ≫ L s₀ ≫ ν⁻¹ = m`.
* `DCAG.Examples.Elliptic.conj_pull_single_map`: `Lg^*` on endomorphisms of `𝒪[0]` is
  `g^*`: for an endomorphism `s₀` of the unit module `𝒪_Y`, `Lg^*(s₀[0])`, conjugated by
  `Lg^*𝒪_Y[0] ≅ 𝒪_X[0]` (`pullStructureIso`), is `(ν ≫ g^*s₀ ≫ ν⁻¹)[0]` with `ν : 𝒪_X ≅ g^*𝒪_Y`
  (AxiomMath's `pullbackModulesObjUnitIso`).
* `DCAG.Examples.Elliptic.exists_eq_pull_map_of_forall_exists_comp_unitStructureMap`:
  endomorphisms of `𝒪_X` are pullbacks when the structure map generates the global functions: let
  `g : X ⟶ Y` be a morphism of algebraic spaces and `g^♯ : 𝒪_Y ⟶ g_*𝒪_X` its structure map
  (AxiomMath's `RingedToposHom.unitStructureMap`); if every endomorphism `m` of the unit module
  `𝒪_X` satisfies `s₀ ≫ g^♯ = g^♯ ≫ g_*(m)` for an endomorphism `s₀` of `𝒪_Y`, then every
  endomorphism `t` of `𝒪_X` in `D(𝒪_X)` is `Lg^*s` for an endomorphism `s` of `𝒪_Y`, up to
  `Lg^*𝒪_Y ≅ 𝒪_X`.

## Implementation notes

The proof uses AxiomMath's `derivedPullbackUnitIsoGeneral` and `flatPullbackIso_naturality`.

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 06YY.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace DCAG.IntegralTransform.Elliptic

open DCAG.IntegralTransform

section Abstract

variable {DY DX AY AX : Type*} [Category DY] [Category DX] [Category AY] [Category AX]

/-- **Conjugating a functor by an identification natural at one map.**  If `η : L(sY uY) ≅ sX(P uY)`
commutes with `L(sY s₀)` and `sX(P s₀)`, and `ε` is `η` followed by `sX ν`, then conjugating
`L(sY s₀)` by `ε` is `sX(ν⁻¹ ≫ P s₀ ≫ ν)`. -/
theorem conj_map_eq (L : DY ⥤ DX) (sY : AY ⥤ DY) (sX : AX ⥤ DX) (P : AY ⥤ AX) {uY : AY}
    {uX : AX} (η : L.obj (sY.obj uY) ≅ sX.obj (P.obj uY)) (ν : P.obj uY ≅ uX)
    (ε : L.obj (sY.obj uY) ≅ sX.obj uX) (hε : ε.hom = η.hom ≫ sX.map ν.hom) (s₀ : uY ⟶ uY)
    (hnat : L.map (sY.map s₀) ≫ η.hom = η.hom ≫ sX.map (P.map s₀)) :
    ε.inv ≫ L.map (sY.map s₀) ≫ ε.hom = sX.map (ν.inv ≫ P.map s₀ ≫ ν.hom) := by
  have hε' : ε = η ≪≫ sX.mapIso ν := Iso.ext hε
  subst hε'
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    Category.assoc, Functor.map_comp]
  rw [reassoc_of% hnat, Iso.inv_hom_id_assoc]

/-- **Naturality at one map of a composite identification** `L(sY u) ≅ sX(P u)`, built from
`sY ≅ cY ⋙ QY`, an identification `fl : L(QY(cY u)) ≅ QX(PC(cY u))` natural at `s₀`, an
isomorphism `cY ⋙ PC ≅ P ⋙ cX` and `sX ≅ cX ⋙ QX` (for the derived pullback: the single
functors through `Q`, `flatPullbackIso`, and the degreewise pullback of single complexes). -/
theorem map_comp_hom_eq {A A' C C' : Type*} [Category A] [Category A'] [Category C]
    [Category C'] (L : DY ⥤ DX) (sY : A ⥤ DY) (cY : A ⥤ C) (QY : C ⥤ DY) (eY : sY ≅ cY ⋙ QY)
    (sX : A' ⥤ DX) (cX : A' ⥤ C') (QX : C' ⥤ DX) (eX : sX ≅ cX ⋙ QX) (P : A ⥤ A')
    (PC : C ⥤ C') (m : cY ⋙ PC ≅ P ⋙ cX) {u : A}
    (fl : L.obj (QY.obj (cY.obj u)) ≅ QX.obj (PC.obj (cY.obj u))) (s₀ : u ⟶ u)
    (hfl : L.map (QY.map (cY.map s₀)) ≫ fl.hom = fl.hom ≫ QX.map (PC.map (cY.map s₀))) :
    L.map (sY.map s₀) ≫ (L.mapIso (eY.app u) ≪≫ fl ≪≫ QX.mapIso (m.app u) ≪≫
        (eX.app (P.obj u)).symm).hom =
      (L.mapIso (eY.app u) ≪≫ fl ≪≫ QX.mapIso (m.app u) ≪≫ (eX.app (P.obj u)).symm).hom ≫
        sX.map (P.map s₀) := by
  have h1 := eY.hom.naturality s₀
  have h3 := m.hom.naturality s₀
  have h4 := eX.inv.naturality (P.map s₀)
  simp only [Functor.comp_map] at h1 h3 h4
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [← Functor.map_comp_assoc, h1, Functor.map_comp, Category.assoc, reassoc_of% hfl,
    ← Functor.map_comp_assoc, h3, Functor.map_comp, Category.assoc, h4]

/-- **Conjugation through the transpose of an isomorphism**: for an adjunction `L ⊣ R`, an
isomorphism `ν : uX ≅ L uY` whose inverse is `P`, and endomorphisms `s₀` of `uY`, `m` of `uX`, if
`s₀ ≫ v = v ≫ R m` for the transpose `v` of `P`, then `ν ≫ L s₀ ≫ ν⁻¹ = m`. -/
theorem conj_eq_of_comp_transpose {L : AY ⥤ AX} {R : AX ⥤ AY} (adj : L ⊣ R) {uY : AY} {uX : AX}
    (ν : uX ≅ L.obj uY) (P : L.obj uY ⟶ uX) (hP : ν.hom ≫ P = 𝟙 uX) (s₀ : uY ⟶ uY)
    (m : uX ⟶ uX) (h : s₀ ≫ adj.homEquiv _ _ P = adj.homEquiv _ _ P ≫ R.map m) :
    ν.hom ≫ L.map s₀ ≫ ν.inv = m := by
  have hP' : P = ν.inv := by rw [← Category.id_comp P, ← ν.inv_hom_id, Category.assoc, hP,
    Category.comp_id]
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right] at h
  have h' := (adj.homEquiv _ _).injective h
  rw [hP'] at h'
  rw [h', Iso.hom_inv_id_assoc]

end Abstract

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] smallEtale_hasSheafCompose_forget_ringCat
  smallEtale_hasSheafCompose_forget₂_commRingCat smallEtale_hasSheafCompose_forget_addCommGrpCat
  smallEtale_hasWeakSheafify_addCommGrpCat smallEtale_wEqualsLocallyBijective_addCommGrpCat
  smallEtale_hasSheafify_addCommGrpCat

open DCAG.Cohomology.DerivedPullbackOfToposHom in
/-- **`Lg^*` on endomorphisms of `𝒪[0]` is `g^*`**: for an endomorphism `s₀` of the unit module
`𝒪_Y`, `Lg^*(s₀[0])`, conjugated by `Lg^*𝒪_Y[0] ≅ 𝒪_X[0]` (`pullStructureIso`), is
`(ν ≫ g^*s₀ ≫ ν⁻¹)[0]` with `ν : 𝒪_X ≅ g^*𝒪_Y` (AxiomMath's `pullbackModulesObjUnitIso`). -/
theorem conj_pull_single_map {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (s₀ : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y) ⟶ SheafOfModules.unit _) :
    (pullStructureIso g).inv ≫ (pull g).map ((DerivedCategory.singleFunctor _ 0).map s₀) ≫
        (pullStructureIso g).hom =
      (DerivedCategory.singleFunctor _ 0).map
        ((DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
            (smallEtaleRingedToposHom B S hS g).toModulesHom).hom ≫
          (smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules.map s₀ ≫
          (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso
            (smallEtaleRingedToposHom B S hS g).toModulesHom).inv) := by
  let φ := smallEtaleRingedToposHom B S hS g
  let K := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    (SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS Y).O))
  have hK := DCAG.SheafOfModules.isKFlat_single_unit (smallEtaleRingedTopos B S hS Y).O
  have hfl := fun j : ℤ ↦ isFlat_single_unit_X (Y := smallEtaleRingedTopos B S hS Y) j
  let η := (pull g).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _) ≪≫
    flatPullbackIso φ K hK hfl ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      φ.toModulesHom.pullbackModules (ComplexShape.up ℤ) 0).app _) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm
  refine conj_map_eq (pull g) (DerivedCategory.singleFunctor _ 0)
    (DerivedCategory.singleFunctor _ 0) φ.toModulesHom.pullbackModules η
    (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso φ.toModulesHom).symm
    (pullStructureIso g) ?_ s₀ ?_
  · refine (derivedPullbackUnitIsoGeneral_hom φ).trans ?_
    simp only [η, pullbackSingleUnitIso, DerivedCategory.singleFunctorIsoCompQ, Iso.app_hom,
      Iso.app_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Iso.trans_hom,
      Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    refine Eq.trans ?_ (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _).symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (Category.id_comp _).symm
  · exact map_comp_hom_eq (pull g) (DerivedCategory.singleFunctor _ 0)
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) DerivedCategory.Q
      (DerivedCategory.singleFunctorIsoCompQ _ 0) (DerivedCategory.singleFunctor _ 0)
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0) DerivedCategory.Q
      (DerivedCategory.singleFunctorIsoCompQ _ 0) φ.toModulesHom.pullbackModules
      (φ.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomologicalComplex.singleMapHomologicalComplex φ.toModulesHom.pullbackModules
        (ComplexShape.up ℤ) 0) (flatPullbackIso φ K hK hfl) s₀
      (flatPullbackIso_naturality φ ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map s₀)
        hK hK hfl hfl)

section EndPullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Endomorphisms of `𝒪_X` are pullbacks when the structure map generates the global
functions**: let `g : X ⟶ Y` be a morphism of algebraic spaces and `g^♯ : 𝒪_Y ⟶ g_*𝒪_X` its
structure map (AxiomMath's `RingedToposHom.unitStructureMap`).  If every endomorphism `m` of the
unit module `𝒪_X` satisfies `s₀ ≫ g^♯ = g^♯ ≫ g_*(m)` for an endomorphism `s₀` of `𝒪_Y`, then every
endomorphism `t` of `𝒪_X` in `D(𝒪_X)` is `Lg^*s` for an endomorphism `s` of `𝒪_Y`, up to
`Lg^*𝒪_Y ≅ 𝒪_X`.  An endomorphism `t` of `𝒪_X[0]` is `m[0]`; with `s₀` as in the hypothesis,
`m = ν ≫ g^*s₀ ≫ ν⁻¹` (`conj_eq_of_comp_transpose`, `g^♯` being the transpose of `g^*𝒪 ≅ 𝒪`), and
this is `Lg^*(s₀[0])` read through `pullStructureIso` (`conj_pull_single_map`). -/
theorem exists_eq_pull_map_of_forall_exists_comp_unitStructureMap {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y)
    (h : ∀ m : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X) ⟶
        SheafOfModules.unit _,
      ∃ s₀ : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y) ⟶
          SheafOfModules.unit _,
        s₀ ≫ RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g) =
          RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS g) ≫
            (smallEtaleRingedToposHom B S hS g).pushforwardModules.map m)
    (t : structureObj X ⟶ structureObj X) :
    ∃ s : structureObj Y ⟶ structureObj Y,
      t = (pullStructureIso g).inv ≫ (pull g).map s ≫ (pullStructureIso g).hom := by
  let φ := smallEtaleRingedToposHom B S hS g
  obtain ⟨m, rfl⟩ := (DerivedCategory.singleFunctor
    (Space.Modules.{u, u} B S hS X.1 X.2) 0).map_surjective t
  obtain ⟨s₀, hs₀⟩ := h m
  have hm := conj_eq_of_comp_transpose (RingedToposHom.pullbackAdjPushforwardModules φ)
    (DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso φ.toModulesHom)
    (RingedToposHom.pullbackUnitStructureMap φ)
    (RingedToposHom.pullbackModulesObjUnitIso_hom_comp_pullbackUnitStructureMap φ) s₀ m
    ((congrArg (s₀ ≫ ·) (RingedToposHom.homEquiv_pullbackUnitStructureMap φ)).trans
      (hs₀.trans (congrArg (· ≫ φ.pushforwardModules.map m)
        (RingedToposHom.homEquiv_pullbackUnitStructureMap φ).symm)))
  exact ⟨(DerivedCategory.singleFunctor _ 0).map s₀,
    ((congrArg (DerivedCategory.singleFunctor _ 0).map hm).symm.trans
      (conj_pull_single_map g s₀).symm)⟩

end EndPullback

end DCAG.Examples.Elliptic

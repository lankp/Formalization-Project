/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Preliminaries.HomologicalAlgebra.ShortComplex.ModuleCat

/-!
# The degree zero homology of a functor applied to a projective resolution

For a projective resolution `P` of `X` and an additive functor `F`, the augmentation induces a
morphism `H₀(F P) ⟶ F X`, which is an isomorphism when `F` is right exact (Mathlib's
`CategoryTheory.ProjectiveResolution.fromLeftDerivedZero'`).  This file records it as a morphism
from the homology and proves that it is natural in the functor `F`.

## Main definitions

* `CategoryTheory.ProjectiveResolution.homologyZeroToObj`: the morphism `H₀(F P) ⟶ F X`.
* `CategoryTheory.ProjectiveResolution.mapHomologyIsoLeftDerivedObj`: for an isomorphism of
  complexes `T P ≅ F K` with `F` exact, the isomorphism `F (Hₙ K) ≅ (Lₙ T) X`.

## Main results

* `CategoryTheory.ProjectiveResolution.homologyπ_comp_homologyZeroToObj`: on cycles it is
  `F` applied to the augmentation.
* `CategoryTheory.ProjectiveResolution.homologyMap_comp_homologyZeroToObj`: naturality in `F`.
* `CategoryTheory.ProjectiveResolution.homologyZeroToObj_moduleCatHomologyClass`: for a functor
  to modules, its value on the class of an element.
* `CategoryTheory.ProjectiveResolution.map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom`,
  `CategoryTheory.ProjectiveResolution.map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_of_lift`:
  compatibility with endomorphisms of `T` and of `X`.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace CategoryTheory.ProjectiveResolution

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] {X : C}
  (P : ProjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- For a projective resolution `P` of `X` and an additive functor `F`, the canonical morphism
from the homology in degree `0` of `F` applied to `P` to `F X`, induced by the augmentation. -/
noncomputable def homologyZeroToObj :
    ((F.mapHomologicalComplex _).obj P.complex).homology 0 ⟶ F.obj X :=
  ((F.mapHomologicalComplex _).obj P.complex).homologyι 0 ≫ P.fromLeftDerivedZero' F

/-- For `F` right exact, the morphism `H₀(F P) ⟶ F X` is an isomorphism. -/
instance instIsIsoHomologyZeroToObj [PreservesFiniteColimits F] : IsIso (P.homologyZeroToObj F) :=
  inferInstanceAs (IsIso (((F.mapHomologicalComplex _).obj P.complex).homologyι 0 ≫
    P.fromLeftDerivedZero' F))

/-- For a projective resolution `P` of `X`, the composite of the projection from the cycles of
degree `0` of $F(P)$ to $H_0(F(P))$ with the morphism $H_0(F(P))\to F(X)$ is the inclusion of the
cycles in $F(P_0)$ followed by `F` of the augmentation $P_0\to X$. -/
@[reassoc]
lemma homologyπ_comp_homologyZeroToObj :
    ((F.mapHomologicalComplex _).obj P.complex).homologyπ 0 ≫ P.homologyZeroToObj F =
      ((F.mapHomologicalComplex _).obj P.complex).iCycles 0 ≫ F.map (P.π.f 0) :=
  (HomologicalComplex.homology_π_ι_assoc ..).trans
    (congrArg (_ ≫ ·) (pOpcycles_comp_fromLeftDerivedZero' P F))

/-- The morphism `P.fromLeftDerivedZero' F` is natural in the functor `F`. -/
lemma opcyclesMap_comp_fromLeftDerivedZero' {G : C ⥤ D} [G.Additive] (α : F ⟶ G) :
    HomologicalComplex.opcyclesMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) 0 ≫
      P.fromLeftDerivedZero' G = P.fromLeftDerivedZero' F ≫ α.app X := by
  simp only [← cancel_epi (HomologicalComplex.pOpcycles _ _),
    HomologicalComplex.p_opcyclesMap_assoc, pOpcycles_comp_fromLeftDerivedZero',
    pOpcycles_comp_fromLeftDerivedZero'_assoc, NatTrans.mapHomologicalComplex_app_f]
  exact (α.naturality (P.π.f 0)).symm

/-- The morphism `H₀(F P) ⟶ F X` is natural in the functor `F`. -/
@[reassoc]
lemma homologyMap_comp_homologyZeroToObj {G : C ⥤ D} [G.Additive] (α : F ⟶ G) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) 0 ≫
      P.homologyZeroToObj G = P.homologyZeroToObj F ≫ α.app X :=
  (HomologicalComplex.homologyι_naturality_assoc ..).trans
    ((congrArg (_ ≫ ·) (P.opcyclesMap_comp_fromLeftDerivedZero' F α)).trans (assoc _ _ _).symm)

/-- An endomorphism of a projective resolution `P` of `X` lifting `g : X ⟶ X` is sent by an exact
functor `F` preserving projective objects to a lift of `F g`. -/
lemma mapHomologicalComplex_map_f_zero_comp_π (P : ProjectiveResolution X)
    (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {φ : P.complex ⟶ P.complex} {g : X ⟶ X}
    (h : φ.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ g) :
    ((F.mapHomologicalComplex _).map φ).f 0 ≫ (F.mapProjectiveResolution P).π.f 0 =
      (F.mapProjectiveResolution P).π.f 0 ≫ F.map g := by
  have : (F.mapProjectiveResolution P).π.f 0 = F.map (P.π.f 0) := by
    simp [Functor.mapProjectiveResolution]
  rw [this]
  exact (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))

section HomologyIso

variable {C D B : Type*} [Category* C] [Category* D] [Category* B] [Abelian C] [Abelian D]
  [Abelian B] [HasProjectiveResolutions C] {X : C} (P : ProjectiveResolution X) {T : C ⥤ D}
  [T.Additive] {F : B ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {K : ChainComplex B ℕ}
  (e : (T.mapHomologicalComplex _).obj P.complex ≅ (F.mapHomologicalComplex _).obj K)

/-- Let `P` be a projective resolution of `X`, let `T` be an additive functor and `F` an exact
functor.  An isomorphism between the complexes `T P` and `F K` induces an isomorphism between
`F (Hₙ K)` and the value at `X` of the `n`-th left derived functor of `T`. -/
noncomputable def mapHomologyIsoLeftDerivedObj (n : ℕ) :
    F.obj (K.homology n) ≅ (T.leftDerived n).obj X :=
  ((K.sc n).mapHomologyIso F).symm ≪≫ (HomologicalComplex.homologyMapIso e n).symm ≪≫
    (P.isoLeftDerivedObj T n).symm

/-- The isomorphism `F (Hₙ K) ≅ Lₙ T (X)` is the composite of `F (Hₙ K) ≅ Hₙ (F K)`, the inverse of
`Hₙ (e)` and `Hₙ (T P) ≅ Lₙ T (X)`. -/
lemma mapHomologyIsoLeftDerivedObj_hom (n : ℕ) : (P.mapHomologyIsoLeftDerivedObj e n).hom =
    ((K.sc n).mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap e.inv n ≫
      (P.isoLeftDerivedObj T n).inv :=
  rfl

variable {e}

/-- The diagram chase in the proof of
`map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom_of_comp`. -/
private lemma mapHomologyIsoLeftDerivedObj_diagram {𝒟 : Type*} [Category* 𝒟] {A₁ A₂ A₃ A₄ : 𝒟}
    (a : A₁ ⟶ A₁) (m : A₁ ⟶ A₂) (c : A₂ ⟶ A₂) (i : A₂ ⟶ A₃) (b : A₃ ⟶ A₃) (d : A₃ ⟶ A₄)
    (f : A₄ ⟶ A₄) (w₁ : a ≫ m = m ≫ c) (w₂ : c ≫ i = i ≫ b) (w₃ : b ≫ d = d ≫ f) :
    a ≫ m ≫ i ≫ d = (m ≫ i ≫ d) ≫ f := by
  simp only [assoc, ← w₃, reassoc_of% w₁, reassoc_of% w₂]

/-- The isomorphism `mapHomologyIsoLeftDerivedObj` is compatible with an endomorphism `φ` of `K` and
an endomorphism `f` of the left derived functor at `X` which both correspond to an endomorphism `ψ`
of `T P`. -/
lemma map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom_of_comp {φ : K ⟶ K} {n : ℕ}
    {ψ : (T.mapHomologicalComplex _).obj P.complex ⟶ (T.mapHomologicalComplex _).obj P.complex}
    (h : ψ ≫ e.hom = e.hom ≫ (F.mapHomologicalComplex _).map φ)
    {f : (T.leftDerived n).obj X ⟶ (T.leftDerived n).obj X}
    (hf : HomologicalComplex.homologyMap ψ n ≫ (P.isoLeftDerivedObj T n).inv =
      (P.isoLeftDerivedObj T n).inv ≫ f) :
    F.map (HomologicalComplex.homologyMap φ n) ≫ (P.mapHomologyIsoLeftDerivedObj e n).hom =
      (P.mapHomologyIsoLeftDerivedObj e n).hom ≫ f := by
  have h₁ := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor B _ n).map φ) F
  have h₂ : (F.mapHomologicalComplex _).map φ ≫ e.inv = e.inv ≫ ψ := by
    rw [Iso.comp_inv_eq, assoc, h, e.inv_hom_id_assoc]
  have h₃ : HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) n ≫
      HomologicalComplex.homologyMap e.inv n =
        HomologicalComplex.homologyMap e.inv n ≫ HomologicalComplex.homologyMap ψ n := by
    rw [← HomologicalComplex.homologyMap_comp, h₂, HomologicalComplex.homologyMap_comp]
  exact mapHomologyIsoLeftDerivedObj_diagram _ _ _ _ _ _ _ h₁ h₃ hf

/-- The isomorphism `mapHomologyIsoLeftDerivedObj` is compatible with an endomorphism of `T` and an
endomorphism of `K` which correspond to each other. -/
lemma map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom {φ : K ⟶ K} (α : T ⟶ T)
    (h : (NatTrans.mapHomologicalComplex α _).app P.complex ≫ e.hom =
      e.hom ≫ (F.mapHomologicalComplex _).map φ) (n : ℕ) :
    F.map (HomologicalComplex.homologyMap φ n) ≫ (P.mapHomologyIsoLeftDerivedObj e n).hom =
      (P.mapHomologyIsoLeftDerivedObj e n).hom ≫ (NatTrans.leftDerived α n).app X :=
  P.map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom_of_comp h
    ((Iso.inv_hom_id_assoc _ _).symm.trans (congrArg (_ ≫ ·) (P.leftDerived_app_eq α n)).symm)

/-- The isomorphism `mapHomologyIsoLeftDerivedObj` is compatible with an endomorphism of `X`, lifted
to the resolution, and an endomorphism of `K` which correspond to each other. -/
lemma map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_of_lift {φ : K ⟶ K} (f : X ⟶ X)
    (χ : P.complex ⟶ P.complex) (hχ : χ.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ f)
    (h : (T.mapHomologicalComplex _).map χ ≫ e.hom = e.hom ≫ (F.mapHomologicalComplex _).map φ)
    (n : ℕ) :
    F.map (HomologicalComplex.homologyMap φ n) ≫ (P.mapHomologyIsoLeftDerivedObj e n).hom =
      (P.mapHomologyIsoLeftDerivedObj e n).hom ≫ (T.leftDerived n).map f :=
  P.map_homologyMap_comp_mapHomologyIsoLeftDerivedObj_hom_of_comp h
    (isoLeftDerivedObj_inv_naturality f P P χ hχ T n).symm

end HomologyIso

end CategoryTheory.ProjectiveResolution

universe v u

namespace CategoryTheory.ProjectiveResolution

variable {A : Type u} [Ring A] {D : Type*} [Category D] [Abelian D] {X : D}
  (P : ProjectiveResolution X) (F : D ⥤ ModuleCat.{v} A) [F.Additive]

/-- For a functor `F` to modules, the morphism `H₀(F P) ⟶ F X` sends the class of `x` to the
image of `x` under `F` applied to the augmentation. -/
lemma homologyZeroToObj_moduleCatHomologyClass
    (x : LinearMap.ker (((F.mapHomologicalComplex _).obj P.complex).d 0 0).hom) :
    P.homologyZeroToObj F
        (((F.mapHomologicalComplex _).obj P.complex).moduleCatHomologyClass 1 0 0
          (by simp) (by simp) x) = F.map (P.π.f 0) x.1 := by
  rw [((F.mapHomologicalComplex _).obj P.complex).moduleCatHomologyClass_eq_homologyπ 1 0 0
    (by simp) (by simp) x
    (((F.mapHomologicalComplex _).obj P.complex).cyclesMk x.1 0 (by simp) x.2)
    (((F.mapHomologicalComplex _).obj P.complex).i_cyclesMk _ _ _ _)]
  exact (congrArg (fun ψ : ((F.mapHomologicalComplex _).obj P.complex).cycles 0 ⟶ F.obj X ↦
    ψ (((F.mapHomologicalComplex _).obj P.complex).cyclesMk x.1 0 (by simp) x.2))
      (P.homologyπ_comp_homologyZeroToObj F)).trans
        (congrArg (F.map (P.π.f 0))
          (((F.mapHomologicalComplex _).obj P.complex).i_cyclesMk _ _ _ _))

end CategoryTheory.ProjectiveResolution

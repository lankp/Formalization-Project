/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/Independence.lean
StacksFrontier/Homology/Tor/IndependenceUniverseChange.lean
StacksFrontier/Homology/Tor/BaseChangeIndependence/ComparisonEquations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.Tags.StacksAttribute

/-!
# The comparison of derived base changes

For a commutative square of commutative rings with sides `f : R → A`, `g : R → R'`, `h : A → A'` and
`i : R' → A'`, and a complex `K` of `A`-modules, there is a comparison `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` in
`D(R')`.

## Main definitions

* `RingTheory.TorIndependence.derivedBaseChangeComparison`: the comparison before derivation and its
  derived form, with the two properties that determine them.

## Main results

* `RingTheory.TorIndependence.derivedBaseChangeComparison_fst_app_tmul`: before derivation the
  comparison sends `r' ⊗ m` to `i r' ⊗ m`.
* `RingTheory.TorIndependence.derivedBaseChangeComparison_snd_app_comp_counit`: the derived
  comparison is compatible with the comparisons of the two left derived functors.
* `RingTheory.TorIndependence.derivedBaseChangeComparison_snd_app_eq`: this determines the derived
  comparison at a complex where `alpha_h` is an isomorphism, in particular at a K-flat complex.
* `RingTheory.TorIndependence.derivedBaseChangeComparison_snd_eq`: the derived comparison is the
  only transformation that is compatible at K-flat complexes.

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open scoped TensorProduct ChangeOfRings

namespace RingTheory.TorIndependence

universe uR uA uRp uAp v

attribute [local instance_reducible] CochainComplex.extendScalarsLarge

/-- The comparison `R' ⊗[R] M ⟶ A' ⊗[A] M`. -/
private def underivedComparison
    {R : Type uR} {A : Type uA} {R' : Type uRp} {A' : Type uAp}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A')
    (sq : h.comp f = i.comp g) :
    {τ : ModuleCat.restrictScalars.{max v uR uA uRp uAp} f ⋙ ModuleCat.extendScalars g ⟶
      ModuleCat.extendScalars h ⋙ ModuleCat.restrictScalars i //
      ∀ (M : ModuleCat.{max v uR uA uRp uAp} A) (r' : R') (m : M),
        τ.app M (r' ⊗ₜ[R,g] m) = (i r') ⊗ₜ[A,h] m} := by
  let ah := ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uA, uAp} h
  let ag := ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uR, uRp} g
  let β := (ModuleCat.restrictScalarsComp.{max v uR uA uRp uAp} f h).inv ≫
    (ModuleCat.restrictScalarsComp' g i (h.comp f) sq).hom
  let τ := (mateEquiv ah ag).symm β
  refine ⟨τ, fun M r' m ↦ ?_⟩
  let : Module R M := Module.compHom M f
  let := g.toAlgebra
  let := h.toAlgebra
  have hone : τ.app M ((1 : R') ⊗ₜ[R,g] m) = (1 : A') ⊗ₜ[A,h] m := by
    have hh := congrArg (fun k ↦ k m) (unit_mateEquiv_symm ah ag β M)
    change (1 : A') ⊗ₜ[A,h] m = τ.app M ((1 : R') ⊗ₜ[R,g] m) at hh
    exact hh.symm
  have hr : r' ⊗ₜ[R,g] m = r' • ((1 : R') ⊗ₜ[R,g] m) := by
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine (congrArg (τ.app M) hr).trans (((τ.app M).hom.map_smul r' _).trans
    ((congrArg (r' • ·) hone).trans (?_ : (i r') • ((1 : A') ⊗ₜ[A,h] m) = _)))
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Let `F` be additive, let `G` be exact and let `α` be a comparison of `L` with `F` on complexes.
If `L ⋙ D(G)` is a left derived functor for the comparison that `α` induces, then also for its
composite with the isomorphism to `F ⋙ G` on complexes. -/
private lemma isLeftDerivedFunctor_comp_mapDerivedCategory
    {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Abelian C₁] [Abelian C₂]
    [Abelian C₃] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) [F.Additive] (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (L : DerivedCategory C₁ ⥤ DerivedCategory C₂)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [(L ⋙ G.mapDerivedCategory).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α G.mapDerivedCategory)
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))] :
    (L ⋙ G.mapDerivedCategory).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α G.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ)) G.mapDerivedCategoryFactors.hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℤ)).hom DerivedCategory.Q)
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) := by
  let γ := (Functor.associator _ _ _).inv ≫ whiskerRight α G.mapDerivedCategory
  let e : (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      G.mapDerivedCategory ≅
        (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ)) G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.up ℤ)) _
  have hγ := IsLeftDerivedFunctor.isRightKanExtension (L ⋙ G.mapDerivedCategory) γ
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
  exact ⟨(isRightKanExtension_iff_of_iso₂ γ _ e (Iso.refl _)
    (by simp [γ, e, Category.assoc])).1 hγ⟩

/-- For a commutative square of commutative rings with sides `f : R → A`, `g : R → R'`, `h : A → A'`
and `i : R' → A'`, the comparison `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` in `D(R')`. The first component is the
comparison before derivation. The second is its lift to the given left derived functors, with the
equation that determines it. -/
@[stacks 065Z, no_expose]
def derivedBaseChangeComparison
    {R : Type uR} {A : Type uA} {R' : Type uRp} {A' : Type uAp}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R')]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A')]
    (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A')
    (sq : h.comp f = i.comp g) :
    let Res_f := ModuleCat.restrictScalars.{max v uR uA uRp uAp} f
    let Res_i := ModuleCat.restrictScalars.{max v uR uA uRp uAp} i
    let Ext_g := ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g
    let Ext_h := ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h
    letI : (ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max v uR uA uRp uAp, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max v uR uA uRp uAp, uRp, uAp} i).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uRp, uAp} i).isRightAdjoint
    let F_R := Res_f ⋙ Ext_g
    let F_A := Ext_h ⋙ Res_i
    let U_g := Ext_g.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R')
    let U_h := Ext_h.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A')
    ∀ (L_g : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R) ⥤
          DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R'))
      (L_h : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A) ⥤
          DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A'))
      (alpha_g : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R) ⋙ L_g ⟶ U_g)
      (alpha_h : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A) ⋙ L_h ⟶ U_h),
      [L_g.IsLeftDerivedFunctor alpha_g
        (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} R) (ComplexShape.up ℤ))] →
      [L_h.IsLeftDerivedFunctor alpha_h
        (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A) (ComplexShape.up ℤ))] →
      let DRes_f := Res_f.mapDerivedCategory
      let DRes_i := Res_i.mapDerivedCategory
      let beta_R :
          DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A) ⋙ (DRes_f ⋙ L_g) ⟶
            F_R.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R') :=
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight Res_f.mapDerivedCategoryFactors.hom L_g ≫
          (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (Res_f.mapHomologicalComplex (ComplexShape.up ℤ)) alpha_g ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight
            (Functor.mapHomologicalComplexCompIso (Iso.refl F_R)
              (ComplexShape.up ℤ)).hom
            (DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R'))
      let beta_A :
          DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A) ⋙ (L_h ⋙ DRes_i) ⟶
            F_A.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R') :=
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight alpha_h DRes_i ≫
          (Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (Ext_h.mapHomologicalComplex (ComplexShape.up ℤ))
            Res_i.mapDerivedCategoryFactors.hom ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight
            (Functor.mapHomologicalComplexCompIso (Iso.refl F_A)
              (ComplexShape.up ℤ)).hom
            (DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R'))
      Σ' (tau0 : F_R ⟶ F_A),
        {tau : DRes_f ⋙ L_g ⟶ L_h ⋙ DRes_i //
          (∀ (M : ModuleCat.{max v uR uA uRp uAp} A) (r' : R') (m : M),
            tau0.app M (r' ⊗ₜ[R,g] m) = (i r') ⊗ₜ[A,h] m) ∧
          Functor.whiskerLeft (DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A)) tau ≫
            beta_A =
            beta_R ≫ Functor.whiskerRight
                (NatTrans.mapHomologicalComplex tau0 (ComplexShape.up ℤ))
                (DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R'))} := by
  intro Res_f Res_i Ext_g Ext_h F_R F_A U_g U_h
    L_g L_h alpha_g alpha_h inst_g inst_h DRes_f DRes_i beta_R beta_A
  haveI : Res_f.IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{max v uR uA uRp uAp, uR, uA} f).isLeftAdjoint
  haveI : Res_f.IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uR, uA} f).isRightAdjoint
  haveI : Res_i.IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{max v uR uA uRp uAp, uRp, uAp} i).isLeftAdjoint
  haveI : Res_i.IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uRp, uAp} i).isRightAdjoint
  haveI := CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp.{uA,
    uAp, max v uR uRp} h L_h alpha_h DRes_i
  haveI : (L_h ⋙ DRes_i).IsLeftDerivedFunctor beta_A
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A) (ComplexShape.up ℤ)) :=
    isLeftDerivedFunctor_comp_mapDerivedCategory Ext_h Res_i L_h alpha_h
  let τ₀ := underivedComparison.{uR, uA, uRp, uAp, v} f g h i sq
  exact ⟨τ₀.val, (L_h ⋙ DRes_i).leftDerivedLift beta_A
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A) (ComplexShape.up ℤ))
    (DRes_f ⋙ L_g) (beta_R ≫ whiskerRight
      (NatTrans.mapHomologicalComplex τ₀.val (ComplexShape.up ℤ)) DerivedCategory.Q),
    τ₀.property, Functor.leftDerived_fac _ _ _ _ _⟩

/-- Before derivation the comparison sends `r' ⊗ m` to `i r' ⊗ m`. -/
theorem derivedBaseChangeComparison_fst_app_tmul
    {R : Type uR} {A : Type uA} {R' : Type uRp} {A' : Type uAp}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R')]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A')]
    (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A')
    [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).IsLeftAdjoint]
    [(ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).IsLeftAdjoint]
    (sq : h.comp f = i.comp g)
    (L_g : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R'))
    (L_h : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A'))
    (alpha_g : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R) ⋙ L_g ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (alpha_h : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A) ⋙ L_h ⟶
      (ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [L_g.IsLeftDerivedFunctor alpha_g
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} R) (ComplexShape.up ℤ))]
    [L_h.IsLeftDerivedFunctor alpha_h
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A) (ComplexShape.up ℤ))]
    (M : ModuleCat.{max v uR uA uRp uAp} A) (r' : R') (m : M) :
    (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
      L_g L_h alpha_g alpha_h).1.app M (r' ⊗ₜ[R,g] m) = (i r') ⊗ₜ[A,h] m :=
  (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
    L_g L_h alpha_g alpha_h).2.2.1 M r' m

variable {R : Type uR} {A : Type uA} {R' : Type uRp} {A' : Type uAp}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R)]
  [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A)]
  [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R')]
  [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A')]
  (f : R →+* A) (g : R →+* R') (h : A →+* A') (i : R' →+* A')
  [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).IsLeftAdjoint]
  (sq : h.comp f = i.comp g)
  (L_g : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R'))
  (L_h : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A'))
  (alpha_g : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R) ⋙ L_g ⟶
    (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (alpha_h : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A) ⋙ L_h ⟶
    (ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [L_g.IsLeftDerivedFunctor alpha_g
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} R) (ComplexShape.up ℤ))]
  [L_h.IsLeftDerivedFunctor alpha_h
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A) (ComplexShape.up ℤ))]

omit [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).IsLeftAdjoint] in
/-- The derived comparison at `K`, followed by the restriction of `alpha_h` along `i`, is `alpha_g`
at the restriction of `K`, followed by the comparison before derivation. -/
theorem derivedBaseChangeComparison_snd_app_comp_counit
    (K : CochainComplex (ModuleCat.{max v uR uA uRp uAp} A) ℤ) :
    (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
          L_g L_h alpha_g alpha_h).2.1.app (DerivedCategory.Q.obj K) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategory.map
          (alpha_h.app K) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategoryFactors.hom.app
          (((ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) =
      L_g.map
          ((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapDerivedCategoryFactors.hom.app
            K) ≫
        alpha_g.app (((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
            L_g L_h alpha_g alpha_h).1 (ComplexShape.up ℤ)).app K) := by
  have hfac := congr_app
    (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
      L_g L_h alpha_g alpha_h).2.2.2 K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.assoc,
    show ∀ (X : CochainComplex (ModuleCat.{max v uR uA uRp uAp} A) ℤ),
        DerivedCategory.Q.map ((mapHomologicalComplexCompIso
          (Iso.refl (ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h ⋙
            ModuleCat.restrictScalars.{max v uR uA uRp uAp} i))
          (ComplexShape.up ℤ)).hom.app X) = CategoryStruct.id _ from
      fun X ↦ CategoryTheory.Functor.map_id _ _,
    show ∀ (X : CochainComplex (ModuleCat.{max v uR uA uRp uAp} A) ℤ),
        DerivedCategory.Q.map ((mapHomologicalComplexCompIso
          (Iso.refl (ModuleCat.restrictScalars.{max v uR uA uRp uAp} f ⋙
            ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g))
          (ComplexShape.up ℤ)).hom.app X) = CategoryStruct.id _ from
      fun X ↦ CategoryTheory.Functor.map_id _ _,
    Functor.comp_obj, Category.comp_id, Category.id_comp] at hfac
  exact hfac

omit [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).IsLeftAdjoint] in
/-- The derived comparison at a complex `K` where `alpha_h` is an isomorphism, for example at a
K-flat complex. -/
theorem derivedBaseChangeComparison_snd_app_eq
    (K : CochainComplex (ModuleCat.{max v uR uA uRp uAp} A) ℤ) [IsIso (alpha_h.app K)] :
    (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
        L_g L_h alpha_g alpha_h).2.1.app (DerivedCategory.Q.obj K) =
      (L_g.map
          ((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapDerivedCategoryFactors.hom.app
            K) ≫
        alpha_g.app (((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
            L_g L_h alpha_g alpha_h).1 (ComplexShape.up ℤ)).app K)) ≫
      inv ((ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategory.map
          (alpha_h.app K) ≫
        (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategoryFactors.hom.app
          (((ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) := by
  rw [IsIso.eq_comp_inv]
  exact derivedBaseChangeComparison_snd_app_comp_counit f g h i sq L_g L_h alpha_g alpha_h K

omit [(ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g).IsLeftAdjoint]
  [(ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).IsLeftAdjoint] in
/-- A transformation that satisfies the equation of
`derivedBaseChangeComparison_snd_app_comp_counit` at every K-flat complex is the derived comparison.
-/
theorem derivedBaseChangeComparison_snd_eq
    (tau : (ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapDerivedCategory ⋙ L_g ⟶
      L_h ⋙ (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategory)
    (htau : ∀ K : CochainComplex (ModuleCat.{max v uR uA uRp uAp} A) ℤ,
      CochainComplex.KFlat.{uA, max v uR uRp uAp} K →
      tau.app (DerivedCategory.Q.obj K) ≫
          (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategory.map
            (alpha_h.app K) ≫
          (ModuleCat.restrictScalars.{max v uR uA uRp uAp} i).mapDerivedCategoryFactors.hom.app
            (((ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K) =
        L_g.map
            ((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapDerivedCategoryFactors.hom.app
              K) ≫
          alpha_g.app (((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
            (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
              L_g L_h alpha_g alpha_h).1 (ComplexShape.up ℤ)).app K)) :
    tau = (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
      L_g L_h alpha_g alpha_h).2.1 := by
  have key (K : CochainComplex (ModuleCat.{max v uR uA uRp uAp} A) ℤ)
      (hK : CochainComplex.KFlat.{uA, max v uR uRp uAp} K) : tau.app (DerivedCategory.Q.obj K) =
        (derivedBaseChangeComparison.{uR, uA, uRp, uAp, v} f g h i sq
          L_g L_h alpha_g alpha_h).2.1.app (DerivedCategory.Q.obj K) := by
    have : IsIso (alpha_h.app K) :=
      CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uA, uAp,
        max v uR uRp} h L_h alpha_h K hK
    rw [derivedBaseChangeComparison_snd_app_eq f g h i sq L_g L_h alpha_g alpha_h K,
      IsIso.eq_comp_inv]
    exact htau K hK
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A) (ComplexShape.up ℤ)) fun X ↦ ?_
  obtain ⟨Y, p, hY, _, hp, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{uA, max v uR uRp uAp} X
  have : IsIso (DerivedCategory.Q.map p) := inferInstance
  rw [← cancel_epi (((ModuleCat.restrictScalars.{max v uR uA uRp uAp} f).mapDerivedCategory ⋙
    L_g).map (DerivedCategory.Q.map p)), tau.naturality, NatTrans.naturality, key Y hY]

end RingTheory.TorIndependence

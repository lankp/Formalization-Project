/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/MayerVietorisDegreeOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardExactness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisPushforwardTag
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.MayerVietorisVanishing
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.DerivedLinear

/-!
# The first higher direct image over an elementary distinguished square

Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `P = U ×_W V`, and `h : W ⟶ Z` a
morphism. Suppose that the first higher direct images of a module `G` along `U ⟶ Z` and `V ⟶ Z`
vanish and that the direct image of `j_{V,*}(G|_V) ⟶ j_{P,*}(G|_P)` along `h` is an epimorphism.
Then `R¹h_* G = 0`.

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_one_of_shortExact`: the vanishing of the first derived
  functor on a subobject.
* `CategoryTheory.Functor.isZero_rightDerived_one_map_of_comp`: the first derived functor of a
  composite.
* `AlgebraicGeometry.Space.isZero_rightDerived_one_of_eds`: the vanishing of `R¹h_* G`.

## References

* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace CategoryTheory.Functor

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [EnoughInjectives A]

/-- Let `F` be a left exact functor and `0 ⟶ A ⟶ B ⟶ C ⟶ 0` a short exact sequence. If `R¹F(B) = 0`
and `F(B) ⟶ F(C)` is an epimorphism, then `R¹F(A) = 0`. -/
theorem isZero_rightDerived_one_of_shortExact (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    {S : ShortComplex A} (hS : S.ShortExact) (hB : IsZero ((F.rightDerived 1).obj S.X₂))
    (hg : Epi (F.map S.g)) : IsZero ((F.rightDerived 1).obj S.X₁) := by
  let := HasDerivedCategory.standard A
  let := HasDerivedCategory.standard B
  let D := DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F
  have hg0 : Epi ((D.functor 0).map S.g) := by
    change Epi ((F.rightDerived 0).map S.g)
    rw [← NatIso.naturality_2 F.rightDerivedZeroIsoSelf S.g]
    infer_instance
  have : Epi (0 : (D.functor 0).obj S.X₃ ⟶ (D.functor (0 + 1)).obj S.X₁) :=
    (D.exact_δ₁ hS 0).epi_f_iff.1 hg0 ▸ (D.exact_δ₂ hS 0).epi_f (hB.eq_of_tgt _ _)
  exact IsZero.of_epi_zero ((D.functor 0).obj S.X₃) ((D.functor (0 + 1)).obj S.X₁)

/-- Let `F` be left exact and additive. If `R⁰F(g)` is an epimorphism, then so is `F(g)`. -/
theorem epi_map_of_epi_rightDerived_zero_map (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    {X Y : A} (g : X ⟶ Y) (hg : Epi ((F.rightDerived 0).map g)) : Epi (F.map g) := by
  rw [← NatIso.naturality_1 F.rightDerivedZeroIsoSelf g]
  infer_instance

/-- Let `j` and `h` be left exact additive functors such that `j` preserves injective objects. If
the first right derived functor of `h ∘ j` vanishes at `M`, then `R¹h(j M) = 0`. -/
theorem isZero_rightDerived_one_map_of_comp {A' : Type*} [Category* A'] [Abelian A']
    [EnoughInjectives A'] (j : A' ⥤ A) [j.Additive] [PreservesFiniteLimits j]
    [j.PreservesInjectiveObjects] (h : A ⥤ B) [h.Additive] [PreservesFiniteLimits h] (M : A')
    (hM : IsZero (((j ⋙ h).rightDerived 1).obj M)) :
    IsZero ((h.rightDerived 1).obj (j.obj M)) := by
  let := HasDerivedCategory.standard A'
  let := HasDerivedCategory.standard B
  let ι := Injective.ι M
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
  let D := DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (j ⋙ h)
  have hF : Epi ((j ⋙ h).map (cokernel.π ι)) :=
    epi_map_of_epi_rightDerived_zero_map (j ⋙ h) _ ((D.exact_δ₁ hS 0).epi_f (hM.eq_of_tgt _ _))
  let m : cokernel (j.map ι) ⟶ j.obj (cokernel ι) :=
    cokernel.desc _ (j.map (cokernel.π ι)) (by rw [← j.map_comp, cokernel.condition, j.map_zero])
  have hm : Mono m :=
    (hS.exact.map_of_mono_of_preservesKernel j inferInstance inferInstance).mono_cokernelDesc
  let S' := ShortComplex.mk (j.map ι) (cokernel.π (j.map ι)) (cokernel.condition _)
  have hS' : S'.ShortExact := { exact := ShortComplex.exact_cokernel (j.map ι) }
  have hinj : Injective (j.obj (Injective.under M)) := j.injective_obj _
  have hfac : h.map (cokernel.π (j.map ι)) ≫ h.map m = (j ⋙ h).map (cokernel.π ι) := by
    rw [← h.map_comp, cokernel.π_desc, Functor.comp_map]
  have : Epi (h.map m) := epi_of_epi_fac hfac
  have : IsIso (h.map m) := isIso_of_mono_of_epi _
  exact isZero_rightDerived_one_of_shortExact h hS'
    (Functor.isZero_rightDerived_obj_injective_succ h 0 _)
    (by rwa [← epi_comp_iff_of_isIso _ (h.map m), hfac])

/-- Let `F` be left exact and `0 ⟶ X ⟶ Y₁ ⊞ Y₂ ⟶ Z ⟶ 0` a short exact sequence with second map `(a,
-b)`. If `R¹F(Y₁) = R¹F(Y₂) = 0` and `F(b)` is an epimorphism, then `R¹F(X) = 0`. -/
theorem isZero_rightDerived_one_of_shortExact_biprod (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] {X Y₁ Y₂ Z : A} {f : X ⟶ Y₁ ⊞ Y₂} {a : Y₁ ⟶ Z} {b : Y₂ ⟶ Z}
    {w : f ≫ biprod.desc a (-b) = 0} (hS : (ShortComplex.mk f (biprod.desc a (-b)) w).ShortExact)
    (h₁ : IsZero ((F.rightDerived 1).obj Y₁)) (h₂ : IsZero ((F.rightDerived 1).obj Y₂))
    (hb : Epi (F.map b)) : IsZero ((F.rightDerived 1).obj X) := by
  have := DCAG.DerivedLinear.rightDerived_additive F 1
  have hcomp : F.map biprod.inr ≫ F.map (biprod.desc a (-b)) = F.map b ≫ (-𝟙 _) := by
    rw [← Functor.map_comp, biprod.inr_desc, Functor.map_neg]
    simp
  exact isZero_rightDerived_one_of_shortExact F hS
    ((F.rightDerived 1).isZero_obj_biprod_of_isZero h₁ h₂) (epi_of_epi_fac hcomp)

end CategoryTheory.Functor

namespace CategoryTheory

section ConjugateComparison

variable {A D E : Type*} [Category* A] [Category* D] [Category* E]
  {rV : A ⥤ D} {pV : D ⥤ A} (adjV : rV ⊣ pV)
  {rS : D ⥤ E} {pS : E ⥤ D} (adjS : rS ⊣ pS)
  {rP : A ⥤ E} {pP : E ⥤ A} (adjP : rP ⊣ pP)
  {LV : D ⥤ A} (sV : LV ⊣ rV) {LP : E ⥤ A} (sP : LP ⊣ rP)
  (e : rV ⋙ rS ≅ rP)

/-- The map of left adjoints of a factorization `rP ≅ rV ⋙ rS` is adjoint to the unit of the
adjunction of `rS`. -/
theorem factorLeftAdjointComparison_app_eq_map_factorUnit_comp_counit (F : A) :
    (Adjunction.factorLeftAdjointComparison rV rS rP e sP sV).app F =
      LP.map ((Adjunction.factorUnit rV rS rP e sV).app F) ≫ sP.counit.app ((rV ⋙ LV).obj F) := by
  rw [← Adjunction.homEquiv_factorLeftAdjointComparison_app rV rS rP e sP sV F,
    Adjunction.homEquiv_unit]
  simp

/-- Let `rP ≅ rV ⋙ rS`. The two maps from `rP (pV (rV G))` to `rP G` agree that are given by the
unit and the counit of the adjunction of `rS`, and by the unit of the factorization, each with the
counits of the adjunctions of `rV`. -/
theorem factorUnit_comp_map_eq_restrictionUnit_comp (G : A) :
    rP.map (pV.map (adjS.unit.app (rV.obj G))) ≫ e.inv.app (pV.obj (pS.obj (rS.obj (rV.obj G)))) ≫
        rS.map (adjV.counit.app (pS.obj (rS.obj (rV.obj G)))) ≫
          adjS.counit.app (rS.obj (rV.obj G)) ≫ e.hom.app G =
      (Adjunction.factorUnit rV rS rP e sV).app (pV.obj (rV.obj G)) ≫
        rP.map (LV.map (adjV.counit.app (rV.obj G))) ≫ rP.map (sV.counit.app G) := by
  have hL : rP.map (pV.map (adjS.unit.app (rV.obj G))) ≫
        e.inv.app (pV.obj (pS.obj (rS.obj (rV.obj G)))) ≫
        rS.map (adjV.counit.app (pS.obj (rS.obj (rV.obj G)))) ≫
          adjS.counit.app (rS.obj (rV.obj G)) ≫ e.hom.app G =
      e.inv.app (pV.obj (rV.obj G)) ≫ rS.map (adjV.counit.app (rV.obj G)) ≫ e.hom.app G := by
    have h1 := e.inv.naturality (pV.map (adjS.unit.app (rV.obj G)))
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h1
    rw [← Category.assoc, h1, Category.assoc]
    simp only [Functor.id_obj, ← rS.map_comp_assoc, Adjunction.counit_naturality]
    simp
  have hR : (Adjunction.factorUnit rV rS rP e sV).app (pV.obj (rV.obj G)) ≫
        rP.map (LV.map (adjV.counit.app (rV.obj G))) ≫ rP.map (sV.counit.app G) =
      e.inv.app (pV.obj (rV.obj G)) ≫ rS.map (adjV.counit.app (rV.obj G)) ≫ e.hom.app G := by
    rw [Adjunction.factorUnit_app]
    have h2 := e.hom.naturality (LV.map (adjV.counit.app (rV.obj G)) ≫ sV.counit.app G)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h2
    rw [← rP.map_comp, Category.assoc, Category.assoc, ← h2]
    simp only [← rS.map_comp_assoc, rV.map_comp, Functor.id_obj]
    simp
  exact hL.trans hR.symm

/-- Let `rP ≅ rV ⋙ rS` be functors with left adjoints `LP`, `LV` and right adjoints `pP`, `pV`,
`pS`. The conjugate `rV ⋙ pV ⟶ rP ⋙ pP` of the map `rP ⋙ LP ⟶ rV ⋙ LV` is `pV` of the unit of `rS ⊣
pS`, up to `pS ⋙ pV ≅ pP`. -/
theorem conjugateEquiv_factorLeftAdjointComparison_app (G : A) :
    (conjugateEquiv (adjV.comp sV) (adjP.comp sP)
      (Adjunction.factorLeftAdjointComparison rV rS rP e sP sV)).app G =
      pV.map (adjS.unit.app (rV.obj G)) ≫
        (conjugateEquiv (adjV.comp adjS) adjP e.inv).app (rS.obj (rV.obj G)) ≫
          pP.map (e.hom.app G) := by
  have hL : (conjugateEquiv (adjV.comp sV) (adjP.comp sP)
      (Adjunction.factorLeftAdjointComparison rV rS rP e sP sV)).app G =
      adjP.unit.app (pV.obj (rV.obj G)) ≫ pP.map
        ((Adjunction.factorUnit rV rS rP e sV).app (pV.obj (rV.obj G)) ≫
          rP.map (LV.map (adjV.counit.app (rV.obj G))) ≫ rP.map (sV.counit.app G)) := by
    have aux : sP.unit.app (rP.obj (pV.obj (rV.obj G))) ≫
        rP.map (LP.map ((Adjunction.factorUnit rV rS rP e sV).app (pV.obj (rV.obj G))) ≫
          sP.counit.app (LV.obj (rV.obj (pV.obj (rV.obj G))))) =
        (Adjunction.factorUnit rV rS rP e sV).app (pV.obj (rV.obj G)) := by
      simp
    rw [conjugateEquiv_apply_app]
    simp only [Adjunction.comp_unit_app, Adjunction.comp_counit_app, Functor.comp_map,
      Functor.comp_obj, factorLeftAdjointComparison_app_eq_map_factorUnit_comp_counit,
      Category.assoc]
    congr 1
    rw [← pP.map_comp_assoc, aux, ← pP.map_comp, rP.map_comp]
  have hR : pV.map (adjS.unit.app (rV.obj G)) ≫
        (conjugateEquiv (adjV.comp adjS) adjP e.inv).app (rS.obj (rV.obj G)) ≫
          pP.map (e.hom.app G) =
      adjP.unit.app (pV.obj (rV.obj G)) ≫ pP.map
        (rP.map (pV.map (adjS.unit.app (rV.obj G))) ≫
          e.inv.app (pV.obj (pS.obj (rS.obj (rV.obj G)))) ≫
          rS.map (adjV.counit.app (pS.obj (rS.obj (rV.obj G)))) ≫
            adjS.counit.app (rS.obj (rV.obj G)) ≫ e.hom.app G) := by
    rw [conjugateEquiv_apply_app]
    simp only [Adjunction.comp_counit_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
    exact (adjP.unit_naturality_assoc _ _).symm
  rw [hL, hR, factorUnit_comp_map_eq_restrictionUnit_comp]

end ConjugateComparison

end CategoryTheory

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  isGrothendieckAbelian_modules etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image along an étale morphism preserves injective modules. -/
theorem preservesInjectiveObjects_modulePushforward_of_isEtale {X Y : AlgebraicSpaces B S hS}
    (i : Y ⟶ X) (hi : IsEtale B S hS i.hom) :
    (modulePushforward B S hS i).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (etaleModulePullbackAdjunction B S hS i hi)

/-- Let `j` be étale. If `R¹(h ∘ j)_* M = 0`, then `R¹h_*(j_* M) = 0`. -/
theorem isZero_rightDerived_one_modulePushforward_obj_of_isEtale {X Y Z : AlgebraicSpaces B S hS}
    (j : Y ⟶ X) (hj : IsEtale B S hS j.hom) (h : X ⟶ Z) (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : IsZero (((modulePushforward B S hS (j ≫ h)).rightDerived 1).obj M)) :
    IsZero (((modulePushforward B S hS h).rightDerived 1).obj
      ((modulePushforward B S hS j).obj M)) := by
  have := preservesInjectiveObjects_modulePushforward_of_isEtale B S hS j hj
  have := preservesFiniteLimits_modulePushforward B S hS j
  have := preservesFiniteLimits_modulePushforward B S hS h
  exact Functor.isZero_rightDerived_one_map_of_comp _ _ M <| hM.of_iso
    ((DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso
      (modulePushforwardCompIso B S hS j h) 1).app M)

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  {Z : AlgebraicSpaces B S hS} (h : W ⟶ Z)

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with intersection `P`, and `h : W ⟶
Z`. If the first higher direct images of `G` along `U ⟶ Z` and `V ⟶ Z` vanish, and `h_*` maps
`j_{V,*}(G|_V) ⟶ j_{P,*}(G|_P)` to an epimorphism, then `R¹h_* G = 0`. -/
theorem isZero_rightDerived_one_of_eds (G : Modules.{u, u} B S hS W.1 W.2)
    (hU : IsZero (((modulePushforward B S hS (edsOpenHom B S hS hsq ≫ h)).rightDerived 1).obj
        ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).obj G)))
    (hV : IsZero (((modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ h)).rightDerived 1).obj
        ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).obj G)))
    (hepi : Epi ((modulePushforward B S hS h).map
      ((conjugateEquiv ((edsAdjEtale B S hS hsq).comp (edsLowerShriekAdjEtale B S hS hsq))
        ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
        (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
          (edsLowerShriekAdjInter B S hS hsq))).app G))) :
    IsZero (((modulePushforward B S hS h).rightDerived 1).obj G) := by
  have := preservesFiniteLimits_modulePushforward B S hS h
  exact Functor.isZero_rightDerived_one_of_shortExact_biprod (modulePushforward B S hS h)
    (shortExact_edsRestrictPushMayerVietorisLowerShriek B S hS hsq G)
    (isZero_rightDerived_one_modulePushforward_obj_of_isEtale B S hS _
      (isEtale_edsOpenHom B S hS hsq) h _ hU)
    (isZero_rightDerived_one_modulePushforward_obj_of_isEtale B S hS _
      (isEtale_edsEtaleHom B S hS hsq) h _ hV) hepi

/-- Let `b` be the restriction of `h` to `V` and `q : P ⟶ V`. If `b_*(G|_V) ⟶ b_* q_*(G|_P)` is an
epimorphism, then so is `h_*` of `j_{V,*}(G|_V) ⟶ j_{P,*}(G|_P)`. -/
theorem epi_modulePushforward_map_conjugate_edsShriekEtaleComparison
    (G : Modules.{u, u} B S hS W.1 W.2)
    (hη : Epi ((modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ h)).map
      ((etaleModulePullbackAdjunction B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).unit.app
          ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
            (isEtale_edsEtaleHom B S hS hsq)).obj G)))) :
    Epi ((modulePushforward B S hS h).map
      ((conjugateEquiv ((edsAdjEtale B S hS hsq).comp (edsLowerShriekAdjEtale B S hS hsq))
        ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
        (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
          (edsLowerShriekAdjInter B S hS hsq))).app G)) := by
  have key : (conjugateEquiv ((edsAdjEtale B S hS hsq).comp (edsLowerShriekAdjEtale B S hS hsq))
        ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
        (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
          (edsLowerShriekAdjInter B S hS hsq))).app G = _ :=
    conjugateEquiv_factorLeftAdjointComparison_app
      (edsAdjEtale B S hS hsq) (etaleModulePullbackAdjunction B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)) (edsAdjInter B S hS hsq)
      (edsLowerShriekAdjEtale B S hS hsq) (edsLowerShriekAdjInter B S hS hsq)
      (edsFactorIsoEtale B S hS hsq) G
  rw [key, Functor.map_comp, Functor.map_comp]
  have e1 : (modulePushforward B S hS h).map ((modulePushforward B S hS
      (edsEtaleHom B S hS hsq)).map ((etaleModulePullbackAdjunction B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).unit.app ((etaleModulePullback.{u, u} B S hS
          (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)).obj G))) =
      (modulePushforwardCompIso B S hS (edsEtaleHom B S hS hsq) h).hom.app _ ≫
        (modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ h)).map
          ((etaleModulePullbackAdjunction B S hS (edsSnd B S hS hsq)
            (isEtale_edsSnd B S hS hsq)).unit.app ((etaleModulePullback.{u, u} B S hS
              (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)).obj G)) ≫
        (modulePushforwardCompIso B S hS (edsEtaleHom B S hS hsq) h).inv.app _ :=
    (NatIso.naturality_2 (modulePushforwardCompIso B S hS (edsEtaleHom B S hS hsq) h) _).symm
  rw [e1]
  exact epi_comp' (epi_comp' (IsIso.epi_of_iso _) (epi_comp' hη (IsIso.epi_of_iso _)))
    (epi_comp' (IsIso.epi_of_iso _) (IsIso.epi_of_iso _))

end Square

end AlgebraicGeometry.Space

end

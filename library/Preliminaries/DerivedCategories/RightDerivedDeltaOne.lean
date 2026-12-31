/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedDeltaOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.DerivedCategories.RightDerivedCoEdge

/-!
# Exactness of the sequence of low degrees

Let `P : A ⥤ B` and `Q : B ⥤ D` be additive left exact functors of abelian categories with enough
injectives, such that `P` preserves injective objects. The sequence
`R¹Q(P(X)) ⟶ R¹(P ⋙ Q)(X) ⟶ Q(R¹P(X))` is exact. Its first morphism is
`DCAG.Cohomology.RightDerivedEdge.edge` and its second one is
`DCAG.Cohomology.RightDerivedCoEdge.secondEdge`.

## Main definitions

* `DCAG.Cohomology.RightDerivedDeltaOne.coaugClass`: the morphism `Q(coker a) ⟶ H¹(Q(K))` for a
  morphism `a : Z ⟶ K⁰` with `a ≫ d = 0`.
* `DCAG.Cohomology.RightDerivedDeltaOne.deltaOne`: the connecting morphism `Q(X₃) ⟶ R¹Q(X₁)` of a
  short exact sequence.

## Main results

* `DCAG.Cohomology.RightDerivedDeltaOne.exact_coaugClass`: if `0 ⟶ Z ⟶ K⁰ ⟶ K¹` is exact, then
  `Q(coker a) ⟶ H¹(Q(K)) ⟶ Q(H¹(K))` is exact.
* `DCAG.Cohomology.RightDerivedDeltaOne.deltaOne_comp_edge_app_one`: the composite of the connecting
  morphism and the edge morphism is `coaugClass`.
* `DCAG.Cohomology.RightDerivedDeltaOne.exact_edge_secondEdge`: the exactness of the sequence above.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.Cohomology.RightDerivedDeltaOne

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D]

/-- Let `U ⟶ V ⟶ W` be exact, and let `U ⟶ V` factor through `W' ⟶ V` such that `W' ⟶ V ⟶ W` is
zero. Then `W' ⟶ V ⟶ W` is exact. -/
theorem exact_of_factor_of_exact {U V W W' : D} {f : W' ⟶ V} {g : V ⟶ W} (hfg : f ≫ g = 0)
    {ε : U ⟶ V} (δ : U ⟶ W') (hδ : δ ≫ f = ε) (hεg : ε ≫ g = 0)
    (h : (ShortComplex.mk ε g hεg).Exact) :
    (ShortComplex.mk f g hfg).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  obtain ⟨T', π, hπ, y, hy⟩ := h.exact_up_to_refinements x hx
  have hyδ : (y ≫ δ) ≫ f = y ≫ ε := by rw [assoc, hδ]
  exact ⟨T', π, hπ, y ≫ δ, hy.trans hyδ.symm⟩

section Coaug

variable (Q : B ⥤ D) [Q.Additive] {Z : B} {K : CochainComplex B ℕ} (a : Z ⟶ K.X 0)
  (ha : a ≫ K.d 0 1 = 0)

/-- The morphism `coker a ⟶ K¹` given by the differential, for `a : Z ⟶ K⁰` with `a ≫ d = 0`. -/
def coaugToOne : cokernel a ⟶ K.X 1 :=
  cokernel.desc a (K.d 0 1) ha

/-- The composite of `K⁰ ⟶ coker a` and `coaugToOne` is the differential. -/
@[reassoc (attr := simp)]
theorem π_comp_coaugToOne : cokernel.π a ≫ coaugToOne a ha = K.d 0 1 :=
  cokernel.π_desc _ _ _

/-- The composite of `coaugToOne` and the differential `K¹ ⟶ K²` is zero. -/
@[reassoc]
theorem coaugToOne_comp_d : coaugToOne a ha ≫ K.d 1 2 = 0 := by
  rw [← cancel_epi (cokernel.π a), comp_zero, π_comp_coaugToOne_assoc, K.d_comp_d]

/-- The morphism `coker a ⟶ Z¹(K)` given by the differential. -/
def cyclesOfCoaug : cokernel a ⟶ K.cycles 1 :=
  K.liftCycles (coaugToOne a ha) 2 (by simp) (coaugToOne_comp_d a ha)

/-- The composite of `cyclesOfCoaug` and `Z¹(K) ⟶ K¹` is `coaugToOne`. -/
@[reassoc (attr := simp)]
theorem cyclesOfCoaug_i : cyclesOfCoaug a ha ≫ K.iCycles 1 = coaugToOne a ha :=
  K.liftCycles_i _ _ _ _

/-- The composite of `K⁰ ⟶ coker a` and `cyclesOfCoaug` is the morphism `K⁰ ⟶ Z¹(K)`. -/
@[reassoc]
theorem π_comp_cyclesOfCoaug : cokernel.π a ≫ cyclesOfCoaug a ha = K.toCycles 0 1 := by
  rw [← cancel_mono (K.iCycles 1), assoc, cyclesOfCoaug_i, π_comp_coaugToOne,
    HomologicalComplex.toCycles_i]

/-- The composite of `cyclesOfCoaug` and `Z¹(K) ⟶ H¹(K)` is zero. -/
@[reassoc]
theorem cyclesOfCoaug_comp_homologyπ : cyclesOfCoaug a ha ≫ K.homologyπ 1 = 0 := by
  rw [← cancel_epi (cokernel.π a), comp_zero, π_comp_cyclesOfCoaug_assoc,
    HomologicalComplex.toCycles_comp_homologyπ]

/-- The morphism `Q(coker a) ⟶ H¹(Q(K))` given by the differential. -/
def coaugClass : Q.obj (cokernel a) ⟶
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology 1 :=
  Q.map (cyclesOfCoaug a ha) ≫ RightDerivedCoEdge.mapCycles Q K 1 ≫
    HomologicalComplex.homologyπ _ 1

/-- The definition of `coaugClass` as a composite. -/
theorem coaugClass_eq : coaugClass Q a ha = Q.map (cyclesOfCoaug a ha) ≫
    RightDerivedCoEdge.mapCycles Q K 1 ≫ HomologicalComplex.homologyπ _ 1 :=
  rfl

section LeftExact

variable [PreservesFiniteLimits Q]

/-- The composite of `coaugClass` and `H¹(Q(K)) ⟶ Q(H¹(K))` is zero. -/
@[reassoc]
theorem coaugClass_comp_homologyToMapHomology :
    coaugClass Q a ha ≫ RightDerivedCoEdge.homologyToMapHomology Q K 1 = 0 := by
  rw [coaugClass_eq, assoc, assoc,
    RightDerivedCoEdge.mapCycles_comp_homologyπ_comp_homologyToMapHomology, ← Q.map_comp,
    cyclesOfCoaug_comp_homologyπ, Q.map_zero]

end LeftExact

end Coaug

section CoaugExact

variable (Q : B ⥤ D) [Q.Additive] {Z : B} {K : CochainComplex B ℕ} (a : Z ⟶ K.X 0)
  (ha : a ≫ K.d 0 1 = 0) [Mono a] (hex : (ShortComplex.mk a (K.d 0 1) ha).Exact)

include hex in
/-- If `0 ⟶ Z ⟶ K⁰ ⟶ K¹` is exact, then `coker a ⟶ K¹` is a monomorphism. -/
theorem mono_coaugToOne : Mono (coaugToOne a ha) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro T t ht
  obtain ⟨T', π, hπ, p, hp⟩ := surjective_up_to_refinements_of_epi (cokernel.π a) t
  have : Mono (ShortComplex.mk a (K.d 0 1) ha).f := ‹Mono a›
  have h0 : p ≫ (ShortComplex.mk a (K.d 0 1) ha).g = 0 := by
    change p ≫ K.d 0 1 = 0
    rw [← π_comp_coaugToOne a ha, ← assoc, ← hp, assoc, ht, comp_zero]
  obtain ⟨u, hu⟩ := hex.lift' p h0
  refine zero_of_epi_comp π ?_
  rw [hp, ← hu]
  change (u ≫ a) ≫ cokernel.π a = 0
  rw [assoc, cokernel.condition, comp_zero]

include hex in
/-- If `0 ⟶ Z ⟶ K⁰ ⟶ K¹` is exact, then `coker a ⟶ Z¹(K)` is a monomorphism. -/
theorem mono_cyclesOfCoaug : Mono (cyclesOfCoaug a ha) := by
  have : Mono (cyclesOfCoaug a ha ≫ K.iCycles 1) := by
    rw [cyclesOfCoaug_i]
    exact mono_coaugToOne a ha hex
  exact mono_of_mono _ (K.iCycles 1)

include hex in
/-- If `0 ⟶ Z ⟶ K⁰ ⟶ K¹` is exact, then so is `0 ⟶ coker a ⟶ Z¹(K) ⟶ H¹(K) ⟶ 0`. -/
theorem shortExact_cyclesOfCoaug :
    (ShortComplex.mk (cyclesOfCoaug a ha) (K.homologyπ 1)
      (cyclesOfCoaug_comp_homologyπ a ha)).ShortExact where
  exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    obtain ⟨T', π, hπ, x₁, hx₁⟩ :=
      (K.comp_homologyπ_eq_zero_iff_up_to_refinements 0 1 (by simp) x).1 hx
    refine ⟨T', π, hπ, x₁ ≫ cokernel.π a, ?_⟩
    change π ≫ x = (x₁ ≫ cokernel.π a) ≫ cyclesOfCoaug a ha
    rw [hx₁, assoc, π_comp_cyclesOfCoaug]
  mono_f := mono_cyclesOfCoaug a ha hex
  epi_g := inferInstance

variable [PreservesFiniteLimits Q]

include hex in
/-- If `Q` is left exact and `0 ⟶ Z ⟶ K⁰ ⟶ K¹` is exact, then so is
`Q(coker a) ⟶ H¹(Q(K)) ⟶ Q(H¹(K))`. -/
theorem exact_coaugClass :
    (ShortComplex.mk (coaugClass Q a ha)
      (RightDerivedCoEdge.homologyToMapHomology Q K 1)
      (coaugClass_comp_homologyToMapHomology Q a ha)).Exact := by
  have hSE := shortExact_cyclesOfCoaug a ha hex
  have hmono : Mono (Q.map (cyclesOfCoaug a ha)) :=
    mono_of_isLimit_fork (KernelFork.mapIsLimit _ hSE.fIsKernel Q)
  have hmapExact := hSE.exact.map_of_mono_of_preservesKernel Q hSE.mono_f inferInstance
  have : Mono ((ShortComplex.mk (cyclesOfCoaug a ha) (K.homologyπ 1)
      (cyclesOfCoaug_comp_homologyπ a ha)).map Q).f := hmono
  have h2 : (ComplexShape.up ℕ).next 1 = 2 := by simp
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  obtain ⟨T₁, π₁, hπ₁, z, hz, hfac⟩ :=
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      K).eq_liftCycles_homologyπ_up_to_refinements x 2 h2
  have hxz : x ≫ RightDerivedCoEdge.homologyToMapHomology Q K 1 = 0 := hx
  have hw : (((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).liftCycles z 2 h2 hz ≫
      (RightDerivedCoEdge.mapCyclesIso Q K 1).inv) ≫ Q.map (K.homologyπ 1) = 0 := by
    rw [assoc, ← RightDerivedCoEdge.homologyπ_comp_homologyToMapHomology, ← assoc, ← hfac, assoc,
      hxz, comp_zero]
  obtain ⟨v, hv⟩ := hmapExact.lift' _ hw
  have hv' : v ≫ Q.map (cyclesOfCoaug a ha) =
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).liftCycles z 2 h2 hz ≫
        (RightDerivedCoEdge.mapCyclesIso Q K 1).inv := hv
  have key : v ≫ coaugClass Q a ha =
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).liftCycles z 2 h2 hz ≫
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ 1 := by
    rw [coaugClass_eq, ← assoc, hv', assoc, ← RightDerivedCoEdge.mapCyclesIso_hom,
      Iso.inv_hom_id_assoc]
  exact ⟨T₁, π₁, hπ₁, v, hfac.trans key.symm⟩

end CoaugExact

section DeltaOne

variable (Q : B ⥤ D) [Q.Additive] {S : ShortComplex B} (hS : S.ShortExact)

/-- An extension `X₂ ⟶ J⁰` of the augmentation of an injective resolution `J` of `X₁`. -/
def liftToResolution (J : InjectiveResolution S.X₁) : S.X₂ ⟶ J.cocomplex.X 0 :=
  haveI := hS.mono_f
  Injective.factorThru (RightDerivedCoEdge.augOf J) S.f

/-- The morphism `liftToResolution` extends the augmentation. -/
@[reassoc]
theorem f_comp_liftToResolution (J : InjectiveResolution S.X₁) :
    S.f ≫ liftToResolution hS J = RightDerivedCoEdge.augOf J :=
  have := hS.mono_f
  Injective.comp_factorThru _ _

/-- The composite `X₁ ⟶ X₂ ⟶ J⁰ ⟶ coker(X₁ ⟶ J⁰)` is zero. -/
theorem f_comp_liftToResolution_comp_π (J : InjectiveResolution S.X₁) :
    S.f ≫ liftToResolution hS J ≫ cokernel.π (RightDerivedCoEdge.augOf J) = 0 := by
  rw [f_comp_liftToResolution_assoc, cokernel.condition]

/-- The morphism `X₃ ⟶ coker(X₁ ⟶ J⁰)` given by `liftToResolution`. -/
def connecting (J : InjectiveResolution S.X₁) :
    S.X₃ ⟶ cokernel (RightDerivedCoEdge.augOf J) :=
  haveI := hS.epi_g
  hS.exact.desc (liftToResolution hS J ≫ cokernel.π (RightDerivedCoEdge.augOf J))
    (f_comp_liftToResolution_comp_π hS J)

/-- The morphism `connecting` is induced by `liftToResolution`. -/
@[reassoc]
theorem g_comp_connecting (J : InjectiveResolution S.X₁) :
    S.g ≫ connecting hS J =
      liftToResolution hS J ≫ cokernel.π (RightDerivedCoEdge.augOf J) :=
  have := hS.epi_g
  hS.exact.g_desc _ _

variable [HasInjectiveResolutions B]

/-- The connecting morphism `Q(X₃) ⟶ R¹Q(X₁)` of a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`. -/
def deltaOne : Q.obj S.X₃ ⟶ (Q.rightDerived 1).obj S.X₁ :=
  Q.map (connecting hS (injectiveResolution S.X₁)) ≫
    coaugClass Q (RightDerivedCoEdge.augOf (injectiveResolution S.X₁))
        (RightDerivedCoEdge.augOf_comp_d _) ≫
      ((injectiveResolution S.X₁).isoRightDerivedObj' Q 1).inv

end DeltaOne

section ClassMapTransport

variable (Q : B ⥤ D) [Q.Additive]
  {Z : B} {K : CochainComplex B ℕ} (a : Z ⟶ K.X 0) (ha : a ≫ K.d 0 1 = 0)
  {Z' : B} {K' : CochainComplex B ℕ} (a' : Z' ⟶ K'.X 0) (ha' : a' ≫ K'.d 0 1 = 0)
  (ψ : K' ⟶ K) (γ : cokernel a ⟶ cokernel a') (e : cokernel a ⟶ K.X 0)
  (hγ : γ ≫ coaugToOne a' ha' ≫ ψ.f 1 = coaugToOne a ha + e ≫ K.d 0 1)

include hγ in
/-- Let `γ : coker a ⟶ coker a'` and `ψ : K' ⟶ K` be morphisms such that the composite of `γ`,
`coaugToOne a'` and `ψ¹` is `coaugToOne a` up to a boundary. Then the composite of `Q(γ)`,
`coaugClass a'` and `H¹(Q(ψ))` is `coaugClass a`. -/
theorem map_comp_coaugClass_comp_homologyMap :
    Q.map γ ≫ coaugClass Q a' ha' ≫ HomologicalComplex.homologyMap
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 1 =
      coaugClass Q a ha := by
  have hcyc : Q.map γ ≫ Q.map (cyclesOfCoaug a' ha') ≫
      RightDerivedCoEdge.mapCycles Q K' 1 ≫ HomologicalComplex.cyclesMap
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) 1 =
      Q.map (cyclesOfCoaug a ha) ≫ RightDerivedCoEdge.mapCycles Q K 1 +
        Q.map e ≫ ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).toCycles 0 1 := by
    rw [← cancel_mono (((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles 1)]
    simp only [assoc, Preadditive.add_comp, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i, RightDerivedCoEdge.mapCycles_i_assoc,
      RightDerivedCoEdge.mapCycles_i, Functor.mapHomologicalComplex_map_f, ← Q.map_comp,
      cyclesOfCoaug_i_assoc, cyclesOfCoaug_i, hγ, Q.map_add,
      Functor.mapHomologicalComplex_obj_d]
  have h := hcyc =≫ ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ 1
  rw [coaugClass_eq, coaugClass_eq]
  simp only [assoc, HomologicalComplex.homologyπ_naturality] at h ⊢
  simp only [Preadditive.add_comp, assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero,
    add_zero] at h
  exact h

end ClassMapTransport

section MapAug

variable (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X)

/-- The sequence `0 ⟶ P(X) ⟶ P(I⁰) ⟶ coker ⟶ 0` for an injective resolution `I` of `X`. -/
def shortComplexMapAug : ShortComplex B :=
  ShortComplex.mk (RightDerivedCoEdge.mapAug P I)
    (cokernel.π (RightDerivedCoEdge.mapAug P I)) (cokernel.condition _)

section

variable [PreservesFiniteLimits P]

/-- The sequence `0 ⟶ P(X) ⟶ P(I⁰) ⟶ coker ⟶ 0` is exact if `P` is left exact. -/
theorem shortExact_mapAug : (shortComplexMapAug P I).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := RightDerivedCoEdge.mono_mapAug P I
  epi_g := inferInstanceAs (Epi (cokernel.π (RightDerivedCoEdge.mapAug P I)))

end

end MapAug

section Main

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects]
  (Q : B ⥤ D) [Q.Additive]

/-- The isomorphism `isoRightDerivedObjComp` with the cohomology written as `homology n`. -/
def isoRightDerivedObjComp' {X : A} (I : InjectiveResolution X) (n : ℕ) :
    ((P ⋙ Q).rightDerived n).obj X ≅
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).homology n :=
  RightDerivedEdge.isoRightDerivedObjComp P Q I n

omit [PreservesFiniteLimits P] in
/-- The edge morphism in terms of a morphism of resolutions, with the cohomology written as
`homology n`. -/
theorem edge_app_eq' (n : ℕ) {X : A} (I : InjectiveResolution X)
    (J : InjectiveResolution (P.obj X))
    (φ : J.cocomplex ⟶ (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
    (hφ : RightDerivedCoEdge.augOf J ≫ φ.f 0 = RightDerivedCoEdge.mapAug P I) :
    (RightDerivedEdge.edge P Q n).app X = (J.isoRightDerivedObj' Q n).hom ≫
      HomologicalComplex.homologyMap
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n ≫
        (isoRightDerivedObjComp' P Q I n).inv :=
  RightDerivedEdge.edge_app_eq P Q n I J φ hφ

variable {X : A} (I : InjectiveResolution X)
  (φ : (injectiveResolution (P.obj X)).cocomplex ⟶
    (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  (hφ : RightDerivedCoEdge.augOf (injectiveResolution (P.obj X)) ≫ φ.f 0 =
    RightDerivedCoEdge.mapAug P I)

/-- The morphism `connecting` of the sequence `0 ⟶ P(X) ⟶ P(I⁰) ⟶ coker ⟶ 0`. -/
def connectingMapAug : cokernel (RightDerivedCoEdge.mapAug P I) ⟶
    cokernel (RightDerivedCoEdge.augOf (injectiveResolution (P.obj X))) :=
  connecting (shortExact_mapAug P I) (injectiveResolution (P.obj X))

omit [HasInjectiveResolutions A] [P.PreservesInjectiveObjects] in
/-- The morphism `connectingMapAug` is induced by `retractionZero`. -/
@[reassoc]
theorem π_comp_connecting_mapAug :
    cokernel.π (RightDerivedCoEdge.mapAug P I) ≫
        connectingMapAug P I =
      RightDerivedCoEdge.retractionZero P I (injectiveResolution (P.obj X)) ≫
        cokernel.π (RightDerivedCoEdge.augOf (injectiveResolution (P.obj X))) :=
  g_comp_connecting (shortExact_mapAug P I) _

omit [HasInjectiveResolutions A] [P.PreservesInjectiveObjects] in
include hφ in
/-- The morphism `coker(P(X) ⟶ P(I⁰)) ⟶ P(I⁰)` given by the difference `retractionZero ≫ φ⁰ - 𝟙`. -/
def comparisonDefect : cokernel (RightDerivedCoEdge.mapAug P I) ⟶
    ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).X 0 :=
  cokernel.desc (RightDerivedCoEdge.mapAug P I)
    (RightDerivedCoEdge.retractionZero P I (injectiveResolution (P.obj X)) ≫ φ.f 0 - 𝟙 _)
    (RightDerivedCoEdge.mapAug_comp_retractionZero_comp_comparison_sub P I _ φ hφ)

omit [HasInjectiveResolutions A] [P.PreservesInjectiveObjects] in
/-- The morphism `comparisonDefect` is induced by `retractionZero ≫ φ⁰ - 𝟙`. -/
@[reassoc]
theorem π_comp_comparisonDefect :
    cokernel.π (RightDerivedCoEdge.mapAug P I) ≫ comparisonDefect P I φ hφ =
      RightDerivedCoEdge.retractionZero P I (injectiveResolution (P.obj X)) ≫ φ.f 0 - 𝟙 _ :=
  cokernel.π_desc _ _ _

omit [HasInjectiveResolutions A] [P.PreservesInjectiveObjects] in
/-- The composite of `connectingMapAug`, `coaugToOne` and `φ¹` is `coaugToOne` up to the boundary
given by `comparisonDefect`. -/
theorem connecting_comp_coaugToOne_comp_φ :
    connectingMapAug P I ≫
        coaugToOne (RightDerivedCoEdge.augOf (injectiveResolution (P.obj X)))
          (RightDerivedCoEdge.augOf_comp_d _) ≫ φ.f 1 =
      coaugToOne (RightDerivedCoEdge.mapAug P I) (RightDerivedCoEdge.mapAug_comp_d P I) +
        comparisonDefect P I φ hφ ≫
          ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).d 0 1 := by
  rw [← cancel_epi (cokernel.π (RightDerivedCoEdge.mapAug P I)), Preadditive.comp_add,
    π_comp_connecting_mapAug_assoc, π_comp_coaugToOne_assoc, ← φ.comm 0 1, π_comp_coaugToOne,
    π_comp_comparisonDefect_assoc, Preadditive.sub_comp, id_comp]
  simp only [assoc]
  abel

include hφ in
/-- The composite of the connecting morphism of `0 ⟶ P(X) ⟶ P(I⁰) ⟶ coker ⟶ 0` and the edge morphism
`R¹Q(P(X)) ⟶ R¹(P ⋙ Q)(X)` is `coaugClass`. -/
theorem deltaOne_comp_edge_app_one :
    deltaOne Q (shortExact_mapAug P I) ≫ (RightDerivedEdge.edge P Q 1).app X =
      coaugClass Q (RightDerivedCoEdge.mapAug P I) (RightDerivedCoEdge.mapAug_comp_d P I) ≫
        (isoRightDerivedObjComp' P Q I 1).inv := by
  have key := map_comp_coaugClass_comp_homologyMap Q (RightDerivedCoEdge.mapAug P I)
    (RightDerivedCoEdge.mapAug_comp_d P I)
    (RightDerivedCoEdge.augOf (injectiveResolution (P.obj X)))
    (RightDerivedCoEdge.augOf_comp_d _) φ
    (connectingMapAug P I)
    (comparisonDefect P I φ hφ) (connecting_comp_coaugToOne_comp_φ P I φ hφ)
  change (Q.map (connectingMapAug P I) ≫
      coaugClass Q (RightDerivedCoEdge.augOf (injectiveResolution (P.obj X)))
          (RightDerivedCoEdge.augOf_comp_d _) ≫
        ((injectiveResolution (P.obj X)).isoRightDerivedObj' Q 1).inv) ≫
      (RightDerivedEdge.edge P Q 1).app X = _
  rw [edge_app_eq' P Q 1 I (injectiveResolution (P.obj X)) φ hφ]
  simp only [assoc, Iso.inv_hom_id_assoc]
  simpa only [assoc] using key =≫ (isoRightDerivedObjComp' P Q I 1).inv

end Main

section FiveTerm

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects]
  (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q] (X : A)

omit [HasInjectiveResolutions B] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects] in
/-- The morphism `R¹(P ⋙ Q)(X) ⟶ Q(R¹P(X))` in terms of an injective resolution of `X`. -/
theorem secondEdge_app_eq_hom_comp {X : A} (I : InjectiveResolution X) :
    (RightDerivedCoEdge.secondEdge P Q 1).app X =
      (isoRightDerivedObjComp' P Q I 1).hom ≫
        RightDerivedCoEdge.homologyToMapHomology Q
            ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 1 ≫
          Q.map (I.isoRightDerivedObj P 1).inv := by
  have h := RightDerivedCoEdge.isoRightDerivedObjComp_inv_comp_secondEdgeApp P Q 1 I
  exact ((isoRightDerivedObjComp' P Q I 1).inv_comp_eq).1 h

/-- Let `P` and `Q` be left exact and let `P` preserve injective objects. Then
`R¹Q(P(X)) ⟶ R¹(P ⋙ Q)(X) ⟶ Q(R¹P(X))` is exact. -/
theorem exact_edge_secondEdge :
    (ShortComplex.mk ((RightDerivedEdge.edge P Q 1).app X)
      ((RightDerivedCoEdge.secondEdge P Q 1).app X)
      (RightDerivedCoEdge.edge_comp_secondEdge P Q 0 X)).Exact := by
  set I := injectiveResolution X with hI
  have hεg : (coaugClass Q (RightDerivedCoEdge.mapAug P I)
        (RightDerivedCoEdge.mapAug_comp_d P I) ≫ (isoRightDerivedObjComp' P Q I 1).inv) ≫
      (RightDerivedCoEdge.secondEdge P Q 1).app X = 0 := by
    rw [secondEdge_app_eq_hom_comp P Q I, assoc, Iso.inv_hom_id_assoc,
      coaugClass_comp_homologyToMapHomology_assoc, zero_comp]
  have hS' := exact_coaugClass Q (RightDerivedCoEdge.mapAug P I)
    (RightDerivedCoEdge.mapAug_comp_d P I) (RightDerivedCoEdge.exact_mapAug P I)
  have e : (ShortComplex.mk (coaugClass Q (RightDerivedCoEdge.mapAug P I)
          (RightDerivedCoEdge.mapAug_comp_d P I))
        (RightDerivedCoEdge.homologyToMapHomology Q
          ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 1)
        (coaugClass_comp_homologyToMapHomology Q _ _)) ≅
      ShortComplex.mk (coaugClass Q (RightDerivedCoEdge.mapAug P I)
            (RightDerivedCoEdge.mapAug_comp_d P I) ≫ (isoRightDerivedObjComp' P Q I 1).inv)
          ((RightDerivedCoEdge.secondEdge P Q 1).app X) hεg :=
    ShortComplex.isoMk (Iso.refl _) (isoRightDerivedObjComp' P Q I 1).symm
      (Q.mapIso (I.isoRightDerivedObj P 1)).symm (by simp)
      (RightDerivedCoEdge.isoRightDerivedObjComp_inv_comp_secondEdgeApp P Q 1 I)
  exact exact_of_factor_of_exact _ (deltaOne Q (shortExact_mapAug P I))
    (deltaOne_comp_edge_app_one P Q I (RightDerivedEdge.resolutionComparison P X)
      (RightDerivedEdge.ι_f_zero_comp_resolutionComparison P X)) hεg
    (ShortComplex.exact_of_iso e hS')

end FiveTerm

end DCAG.Cohomology.RightDerivedDeltaOne

end

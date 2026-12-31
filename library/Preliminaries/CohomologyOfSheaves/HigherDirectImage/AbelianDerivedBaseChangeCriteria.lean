/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianDerivedBaseChangeCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismCriteria
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.AbstractPasting
import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport

/-!
# Invertibility criteria for the derived base change comparison

`DCAG.Cohomology.BaseChange.derived` descends a comparison `τ : F ⋙ G ⟶ G' ⋙ F'` of additive
functors between abelian categories to `RF ⋙ RG ⟶ RG' ⋙ RF'` on bounded below derived categories.
This file says when a component of the descended comparison is invertible: at a complex of acyclic
objects, for two squares stacked vertically or horizontally, and at the first vertex of a
distinguished triangle.

## Main results

* `DCAG.Cohomology.BaseChange.isIso_derived_app_Qh_iff`: the component at a complex `K` at which
  the units of `RF` and `RG'` are invertible.
* `DCAG.Cohomology.BaseChange.isIso_derived_app_Qh_of_acyclic`: the acyclic criterion.
* `DCAG.Cohomology.BaseChange.isIso_derived_comp_app_iff`: two squares stacked vertically.
* `DCAG.Cohomology.BaseChange.isIso_derived_paste_app_iff_left`,
  `DCAG.Cohomology.BaseChange.isIso_derived_paste_app_iff_right`: two squares stacked horizontally.
* `DCAG.Cohomology.BaseChange.isIso_app_obj₁_of_triangle`: two out of three along a distinguished
  triangle.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.Cohomology.BaseChange

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Isomorphisms in commutative diagrams -/

section Diagrams

variable {𝒞 : Type*} [Category* 𝒞]

/-- A morphism `φ` with `u ≫ φ = ψ` for an isomorphism `u` is an isomorphism exactly when `ψ`
is. -/
private theorem isIso_iff_of_isIso_comp_eq {X Y Z : 𝒞} {u : X ⟶ Y} [IsIso u] {φ : Y ⟶ Z} {ψ : X ⟶ Z}
    (h : u ≫ φ = ψ) : IsIso φ ↔ IsIso ψ := by
  subst h
  exact (isIso_comp_left_iff _ _).symm

/-- A fourfold composite whose outer factors are isomorphisms is an isomorphism exactly when the
composite of its two inner factors is. -/
private theorem isIso_comp₄_iff {X₀ X₁ X₂ X₃ X₄ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
    (d : X₃ ⟶ X₄) [IsIso a] [IsIso d] : IsIso (a ≫ b ≫ c ≫ d) ↔ IsIso (b ≫ c) := by
  rw [← Category.assoc b c d]
  exact (isIso_comp_left_iff _ _).trans (isIso_comp_right_iff _ _)

/-- The diagram chase for two squares stacked vertically. -/
private theorem vertical_chase {X₀ X₁ X₂ Y₁ Y₂ Y₃ Z : 𝒞} {q₁ : X₀ ⟶ X₁} {q₂ : X₁ ⟶ X₂} {m : X₀ ⟶ X₂}
    {u₁ : X₁ ⟶ Y₁} {u₂ : X₂ ⟶ Y₂} {s : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Y₃} {v : X₂ ⟶ Z} {c : Z ⟶ Y₃}
    {t : Y₁ ⟶ Y₃} {w : X₂ ⟶ X₂} (hm : m = q₁ ≫ q₂) (hw : w = 𝟙 X₂) (hc : v ≫ c = w ≫ u₂ ≫ r)
    (hnat : q₂ ≫ u₂ = u₁ ≫ s) (ht : t = s ≫ r) : (m ≫ v) ≫ c = (q₁ ≫ u₁) ≫ t := by
  rw [hw, Category.id_comp] at hc
  rw [hm, ht, Category.assoc, Category.assoc, hc, ← Category.assoc q₂, hnat]
  simp only [Category.assoc]

/-- In a commutative square with two opposite isomorphisms `c` and `d`, `a` is an isomorphism
exactly when `b` is. -/
theorem isIso_iff_of_comp_eq_comp {X Y Y' Z : 𝒞} {a : X ⟶ Y} {c : Y ⟶ Z} {b : X ⟶ Y'}
    {d : Y' ⟶ Z} (hc : IsIso c) (hd : IsIso d) (h : a ≫ c = b ≫ d) : IsIso a ↔ IsIso b := by
  rw [← isIso_comp_right_iff a c, h]
  exact isIso_comp_right_iff _ _

end Diagrams

section Pointwise

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
  (τ : F ⋙ G ⟶ G' ⋙ F')
  (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)

/-- If the units of `RF` and of `RG'` are invertible at the bounded below complex `K`, the descended
comparison is invertible at `K` exactly when `τ(K)` followed by the unit of `RF'` at `G'(K)` is. -/
theorem isIso_derived_app_Qh_iff (K : HomotopyCategory.Plus A)
    (hF : IsIso (F.rightDerivedFunctorPlusUnith.app K))
    (hG' : IsIso (G'.rightDerivedFunctorPlusUnith.app K)) :
    IsIso ((derived F F' G G' τ e).app (DerivedCategory.Plus.Qh.obj K)) ↔
      IsIso (DerivedCategory.Plus.Qh.map ((mapPlus τ).app K) ≫
        F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) := by
  have h₁ := isIso_iff_of_isIso_comp_eq (derived_fac_app F F' G G' τ e K)
  rw [onHomotopy_app] at h₁
  exact h₁.trans (isIso_comp₄_iff _ _ _ _)

/-- **The acyclic criterion.** The descended comparison is invertible at a bounded below complex `K`
if the units of `RF` and `RG'` at `K` and of `RF'` at `G'(K)` are invertible and `τ` is invertible
on the terms of `K`. -/
theorem isIso_derived_app_Qh_of_acyclic (K : HomotopyCategory.Plus A)
    (hF : IsIso (F.rightDerivedFunctorPlusUnith.app K))
    (hG' : IsIso (G'.rightDerivedFunctorPlusUnith.app K))
    (hF' : IsIso (F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)))
    (hτ : ∀ n : ℤ, IsIso (τ.app (K.obj.as.X n))) :
    IsIso ((derived F F' G G' τ e).app (DerivedCategory.Plus.Qh.obj K)) := by
  have : IsIso ((mapPlus τ).app K) :=
    DCAG.Cohomology.ProperBaseChange.isIso_mapPlus_app_of_components _ _ τ hτ
  exact (isIso_derived_app_Qh_iff F F' G G' τ e K hF hG').2 (IsIso.comp_isIso' inferInstance hF')

end Pointwise

/-! ### Two squares stacked along the vertical direction -/

section Vertical

variable {A₀ C₀ A B C D : Type*} [Category* A₀] [Category* C₀] [Category* A] [Category* B]
  [Category* C] [Category* D]
  [Abelian A₀] [Abelian C₀] [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A₀] [EnoughInjectives C₀] [EnoughInjectives A] [EnoughInjectives B]
  [EnoughInjectives C]
  (P : A₀ ⥤ A) (P' : C₀ ⥤ C) (H : A₀ ⥤ C₀)
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [P.Additive] [P'.Additive] [H.Additive]
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
  (σ : P ⋙ G' ⟶ H ⋙ P') (τ : F ⋙ G ⟶ G' ⋙ F') (ρ : (P ⋙ F) ⋙ G ⟶ H ⋙ (P' ⋙ F'))
  (hρ : ∀ M : A₀, ρ.app M = τ.app (P.obj M) ≫ F'.map (σ.app M))
  (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus)
  (e' : G'.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
    DerivedCategory.Plus.Qh ⋙ G'.rightDerivedFunctorPlus)

omit [EnoughInjectives A₀] [EnoughInjectives C₀] [EnoughInjectives A] [EnoughInjectives B]
  [EnoughInjectives C] in
include hρ in
/-- The degreewise comparison of the outer rectangle at `K` is that of the lower square at `P(K)`
followed by `F'` applied to that of the upper square. -/
theorem mapPlus_comp_app (K : HomotopyCategory.Plus A₀) :
    (mapPlus ρ).app K =
      (mapPlus τ).app (P.mapHomotopyCategoryPlus.obj K) ≫
        F'.mapHomotopyCategoryPlus.map ((mapPlus σ).app K) := by
  ext
  obtain ⟨⟨L⟩, hL⟩ := K
  refine (congrArg (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
    (?_ : (NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℤ)).app L =
      (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ≫
        (F'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex σ (ComplexShape.up ℤ)).app L))).trans
      (Functor.map_comp _ _ _)
  ext i
  simpa using hρ (L.X i)

omit [EnoughInjectives A₀] [EnoughInjectives A] [EnoughInjectives B] in
include hρ in
/-- The comparison of the outer rectangle at `K` followed by `R(P' ⋙ F') ⟶ RP' ⋙ RF'` is the
comparison of the lower square at `P(K)` followed by `RF'` applied to that of the upper square. -/
theorem comp_rightDerivedFunctorPlusComp_app (K : HomotopyCategory.Plus A₀) :
    (DerivedCategory.Plus.Qh.map ((mapPlus ρ).app K) ≫
        (P' ⋙ F').rightDerivedFunctorPlusUnith.app (H.mapHomotopyCategoryPlus.obj K)) ≫
      (Functor.rightDerivedFunctorPlusComp P' F').app
        (DerivedCategory.Plus.Qh.obj (H.mapHomotopyCategoryPlus.obj K)) =
    (DerivedCategory.Plus.Qh.map ((mapPlus τ).app (P.mapHomotopyCategoryPlus.obj K)) ≫
        F'.rightDerivedFunctorPlusUnith.app
          (G'.mapHomotopyCategoryPlus.obj (P.mapHomotopyCategoryPlus.obj K))) ≫
      F'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map ((mapPlus σ).app K) ≫
          P'.rightDerivedFunctorPlusUnith.app (H.mapHomotopyCategoryPlus.obj K)) :=
  vertical_chase
    (congrArg DerivedCategory.Plus.Qh.map (mapPlus_comp_app P P' H F F' G G' σ τ ρ hρ K) |>.trans
      (DerivedCategory.Plus.Qh.map_comp _ _))
    (map_mapHomotopyCategoryPlusCompIso_inv_app P' F' DerivedCategory.Plus.Qh _)
    (Functor.rightDerivedFunctorPlusComp_fac_app P' F' (H.mapHomotopyCategoryPlus.obj K))
    (F'.rightDerivedFunctorPlusUnith.naturality ((mapPlus σ).app K))
    (F'.rightDerivedFunctorPlus.map_comp _ _)

include hρ in
/-- **Two squares stacked vertically.** Let `P` and `P'` preserve injective objects, let `G'` and
`H` have invertible units, and let `K` be a bounded below complex of injectives at which the
comparison of the upper square is invertible. Then the comparison of the outer rectangle is
invertible at `K` exactly when that of the lower square is invertible at `P(K)`. -/
theorem isIso_derived_comp_app_iff [P.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
    [IsIso G'.rightDerivedFunctorPlusUnith] [IsIso H.rightDerivedFunctorPlusUnith]
    (K : HomotopyCategory.Plus A₀) (hK : ∀ n : ℤ, Injective (K.obj.as.X n))
    (hσ : IsIso ((derived P P' G' H σ e').app (DerivedCategory.Plus.Qh.obj K))) :
    IsIso ((derived (P ⋙ F) (P' ⋙ F') G H ρ e).app (DerivedCategory.Plus.Qh.obj K)) ↔
      IsIso ((derived F F' G G' τ e).app
        (DerivedCategory.Plus.Qh.obj (P.mapHomotopyCategoryPlus.obj K))) := by
  have hPK : ∀ n : ℤ, Injective ((P.mapHomotopyCategoryPlus.obj K).obj.as.X n) := fun n ↦
    Functor.PreservesInjectiveObjects.injective_obj (hK n)
  have h₁ : IsIso ((P ⋙ F).rightDerivedFunctorPlusUnith.app K) := inferInstance
  have h₂ : IsIso (P.rightDerivedFunctorPlusUnith.app K) := inferInstance
  have h₃ : IsIso (F.rightDerivedFunctorPlusUnith.app (P.mapHomotopyCategoryPlus.obj K)) :=
    inferInstance
  have h₄ : IsIso (H.rightDerivedFunctorPlusUnith.app K) := inferInstance
  have h₅ : IsIso (G'.rightDerivedFunctorPlusUnith.app (P.mapHomotopyCategoryPlus.obj K)) :=
    inferInstance
  have hσ' := (isIso_derived_app_Qh_iff P P' G' H σ e' K h₂ h₄).1 hσ
  have hR : IsIso (F'.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Qh.map ((mapPlus σ).app K) ≫
        P'.rightDerivedFunctorPlusUnith.app (H.mapHomotopyCategoryPlus.obj K))) :=
    (F'.rightDerivedFunctorPlus.mapIso (@asIso _ _ _ _ _ hσ')).isIso_hom
  have hc : IsIso ((Functor.rightDerivedFunctorPlusComp P' F').app
      (DerivedCategory.Plus.Qh.obj (H.mapHomotopyCategoryPlus.obj K))) := inferInstance
  exact (isIso_derived_app_Qh_iff (P ⋙ F) (P' ⋙ F') G H ρ e K h₁ h₄).trans
    ((isIso_iff_of_comp_eq_comp hc hR
      (comp_rightDerivedFunctorPlusComp_app P P' H F F' G G' σ τ ρ hρ K)).trans
      (isIso_derived_app_Qh_iff F F' G G' τ e (P.mapHomotopyCategoryPlus.obj K) h₃ h₅).symm)

omit hρ in
/-- `isIso_derived_comp_app_iff` for functors `PF` and `P'F'` equal to the composites `P ⋙ F` and
`P' ⋙ F'`. -/
theorem isIso_derived_comp_app_iff' [P.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]
    [IsIso G'.rightDerivedFunctorPlusUnith] [IsIso H.rightDerivedFunctorPlusUnith]
    (PF : A₀ ⥤ B) [PF.Additive] (hPF : PF = P ⋙ F) (P'F' : C₀ ⥤ D) [P'F'.Additive]
    (hP'F' : P'F' = P' ⋙ F') (ρ' : PF ⋙ G ⟶ H ⋙ P'F')
    (hρ' : ∀ M : A₀, HEq (ρ'.app M) (τ.app (P.obj M) ≫ F'.map (σ.app M)))
    (K : HomotopyCategory.Plus A₀) (hK : ∀ n : ℤ, Injective (K.obj.as.X n))
    (hσ : IsIso ((derived P P' G' H σ e').app (DerivedCategory.Plus.Qh.obj K))) :
    IsIso ((derived PF P'F' G H ρ' e).app (DerivedCategory.Plus.Qh.obj K)) ↔
      IsIso ((derived F F' G G' τ e).app
        (DerivedCategory.Plus.Qh.obj (P.mapHomotopyCategoryPlus.obj K))) := by
  subst hPF hP'F'
  exact isIso_derived_comp_app_iff P P' H F F' G G' σ τ ρ' (fun M ↦ eq_of_heq (hρ' M)) e e'
    K hK hσ

end Vertical

/-! ### Two squares stacked along the base -/

section Horizontal

variable {A B C D C₂ D₂ : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D] [Category* C₂] [Category* D₂]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian C₂] [Abelian D₂]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D]
  [EnoughInjectives C₂]
  (F : A ⥤ B) (F' : C ⥤ D) (F'' : C₂ ⥤ D₂)
  (G : B ⥤ D) (G' : A ⥤ C) (H : D ⥤ D₂) (H' : C ⥤ C₂)
  [F.Additive] [F'.Additive] [F''.Additive]
  [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (τ₁ : F ⋙ G ⟶ G' ⋙ F') (τ₂ : F' ⋙ H ⟶ H' ⋙ F'')
  {K : B ⥤ D₂} {K' : A ⥤ C₂} [K.Additive] [K'.Additive]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]

omit [EnoughInjectives C] [EnoughInjectives D] [F'.Additive] in
/-- Let `ρ : F ⋙ K ⟶ K' ⋙ F''` be the comparison of a rectangle whose horizontal functors are
isomorphic to `G ⋙ H` and `G' ⋙ H'`, and which is through these isomorphisms the paste of `τ₁` and
`τ₂`. Then the descended comparison of the rectangle is invertible at `X` exactly when that of the
paste is. -/
theorem isIso_derived_app_iff_paste (α : G ⋙ H ≅ K) (β : G' ⋙ H' ≅ K')
    (ρ : F ⋙ K ⟶ K' ⋙ F'')
    (hρ : Functor.whiskerLeft F α.hom ≫ ρ ≫ Functor.whiskerRight β.inv F'' =
      pasteTrans F F' F'' G G' H H' τ₁ τ₂)
    (X : DerivedCategory.Plus A) :
    IsIso ((derived F F'' K K' ρ (exactUnitIso K)).app X) ↔
      IsIso ((derived F F'' (G ⋙ H) (G' ⋙ H') (pasteTrans F F' F'' G G' H H' τ₁ τ₂)
        (exactUnitIso (G ⋙ H))).app X) := by
  rw [← hρ, NatTrans.congr_app (derived_transport F F'' α β ρ) X]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  exact ⟨fun _ ↦ inferInstance,
    fun h ↦ (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 h)⟩

/-- If the descended comparison of the second square is invertible, that of the paste is invertible
at `X` exactly when `RH` of that of the first square at `X` is. -/
theorem isIso_derived_paste_app_iff_left
    [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    [PreservesFiniteLimits H'] [PreservesFiniteColimits H']
    (h₂ : IsIso (derived F' F'' H H' τ₂ (exactUnitIso H))) (X : DerivedCategory.Plus A) :
    IsIso ((derived F F'' (G ⋙ H) (G' ⋙ H') (pasteTrans F F' F'' G G' H H' τ₁ τ₂)
        (exactUnitIso (G ⋙ H))).app X) ↔
      IsIso (H.rightDerivedFunctorPlus.map ((derived F F' G G' τ₁ (exactUnitIso G)).app X)) := by
  rw [NatTrans.congr_app (derived_paste F F' F'' G G' H H' τ₁ τ₂) X]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  have : IsIso ((derived F' F'' H H' τ₂ (exactUnitIso H)).app
      (G'.rightDerivedFunctorPlus.obj X)) := inferInstance
  rw [isIso_comp₄_iff]
  exact isIso_comp_right_iff _ _

/-- If the descended comparison of the first square is invertible at `X`, that of the paste is
invertible at `X` exactly when that of the second square is invertible at `RG'(X)`. -/
theorem isIso_derived_paste_app_iff_right
    [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    [PreservesFiniteLimits H'] [PreservesFiniteColimits H'] (X : DerivedCategory.Plus A)
    (h₁ : IsIso ((derived F F' G G' τ₁ (exactUnitIso G)).app X)) :
    IsIso ((derived F F'' (G ⋙ H) (G' ⋙ H') (pasteTrans F F' F'' G G' H H' τ₁ τ₂)
        (exactUnitIso (G ⋙ H))).app X) ↔
      IsIso ((derived F' F'' H H' τ₂ (exactUnitIso H)).app (G'.rightDerivedFunctorPlus.obj X)) := by
  rw [NatTrans.congr_app (derived_paste F F' F'' G G' H H' τ₁ τ₂) X]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [isIso_comp₄_iff]
  exact isIso_comp_left_iff _ _

end Horizontal

/-! ### Triangles -/

section Triangle

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  {Φ Ψ : 𝒞 ⥤ 𝒟} [Φ.CommShift ℤ] [Ψ.CommShift ℤ] [Φ.IsTriangulated] [Ψ.IsTriangulated]
  (τ : Φ ⟶ Ψ) [NatTrans.CommShift τ ℤ]

/-- The morphism of triangles induced by a natural transformation compatible with the shift. -/
def triangleHom (T : Triangle 𝒞) : Φ.mapTriangle.obj T ⟶ Ψ.mapTriangle.obj T where
  hom₁ := τ.app T.obj₁
  hom₂ := τ.app T.obj₂
  hom₃ := τ.app T.obj₃
  comm₁ := τ.naturality T.mor₁
  comm₂ := τ.naturality T.mor₂
  comm₃ := by
    simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Category.assoc,
      NatTrans.shift_app_comm, NatTrans.naturality_assoc]

/-- **Two out of three along a distinguished triangle.** A natural transformation of triangulated
functors compatible with the shift is invertible at the first vertex of a distinguished triangle if
it is invertible at the other two. -/
theorem isIso_app_obj₁_of_triangle (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞)
    (h₂ : IsIso (τ.app T.obj₂)) (h₃ : IsIso (τ.app T.obj₃)) : IsIso (τ.app T.obj₁) :=
  isIso₁_of_isIso₂₃ (triangleHom τ T) (Φ.map_distinguished T hT) (Ψ.map_distinguished T hT)
    h₂ h₃

end Triangle

end DCAG.Cohomology.BaseChange

end

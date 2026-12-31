/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/QuasicoherentAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingBoundedBelow
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingUnbounded.Tower
public import SchemeTheory.CohomologyOfSchemes.TruncationTowerBridge
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# Right derived functors on complexes with quasi-coherent cohomology

Let `F` be an additive functor from the modules on a scheme `X` to an abelian category with exact
countable products, and let `F` commute with countable products.  If `RᵖF` is zero on quasi-coherent
modules for `p ≥ N`, then `RF` maps a complex with quasi-coherent cohomology in degrees at most `b`
to degrees at most `b + N - 1`.

For bounded complexes this follows by dévissage.  In general `E` is the derived limit of its
truncations.  This gives the bound `b + N`, and the triangle of the truncations at `b` gives
`b + N - 1`.

## Main results

* `isLE_obj_of_isZero`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08D3, 08D4, 08U1
-/

@[expose] public noncomputable section

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry

universe u

namespace DCAG.QuasicoherentAmplitude

open ZeroObject

/-! ### Right derived functors of modules -/

section DerivedBounds

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ R)
  (hcomp : ∀ I : CochainComplex A ℤ, I.IsKInjective →
    IsIso (β.app ((HomotopyCategory.quotient A _).obj I)))

include hcomp in
/-- If `RᵖF` is zero on `M` for `p > d`, then the derived functor maps `M` in degree `n` to degrees
at most `n + d`. -/
private lemma isLE_obj_single_of_vanishing [R.CommShift ℤ]
    (M : A) (d : ℤ)
    (hM : ∀ p : ℤ, d < p → IsZero ((F.rightDerivedPlus p).obj M)) (n : ℤ) :
    (R.obj ((DerivedCategory.singleFunctor A n).obj M)).IsLE (n + d) := by
  obtain ⟨e⟩ := CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus
    F R β hcomp ((DerivedCategory.Plus.singleFunctor A 0).obj M) 0 (by
      change ((DerivedCategory.singleFunctor A 0).obj M).IsGE 0
      infer_instance)
  have hzero : (R.obj ((DerivedCategory.singleFunctor A 0).obj M)).IsLE d := by
    rw [DerivedCategory.isLE_iff]
    intro p hp
    exact (hM p hp).of_iso ((DerivedCategory.homologyFunctor B p).mapIso e)
  have hs : ((R.obj ((DerivedCategory.singleFunctor A 0).obj M))⟦-n⟧).IsLE (n + d) :=
    DerivedCategory.TStructure.t.isLE_shift
      (R.obj ((DerivedCategory.singleFunctor A 0).obj M)) d (-n) (n + d) (by lia)
  have hs' : DerivedCategory.TStructure.t.IsLE
      ((R ⋙ shiftFunctor (DerivedCategory B) (-n)).obj
        ((DerivedCategory.singleFunctor A 0).obj M)) (n + d) := hs
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (((R.commShiftIso (-n)).app ((DerivedCategory.singleFunctor A 0).obj M)).symm ≪≫
      R.mapIso (((DerivedCategory.singleFunctors A).shiftIso (-n) n 0 (by lia)).app M))
    (n + d)

end DerivedBounds

/-! ### Truncations -/

section Truncations

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- In a distinguished triangle the second morphism is an isomorphism on `Hⁱ` if `Hⁱ` and `Hⁱ⁺¹` of
the first object are zero. -/
private lemma isIso_homology_map_mor₂ (T : Triangle (DerivedCategory A))
    (hT : T ∈ distTriang (DerivedCategory A)) (i : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor A i).obj T.obj₁))
    (h₁' : IsZero ((DerivedCategory.homologyFunctor A (i + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.homologyFunctor A i).map T.mor₂) := by
  have : Mono ((DerivedCategory.homologyFunctor A i).map T.mor₂) :=
    ((DerivedCategory.homologyFunctor A 0).homologySequence_mono_shift_map_mor₂_iff T hT i).2
      (h₁.eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor A i).map T.mor₂) :=
    ((DerivedCategory.homologyFunctor A 0).homologySequence_epi_shift_map_mor₂_iff
      T hT i (i + 1) rfl).2 (h₁'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- In a distinguished triangle the first morphism is an isomorphism on `Hⁱ` if `Hⁱ` and `Hⁱ⁻¹` of
the third object are zero. -/
private lemma isIso_homology_map_mor₁ (T : Triangle (DerivedCategory A))
    (hT : T ∈ distTriang (DerivedCategory A)) (i : ℤ)
    (h₃ : IsZero ((DerivedCategory.homologyFunctor A i).obj T.obj₃))
    (h₃' : IsZero ((DerivedCategory.homologyFunctor A (i - 1)).obj T.obj₃)) :
    IsIso ((DerivedCategory.homologyFunctor A i).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor A i).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor A 0).homologySequence_epi_shift_map_mor₁_iff T hT i).2
      (h₃.eq_of_tgt _ _)
  have : Mono ((DerivedCategory.homologyFunctor A i).map T.mor₁) :=
    ((DerivedCategory.homologyFunctor A 0).homologySequence_mono_shift_map_mor₁_iff
      T hT (i - 1) i (by lia)).2 (h₃'.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- For `i ≥ a` the morphism `E ⟶ τ_{≥ a} E` is an isomorphism on `Hⁱ`. -/
private lemma isIso_homology_truncGEπ (E : DerivedCategory A) (a i : ℤ) (hi : a ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncGEπ a).app E)) := by
  let T := (DerivedCategory.TStructure.t.triangleLEGE (a - 1) a (by lia)).obj E
  have ht := DerivedCategory.TStructure.t.triangleLEGE_distinguished (a - 1) a (by lia) E
  -- `T.obj₁` is `τ_{≤ a-1}E` by `rfl`; `inferInstanceAs` crosses that, instance search does not
  have : T.obj₁.IsLE (a - 1) :=
    inferInstanceAs (((DerivedCategory.TStructure.t.truncLE (a - 1)).obj E).IsLE (a - 1))
  exact isIso_homology_map_mor₂ T ht i (T.obj₁.isZero_of_isLE (a - 1) i (by lia))
    (T.obj₁.isZero_of_isLE (a - 1) (i + 1) (by lia))

/-- For `i ≤ a` the morphism `τ_{≤ a} E ⟶ E` is an isomorphism on `Hⁱ`. -/
private lemma isIso_homology_truncLEι (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncLEι a).app E)) := by
  let T := (DerivedCategory.TStructure.t.triangleLEGE a (a + 1) rfl).obj E
  have ht := DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl E
  -- `T.obj₃` is `τ_{≥ a+1}E` by `rfl`; `inferInstanceAs` crosses that, instance search does not
  have : T.obj₃.IsGE (a + 1) :=
    inferInstanceAs (((DerivedCategory.TStructure.t.truncGE (a + 1)).obj E).IsGE (a + 1))
  exact isIso_homology_map_mor₁ T ht i (T.obj₃.isZero_of_isGE (a + 1) i (by lia))
    (T.obj₃.isZero_of_isGE (a + 1) (i - 1) (by lia))

end Truncations

/-! ### The cohomology objects of truncations -/

section CohomologyProperty

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  (E : DerivedCategory A) (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))

include hE in
/-- If the cohomology objects of `E` have a property `P`, then so do those of `τ_{≤ a} E`. -/
private lemma homology_truncLE_property (a i : ℤ) :
    P ((DerivedCategory.homologyFunctor A i).obj
      ((DerivedCategory.TStructure.t.truncLE a).obj E)) := by
  by_cases hi : i ≤ a
  · have := isIso_homology_truncLEι E a i hi
    exact P.prop_of_iso (asIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncLEι a).app E))).symm (hE i)
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE _ a i (by lia))

include hE in
/-- If the cohomology objects of `E` have a property `P`, then so do those of `τ_{≥ a} E`. -/
private lemma homology_truncGE_property (a i : ℤ) :
    P ((DerivedCategory.homologyFunctor A i).obj
      ((DerivedCategory.TStructure.t.truncGE a).obj E)) := by
  by_cases hi : a ≤ i
  · have := isIso_homology_truncGEπ E a i hi
    exact P.prop_of_iso (asIso ((DerivedCategory.homologyFunctor A i).map
      ((DerivedCategory.TStructure.t.truncGEπ a).app E))) (hE i)
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isGE _ a i (by lia))

end CohomologyProperty

/-! ### Bounded complexes -/

section UpperBounds

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ] [R.IsTriangulated]
  (d : ℤ) (hSingle : ∀ M, P M → ∀ n : ℤ,
    (R.obj ((DerivedCategory.singleFunctor A n).obj M)).IsLE (n + d))

omit [P.ContainsZero] [R.CommShift ℤ] [R.IsTriangulated] in
include hSingle in
/-- The bound for a complex with cohomology in one degree. -/
private lemma isLE_obj_of_pure (E : DerivedCategory A)
    (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
    (b : ℤ) [E.IsGE b] [E.IsLE b] : (R.obj E).IsLE (b + d) := by
  obtain ⟨M, ⟨e⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE b
  have hM : P M := P.prop_of_iso
    ((DerivedCategory.homologyFunctor A b).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A b).app M) (hE b)
  have := hSingle M hM b
  exact DerivedCategory.TStructure.t.isLE_of_iso (R.mapIso e.symm) (b + d)

/-- If the images of `τ_{≤ b-1} E` and `τ_{≥ b} E` lie in degrees at most `c`, then so does the
image of `E`. -/
private lemma isLE_obj_of_isLE_truncLE_truncGE (E : DerivedCategory A) (b c : ℤ)
    (h₁ : (R.obj ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E)).IsLE c)
    (h₃ : (R.obj ((DerivedCategory.TStructure.t.truncGE b).obj E)).IsLE c) : (R.obj E).IsLE c :=
  DerivedCategory.TStructure.t.isLE₂
    (R.mapTriangle.obj ((DerivedCategory.TStructure.t.triangleLEGE (b - 1) b (by lia)).obj E))
    (R.map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - 1) b (by lia) E)) c h₁ h₃

include hSingle in
/-- The bound for a complex with bounded cohomology. -/
private lemma isLE_obj_of_bounded (E : DerivedCategory A)
    (hE : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
    (a b : ℤ) [E.IsGE a] [E.IsLE b] : (R.obj E).IsLE (b + d) := by
  suffices ∀ (m : ℕ) (E : DerivedCategory A)
      (_ : ∀ i, P ((DerivedCategory.homologyFunctor A i).obj E))
      (a b : ℤ), b < a + m → E.IsGE a → E.IsLE b → (R.obj E).IsLE (b + d) from
    this (b - a + 1).toNat E hE a b (by lia) inferInstance inferInstance
  intro m
  induction m with
  | zero =>
      intro E _ a b hab hGE hLE
      have hz : IsZero E := (IsZero.iff_id_eq_zero E).2
        (DerivedCategory.TStructure.t.zero (𝟙 E) b a (by lia))
      exact DerivedCategory.TStructure.t.isLE_of_iso (R.map_isZero hz).isoZero.symm (b + d)
  | succ m ih =>
      intro E hE a b hab hGE hLE
      have h₁ : (R.obj ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E)).IsLE (b - 1 + d) :=
        ih _ (homology_truncLE_property P E hE (b - 1)) a (b - 1) (by lia)
          (by infer_instance) (by infer_instance)
      have : ((DerivedCategory.TStructure.t.truncGE b).obj E).IsGE b := inferInstance
      have : ((DerivedCategory.TStructure.t.truncGE b).obj E).IsLE b := inferInstance
      have h₃ := isLE_obj_of_pure P R d hSingle _ (homology_truncGE_property P E hE b) b
      exact isLE_obj_of_isLE_truncLE_truncGE R E b (b + d)
        (DerivedCategory.TStructure.t.isLE_of_le _ (b - 1 + d) (b + d) (by lia)) h₃

end UpperBounds

/-! ### Derived limits -/

section DerivedLimit

/-- A countable product of complexes in degrees at most `b` lies in degrees at most `b`. -/
private lemma isLE_product {B : Type*} [Category B] [Abelian B]
    [HasDerivedCategory B] [HasProductsOfShape ℕ B]
    [HasExactLimitsOfShape (Discrete ℕ) B]
    [HasProductsOfShape ℕ (DerivedCategory B)]
    (E : ℕ → DerivedCategory B) (b : ℤ) (hE : ∀ n, (E n).IsLE b) :
    (∏ᶜ E).IsLE b := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have := DerivedCategory.isIso_piComparison_homologyFunctor E i
  refine IsZero.of_iso ?_ (asIso (piComparison (DerivedCategory.homologyFunctor B i) E))
  rw [IsZero.iff_id_eq_zero]
  exact Pi.hom_ext _ _ fun n ↦ (DerivedCategory.isZero_of_isLE (E n) b i hi).eq_of_tgt _ _

/-- A derived limit of complexes in degrees at most `b` lies in degrees at most `b + 1`. -/
private lemma isLE_of_isDerivedLimit {B : Type*} [Category B] [Abelian B]
    [HasDerivedCategory B] [HasProductsOfShape ℕ B]
    [HasExactLimitsOfShape (Discrete ℕ) B]
    [HasProductsOfShape ℕ (DerivedCategory B)]
    (E : ℕᵒᵖ ⥤ DerivedCategory B) (L : DerivedCategory B)
    (hL : IsDerivedLimit E L) (b : ℤ) (hE : ∀ n : ℕ, (E.obj ⟨n⟩).IsLE b) :
    L.IsLE (b + 1) := by
  obtain ⟨p, δ, hT⟩ := hL
  have hp := isLE_product (fun n : ℕ ↦ E.obj ⟨n⟩) b hE
  let T := Triangle.mk p (Pi.lift fun n : ℕ ↦
    Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) (n + 1) ≫ E.map (homOfLE (Nat.le_succ n)).op) δ
  have hshift : ((∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩)⟦(-1 : ℤ)⟧).IsLE (b + 1) :=
    DerivedCategory.TStructure.t.isLE_shift _ b (-1) (b + 1) (by lia)
  have : T.invRotate.obj₃.IsLE b := hp
  exact DerivedCategory.TStructure.t.isLE₂ T.invRotate (inv_rot_of_distTriang T hT) (b + 1)
    hshift (DerivedCategory.TStructure.t.isLE_of_le _ b (b + 1) (by lia))

end DerivedLimit

/-! ### Complexes with quasi-coherent cohomology -/

/-- The property of a module on a scheme to be quasi-coherent. -/
private abbrev quasicoherentModules (X : Scheme.{u}) : ObjectProperty X.Modules :=
  SheafOfModules.isQuasicoherent X.ringCatSheaf

private instance (X : Scheme.{u}) : (quasicoherentModules X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms

private instance (X : Scheme.{u}) : (quasicoherentModules X).ContainsZero :=
  inferInstanceAs (SheafOfModules.isQuasicoherent X.ringCatSheaf).ContainsZero

section Bound

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] [HasProductsOfShape ℕ B]
  [HasExactLimitsOfShape (Discrete ℕ) B] (X : Scheme.{u}) (F : X.Modules ⥤ B) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F]
  (RF : DerivedCategory X.Modules ⥤ DerivedCategory B)
  (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor alpha (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]
  (N : ℕ)

include alpha in
/-- Let `RF` map every quasi-coherent module in degree `n` to degrees at most `n + N - 1`.  If the
cohomology sheaves of `K` are quasi-coherent and lie in degrees at most `c`, then `RF K` lies in
degrees at most `c + N`.  Here `K` is the derived limit of its truncations, which are bounded. -/
private lemma isLE_obj_add_of_isLE_obj_single [RF.CommShift ℤ] [RF.IsTriangulated]
    [HasProductsOfShape ℕ (DerivedCategory B)]
    (hSingle : ∀ M, quasicoherentModules X M → ∀ n : ℤ,
      (RF.obj ((DerivedCategory.singleFunctor X.Modules n).obj M)).IsLE (n + ((N : ℤ) - 1)))
    (K : DerivedCategory X.Modules)
    (hK : ∀ i, quasicoherentModules X ((DerivedCategory.homologyFunctor X.Modules i).obj K))
    (c : ℤ) (hc : K.IsLE c) : (RF.obj K).IsLE (c + N) := by
  obtain ⟨hprod, _, _⟩ := DerivedCategory.exists_isDerivedLimit_of_forall_isGE
    (DerivedLimit.truncGETower X.Modules K)
    (fun n ↦ ⟨-(n : ℤ), by rw [DerivedLimit.truncGETower_obj]; infer_instance⟩)
  let := hprod
  obtain ⟨p, δ₀, hp_triangle, _⟩ :=
    DCAG.TruncationTower.exists_isDerivedLimit_truncGETower_of_isQuasicoherent X K hK
  obtain ⟨hp', δ, hδ⟩ := DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor
    (F := F) (RF := RF) (α := alpha) (DerivedLimit.truncGETower X.Modules K) K p
    ⟨δ₀, hp_triangle⟩
  let := hp'
  have hbound (n : ℕ) : (RF.obj ((DerivedLimit.truncGETower X.Modules K).obj ⟨n⟩)).IsLE
      (c + ((N : ℤ) - 1)) :=
    isLE_obj_of_bounded (quasicoherentModules X) RF ((N : ℤ) - 1) hSingle _
      (homology_truncGE_property (quasicoherentModules X) K hK (-(n : ℤ))) (-(n : ℤ)) c
  have h := isLE_of_isDerivedLimit (DerivedLimit.truncGETower X.Modules K ⋙ RF) (RF.obj K)
    ⟨_, δ, hδ⟩ (c + ((N : ℤ) - 1)) hbound
  convert h using 1
  lia

include alpha in
/-- Let `F` be an additive functor from the modules on a scheme that commutes with countable
products, and let its derived functors be zero on quasi-coherent modules from the degree `N` on.  If
the cohomology sheaves of `E` are quasi-coherent and lie in degrees at most `b`, then `RF E` lies in
degrees at most `b + N - 1`. -/
@[stacks 08D4 "part (3), upper bound"]
theorem isLE_obj_of_isZero
    (hRF : ∀ (M : X.Modules), M.IsQuasicoherent → ∀ (p : ℤ), (N : ℤ) ≤ p →
      IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) : (RF.obj E).IsLE (b + (N : ℤ) - 1) := by
  let := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) ℤ
  have := DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF alpha
  have hcomp := CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective F RF alpha
    (fun K ↦ DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K)
  have hSingle : ∀ M, quasicoherentModules X M → ∀ n : ℤ,
      (RF.obj ((DerivedCategory.singleFunctor X.Modules n).obj M)).IsLE (n + ((N : ℤ) - 1)) :=
    fun M hM n ↦ isLE_obj_single_of_vanishing F RF alpha hcomp M ((N : ℤ) - 1)
      (fun p hp ↦ hRF M hM p (by lia)) n
  let : HasProductsOfShape ℕ (DerivedCategory B) :=
    DerivedCategory.hasProductsOfShape
  let P := quasicoherentModules X
  have : ((DerivedCategory.TStructure.t.truncGE b).obj E).IsGE b := inferInstance
  have : ((DerivedCategory.TStructure.t.truncGE b).obj E).IsLE b := inferInstance
  have h₁ := isLE_obj_add_of_isLE_obj_single X F RF alpha N hSingle _
    (homology_truncLE_property P E hcoh (b - 1)) (b - 1) inferInstance
  have h₃ := isLE_obj_of_pure P RF ((N : ℤ) - 1) hSingle _
    (homology_truncGE_property P E hcoh b) b
  exact isLE_obj_of_isLE_truncLE_truncGE RF E b (b + N - 1)
    (DerivedCategory.TStructure.t.isLE_of_le _ (b - 1 + N) _ (by lia))
    (DerivedCategory.TStructure.t.isLE_of_le _ (b + ((N : ℤ) - 1)) _ (by lia))

end Bound

end DCAG.QuasicoherentAmplitude

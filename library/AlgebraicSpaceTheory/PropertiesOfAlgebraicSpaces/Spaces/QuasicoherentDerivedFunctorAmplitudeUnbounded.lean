/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedFunctorAmplitudeUnbounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedLimitsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorAmplitude
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# The amplitude of a derived functor on `D_QCoh`

Let `X` be an algebraic space, `F : Mod(𝒪_X) ⥤ Ab` an additive functor that commutes with countable
products, and `RF` a right derived functor of `F` on the unbounded derived category. Let `N` be an
integer with `R^pF(M) = 0` for all quasi-coherent `M` and `p ≥ N`.

## Main results

* `AlgebraicGeometry.Space.isLE_rightDerived_obj_of_isLE`: if `E` in `D_QCoh(𝒪_X)` lies in degrees
  `≤ c`, then `RF E` lies in degrees `≤ c + N - 1`.
* `AlgebraicGeometry.Space.isDerivedLimit_truncGETower_modules`: an object `E` of `D_QCoh(𝒪_X)` is a
  derived limit of its truncations `τ_{≥ -n} E`.

## References

* [Stacks Project, Tag 07KY](https://stacks.math.columbia.edu/tag/07KY)
* [Stacks Project, Tag 08F6](https://stacks.math.columbia.edu/tag/08F6)
* [Stacks Project, Tag 08F7](https://stacks.math.columbia.edu/tag/08F7)
* [Stacks Project, Tag 08J5](https://stacks.math.columbia.edu/tag/08J5)
* [Stacks Project, Tag 08U1](https://stacks.math.columbia.edu/tag/08U1)
* [Stacks Project, Tag 0BK7](https://stacks.math.columbia.edu/tag/0BK7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.DerivedLimit DCAG.SmallDerivedCategory

universe u

/-- The triangle that relates the truncations `τ_{≥ a} E` and `τ_{≥ b} E` for `b = a + 1`. -/
private theorem DerivedCategory.exists_truncGESucc_triangle' {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (E : DerivedCategory C) (a b : ℤ) (hb : a + 1 = b) :
    ∃ (f : (DerivedCategory.singleFunctor C a).obj
        ((DerivedCategory.homologyFunctor C a).obj E) ⟶
        (DerivedCategory.TStructure.t.truncGE a).obj E)
      (δ : (DerivedCategory.TStructure.t.truncGE b).obj E ⟶
        ((DerivedCategory.singleFunctor C a).obj
          ((DerivedCategory.homologyFunctor C a).obj E))⟦(1 : ℤ)⟧),
      Triangle.mk f ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b (by lia)).app E) δ ∈
        distTriang (DerivedCategory C) := by
  subst hb
  exact DerivedCategory.exists_truncGESucc_triangle E a

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The `𝒪_X`-modules on an algebraic space have countable products. -/
theorem hasProductsOfShape_nat_modules_ringUniverse :
    HasProductsOfShape ℕ (Modules.{u, u} B S hS X hX) :=
  SheafOfModules.hasLimitsOfShape.{u, u, 0, u + 1, 0, u} (Discrete ℕ)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O))

/-- The category of `𝒪_X`-modules on an algebraic space has enough injectives. -/
theorem enoughInjectives_modules_ringUniverse :
    EnoughInjectives (Modules.{u, u} B S hS X hX) :=
  enoughInjectives_modules B S hS X hX

/-- The category of `𝒪_X`-modules on an algebraic space is Grothendieck abelian. -/
theorem isGrothendieckAbelian_modules_ringUniverse :
    IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X hX) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X hX).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X)
    infer_instance
  exact SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
attribute [local instance] enoughInjectives_modules_ringUniverse
attribute [local instance] isGrothendieckAbelian_modules_ringUniverse

/-- Quasi-coherence of `𝒪_X`-modules as a property of objects. -/
private abbrev qcohU : ObjectProperty (Modules.{u, u} B S hS X hX) :=
  SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O))

/-- The truncation `τ_{≥ -n} E` lies in degrees `≥ -n`. -/
private theorem isGE_truncGETower_obj (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (n : ℕ) : ((truncGETower (Modules.{u, u} B S hS X hX) E).obj ⟨n⟩).IsGE (-(n : ℤ)) := by
  rw [truncGETower_obj]
  infer_instance

/-- The truncations `τ_{≥ -n} E` of an object of `D(𝒪_X)` have a product in `D(𝒪_X)`. -/
theorem hasProduct_truncGETower_modules
    (E : DerivedCategory (Modules.{u, u} B S hS X hX)) :
    HasProduct fun n : ℕ ↦ (truncGETower (Modules.{u, u} B S hS X hX) E).obj ⟨n⟩ := by
  obtain ⟨hp, -⟩ := DerivedCategory.exists_isDerivedLimit_of_forall_isGE
    (truncGETower (Modules.{u, u} B S hS X hX) E)
    (fun n ↦ ⟨-(n : ℤ), isGE_truncGETower_obj B S hS X hX E n⟩)
  exact hp

attribute [local instance] hasProduct_truncGETower_modules

/-- An object `E` of `D(𝒪_X)` with quasi-coherent cohomology sheaves is a derived limit of its
truncations `τ_{≥ -n} E`. -/
@[stacks 08F6 "E is a derived limit of its truncations"]
theorem isDerivedLimit_truncGETower_modules
    (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) q).obj E).IsQuasicoherentOnSite) :
    IsDerivedLimit (truncGETower (Modules.{u, u} B S hS X hX) E) E := by
  obtain ⟨hprod, L, hL⟩ :=
    DerivedCategory.exists_isDerivedLimit_of_forall_isGE
      (truncGETower (Modules.{u, u} B S hS X hX) E)
      (fun n ↦ ⟨-(n : ℤ), isGE_truncGETower_obj B S hS X hX E n⟩)
  obtain ⟨p, δ, hT⟩ := hL
  obtain ⟨c, hc⟩ := (Triangle.mk p _ δ).coyoneda_exact₂ hT
    (truncGETowerCone E) (truncGETowerCone_comp_diff E)
  change truncGETowerCone E = c ≫ p at hc
  have hciso : IsIso c := isIso_of_isDerivedLimit_truncGETower B S hS X hX E hE
    L c p δ hT (fun n ↦ by rw [← Category.assoc, ← hc]; exact truncGETowerCone_comp_π E n)
  exact isDerivedLimit_of_iso _ ⟨p, δ, hT⟩ (asIso c).symm

variable (F : Modules.{u, u} B S hS X hX ⥤ AddCommGrpCat.{u}) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F]
  (RF : DerivedCategory (Modules.{u, u} B S hS X hX) ⥤ DerivedCategory AddCommGrpCat.{u})
  (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ))]

omit [PreservesLimitsOfShape (Discrete ℕ) F] in
include F α in
/-- The unit of a right derived functor of `F` is invertible at every K-injective complex. -/
private theorem isIso_app_isKInjective (I : CochainComplex (Modules.{u, u} B S hS X hX) ℤ)
    (hI : I.IsKInjective) :
    IsIso (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X hX)
      (ComplexShape.up ℤ)).obj I)) :=
  CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective F RF α
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) I hI

omit [PreservesLimitsOfShape (Discrete ℕ) F] in
include F α in
/-- If `R^pF` vanishes on quasi-coherent modules for `p ≥ N`, then `RF` carries an object of
`D_QCoh(𝒪_X)` in degrees `[a, b]` to an object in degrees `≤ b + N - 1`. -/
private theorem isLE_rightDerived_obj_of_bounded (N : ℕ)
    (hRF : ∀ M : Modules.{u, u} B S hS X hX, M.IsQuasicoherentOnSite →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) q).obj E).IsQuasicoherentOnSite)
    (a b : ℤ) (hGE : E.IsGE a) (hLE : E.IsLE b) :
    (RF.obj E).IsLE (b + (N : ℤ) - 1) := by
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF α
  have := hGE
  have := hLE
  have hSingle : ∀ M : Modules.{u, u} B S hS X hX, qcohU B S hS X hX M → ∀ n : ℤ,
      (RF.obj ((DerivedCategory.singleFunctor
        (Modules.{u, u} B S hS X hX) n).obj M)).IsLE (n + ((N : ℤ) - 1)) :=
    fun M hM n ↦ DCAG.SmallDerivedCategory.isLE_obj_singleFunctor_obj F RF α
      (isIso_app_isKInjective B S hS X hX F RF α) M ((N : ℤ) - 1)
      (fun p hp ↦ hRF M hM p (by lia)) n
  have := DCAG.SmallDerivedCategory.isLE_obj_of_isGE_of_isLE
    (qcohU B S hS X hX) RF ((N : ℤ) - 1) hSingle E hqc a b
  exact DerivedCategory.TStructure.t.isLE_of_le _ (b + ((N : ℤ) - 1))
    (b + (N : ℤ) - 1) (by lia)

omit [PreservesLimitsOfShape (Discrete ℕ) F] in
include F α in
/-- For `n ≥ N - i` the map `Hⁱ(RF (τ_{≥ -n-1} E)) ⟶ Hⁱ(RF (τ_{≥ -n} E))` is surjective. -/
private theorem surjective_homology_rightDerived_truncGETower (N : ℕ)
    (hRF : ∀ M : Modules.{u, u} B S hS X hX, M.IsQuasicoherentOnSite →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) q).obj E).IsQuasicoherentOnSite)
    (i : ℤ) (n : ℕ) (hnn : (N : ℤ) - i ≤ (n : ℤ)) :
    Function.Surjective ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((truncGETower (Modules.{u, u} B S hS X hX) E).map
        (homOfLE (Nat.le_succ n)).op))) := by
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF α
  obtain ⟨f, δ, hT⟩ := DerivedCategory.exists_truncGESucc_triangle' E
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by push_cast; ring)
  have hMqc : ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X hX)
      (-((n + 1 : ℕ) : ℤ))).obj E).IsQuasicoherentOnSite := hqc _
  have hsingle := isLE_obj_singleFunctor_obj F RF α (isIso_app_isKInjective B S hS X hX F RF α) _
    ((N : ℤ) - 1) (fun p hp ↦ hRF _ hMqc p (by lia)) (-((n + 1 : ℕ) : ℤ))
  have hz : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} (i + 1)).obj
      (RF.obj ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X hX)
        (-((n + 1 : ℕ) : ℤ))).obj ((DerivedCategory.homologyFunctor
          (Modules.{u, u} B S hS X hX) (-((n + 1 : ℕ) : ℤ))).obj E)))) := by
    have := hsingle
    exact DerivedCategory.isZero_of_isLE _ (-((n + 1 : ℕ) : ℤ) + ((N : ℤ) - 1)) (i + 1)
      (by push_cast at hnn ⊢; lia)
  have hepi : Epi ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
        (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia)).app E))) :=
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u}
      0).homologySequence_epi_shift_map_mor₂_iff _ (RF.map_distinguished _ hT) i (i + 1)
        rfl).2 (hz.eq_of_tgt _ _)
  rw [truncGETower_map_homOfLE_succ]
  exact (AddCommGrpCat.epi_iff_surjective _).1 hepi

omit [PreservesLimitsOfShape (Discrete ℕ) F] in
include F α in
/-- For every object `E` of `D_QCoh(𝒪_X)` and every `i`, the inverse system
`n ↦ Hⁱ(RF (τ_{≥ -n} E))` satisfies the Mittag-Leffler condition. -/
private theorem isMittagLeffler_homology_rightDerived_truncGETower (N : ℕ)
    (hRF : ∀ M : Modules.{u, u} B S hS X hX, M.IsQuasicoherentOnSite →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) q).obj E).IsQuasicoherentOnSite)
    (i : ℤ) :
    (((truncGETower (Modules.{u, u} B S hS X hX) E ⋙ RF) ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{u} i) ⋙
        forget AddCommGrpCat.{u}).IsMittagLeffler :=
  DCAG.DerivedLimit.isMittagLeffler_of_eventually_surjective (N - i).toNat fun n hn ↦
    surjective_homology_rightDerived_truncGETower B S hS X hX F RF α N hRF E hqc i n
      (Int.toNat_le.1 hn)

include F α in
/-- Let `RF` be a right derived functor of an additive functor `F` that commutes with countable
products. If `R^pF` vanishes on quasi-coherent modules for `p ≥ N`, then `RF` carries an object of
`D_QCoh(𝒪_X)` in degrees `≤ c` to an object in degrees `≤ c + N - 1`. -/
@[stacks 08F7 "(3), the upper bound"]
theorem isLE_rightDerived_obj_of_isLE (N : ℕ)
    (hRF : ∀ M : Modules.{u, u} B S hS X hX, M.IsQuasicoherentOnSite →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) q).obj E).IsQuasicoherentOnSite)
    (c : ℤ) (hLE : E.IsLE c) : (RF.obj E).IsLE (c + (N : ℤ) - 1) := by
  have := hLE
  obtain ⟨p, δ₀, hT₀⟩ := isDerivedLimit_truncGETower_modules B S hS X hX E hqc
  obtain ⟨hp', δ, hδ⟩ := DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor F RF α
    (truncGETower (Modules.{u, u} B S hS X hX) E) E p ⟨δ₀, hT₀⟩
  let := hp'
  have hlim : IsDerivedLimit
      (truncGETower (Modules.{u, u} B S hS X hX) E ⋙ RF) (RF.obj E) := ⟨_, δ, hδ⟩
  have hbound : ∀ n : ℕ, ((truncGETower (Modules.{u, u} B S hS X hX) E ⋙ RF).obj ⟨n⟩).IsLE
      (c + (N : ℤ) - 1) := by
    intro n
    have hGE := isGE_truncGETower_obj B S hS X hX E n
    have hLE' : ((truncGETower (Modules.{u, u} B S hS X hX) E).obj ⟨n⟩).IsLE c := by
      rw [truncGETower_obj]
      infer_instance
    exact isLE_rightDerived_obj_of_bounded B S hS X hX F RF α N hRF _
      (fun q ↦ prop_homologyFunctor_truncGE_obj (qcohU B S hS X hX) E hqc (-(n : ℤ)) q)
      (-(n : ℤ)) c hGE hLE'
  exact DCAG.DerivedLimit.isLE_of_isDerivedLimit_of_isMittagLeffler _ (RF.obj E) hlim
    (c + (N : ℤ) - 1) hbound
    (isMittagLeffler_homology_rightDerived_truncGETower B S hS X hX F RF α N hRF E hqc)

end AlgebraicGeometry.Space

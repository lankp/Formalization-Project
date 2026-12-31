/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedFunctorUpperBoundGeneralTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedFunctorAmplitudeUnbounded
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# An upper bound for derived functors on an algebraic space

Let $F$ be an additive functor from the modules on an algebraic space $X$ to an abelian category
with exact countable products, which preserves countable products, and let $R^pF$ vanish on
quasi-coherent modules for $p \ge N$. Then $RF$ sends the objects of $D_{QCoh}(X)$ in degrees $\le
b$ to degrees $\le b + N - 1$.

## Main results

* `AlgebraicGeometry.Space.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus`: this bound.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.DerivedLimit DCAG.SmallDerivedCategory

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
attribute [local instance] enoughInjectives_modules_ringUniverse
attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
attribute [local instance] hasProduct_truncGETower_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

variable {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
  (F : Modules.{u, u} B S hS X hX ⥤ T) [F.Additive]
  (RF : DerivedCategory (Modules.{u, u} B S hS X hX) ⥤ DerivedCategory T)
  (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor alpha
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ))]
  (N : ℕ)
  (hRF : ∀ M : Modules.{u, u} B S hS X hX, M.IsQuasicoherentOnSite →
    ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))

include alpha hRF in
/-- If $R^pF$ vanishes on quasi-coherent modules for $p \ge N$, then $RF(M[-n])$ lives in degrees
$\le n + N - 1$ for $M$ quasi-coherent. -/
private theorem isLE_obj_singleFunctor_obj_of_isZero_rightDerivedPlus
    (M : Modules.{u, u} B S hS X hX) (hM : M.IsQuasicoherentOnSite) (n : ℤ) :
    (RF.obj ((DerivedCategory.singleFunctor
      (Modules.{u, u} B S hS X hX) n).obj M)).IsLE (n + ((N : ℤ) - 1)) :=
  let := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ)) ℤ
  isLE_obj_singleFunctor_obj F RF alpha
    (CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective
      F RF alpha (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)) M
        ((N : ℤ) - 1)
    (fun p hp ↦ hRF M hM p (by lia)) n

variable [HasProductsOfShape ℕ T] [HasExactLimitsOfShape (Discrete ℕ) T]
  [PreservesLimitsOfShape (Discrete ℕ) F]

include alpha hRF in
/-- The bound $c + N$ for $RF(K)$, if $K$ lives in degrees $\le c$. -/
private theorem isLE_add_of_isZero_rightDerivedPlus
    (K : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) i).obj K).IsQuasicoherentOnSite)
    (c : ℤ) (hc : K.IsLE c) : (RF.obj K).IsLE (c + (N : ℤ)) := by
  let P : ObjectProperty (Modules.{u, u} B S hS X hX) :=
    SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)
  have hP : P.ContainsZero := SheafOfModules.isQuasicoherentOnSite_containsZero
  let := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF alpha
  have : HasProductsOfShape ℕ (DerivedCategory T) := DerivedCategory.hasProductsOfShape_nat
  let Tw := truncGETower (Modules.{u, u} B S hS X hX) K
  obtain ⟨p, hp⟩ := isDerivedLimit_truncGETower_modules B S hS X hX K hK
  obtain ⟨hp', δ, hδ⟩ := DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor F RF alpha Tw K p hp
  let := hp'
  have hbound (n : ℕ) : ((Tw ⋙ RF).obj ⟨n⟩).IsLE (c + ((N : ℤ) - 1)) := by
    change (RF.obj (Tw.obj ⟨n⟩)).IsLE _
    rw [truncGETower_obj]
    exact isLE_obj_of_isGE_of_isLE P RF ((N : ℤ) - 1)
      (isLE_obj_singleFunctor_obj_of_isZero_rightDerivedPlus B S hS X hX F RF alpha N hRF) _
      (prop_homologyFunctor_truncGE_obj P K hK (-(n : ℤ))) (-(n : ℤ)) c
  have h := isLE_of_isDerivedLimit (Tw ⋙ RF) (RF.obj K) ⟨_, δ, hδ⟩ (c + ((N : ℤ) - 1)) hbound
  convert h using 1
  lia

/-- Let $F$ be an additive functor from the modules on an algebraic space $X$ to an abelian category
with exact countable products. Let $F$ preserve countable products, and let $R^pF$ vanish on
quasi-coherent modules for $p \ge N$. If $E$ in $D_{QCoh}(X)$ lives in degrees $\le b$, then $RF(E)$
lives in degrees $\le b + N - 1$ ([Stacks, Tag 08D4] (3)). -/
theorem isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus
    {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
    [HasProductsOfShape ℕ T] [HasExactLimitsOfShape (Discrete ℕ) T]
    (F : Modules.{u, u} B S hS X hX ⥤ T) [F.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    (RF : DerivedCategory (Modules.{u, u} B S hS X hX) ⥤ DerivedCategory T)
    (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor alpha
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ))]
    (N : ℕ)
    (hRF : ∀ M : Modules.{u, u} B S hS X hX, M.IsQuasicoherentOnSite →
      ∀ p : ℤ, (N : ℤ) ≤ p → IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory (Modules.{u, u} B S hS X hX))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS X hX) i).obj E).IsQuasicoherentOnSite)
    (b : ℤ) (hE : E.IsLE b) : (RF.obj E).IsLE (b + (N : ℤ) - 1) := by
  let P : ObjectProperty (Modules.{u, u} B S hS X hX) :=
    SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)
  have hP : P.ContainsZero := SheafOfModules.isQuasicoherentOnSite_containsZero
  let := Functor.IsRightDerivedFunctor.commShift RF alpha
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ)) ℤ
  have : RF.IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated F RF alpha
  let Tri := (DerivedCategory.TStructure.t.triangleLEGE (b - 1) b (by lia)).obj E
  have hTri := DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - 1) b (by lia) E
  have h₁ : (RF.obj Tri.obj₁).IsLE (b + (N : ℤ) - 1) := by
    have h := isLE_add_of_isZero_rightDerivedPlus B S hS X hX F RF alpha N hRF Tri.obj₁
      (prop_homologyFunctor_truncLE_obj P E hcoh (b - 1)) (b - 1)
      (inferInstanceAs (((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E).IsLE (b - 1)))
    convert h using 1
    lia
  have h₃ : (RF.obj Tri.obj₃).IsLE (b + (N : ℤ) - 1) := by
    have : Tri.obj₃.IsGE b :=
      inferInstanceAs (((DerivedCategory.TStructure.t.truncGE b).obj E).IsGE b)
    have : Tri.obj₃.IsLE b :=
      inferInstanceAs (((DerivedCategory.TStructure.t.truncGE b).obj E).IsLE b)
    have h := isLE_obj_of_isGE_of_isLE_self P RF ((N : ℤ) - 1)
      (isLE_obj_singleFunctor_obj_of_isZero_rightDerivedPlus B S hS X hX F RF alpha N hRF) Tri.obj₃
      (prop_homologyFunctor_truncGE_obj P E hcoh b) b
    convert h using 1
    lia
  exact DerivedCategory.TStructure.t.isLE₂ (RF.mapTriangle.obj Tri)
    (RF.map_distinguished Tri hTri) (b + (N : ℤ) - 1) h₁ h₃

end AlgebraicGeometry.Space

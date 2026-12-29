/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonCanonicalBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonPerfectDual
public import Preliminaries.Tags.Attribute

/-!
# The two-variable comparison map of Stacks 0E5P under base change

For a cartesian square of quasi-compact quasi-separated algebraic spaces with `X` and `Y'` Tor
independent over `Y`, and `K, L ∈ D_QCoh(𝒪_Y)`, the map `Lf^*K ⊗^L a(L) ⟶ a(K ⊗^L L)` is
compatible with the base change map of Stacks 0E5D.  AxiomMath has the case `L = 𝒪_Y`
(`quasicoherentDerivedCompareWithPullback_baseChange`, Stacks 0E5R), and the general case over
abstract adjunctions.  This is [Nee23, Lemma 4.7] for the functors on `D_QCoh`.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullbackTensor_baseChange`: the
  compatibility;
* `AlgebraicGeometry.Space.isIso_map_quasicoherentDerivedRightAdjointBaseChangeMap_app_tensor_iff`:
  for `K` perfect, the base change map at `K ⊗^L L` is an isomorphism if and only if its tensor
  product with `L(f')^*Lg^*K` at `L` is.

## References

* [Nee23, Lemmas 4.6 and 4.7]
* [Stacks Project, Tags 0E48, 0E5P, 0E5R]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

/-- If `a ≫ m ≫ b = p ≫ q ≫ n ≫ r` with `a`, `b`, `p`, `q`, `r` isomorphisms, a functor inverts `m`
if and only if it inverts `n`. -/
theorem CategoryTheory.Functor.isIso_map_iff_of_comp_eq {C D : Type*} [Category C] [Category D]
    (P : C ⥤ D) {A₀ A₁ A₂ A₃ B₁ B₂ B₃ : C} {a : A₀ ⟶ A₁} {m : A₁ ⟶ A₂} {b : A₂ ⟶ A₃} {p : A₀ ⟶ B₁}
    {q : B₁ ⟶ B₂} {n : B₂ ⟶ B₃} {r : B₃ ⟶ A₃} (h : a ≫ m ≫ b = p ≫ q ≫ n ≫ r) (_ : IsIso a)
    (_ : IsIso b) (_ : IsIso p) (_ : IsIso q) (_ : IsIso r) :
    IsIso (P.map m) ↔ IsIso (P.map n) := by
  rw [← isIso_comp_right_iff _ (P.map b), ← isIso_comp_left_iff (P.map a), ← P.map_comp,
    ← P.map_comp, h, P.map_comp, P.map_comp, P.map_comp, isIso_comp_left_iff, isIso_comp_left_iff,
    isIso_comp_right_iff]

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS
    B.contains_terminal X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS
    B.contains_terminal Y'.1)
  (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)

/-- **Lemma 4.7**, for algebraic spaces: the composite
`L(g')^*(Lf^*K ⊗^L a(L)) ⟶ L(g')^*a(K ⊗^L L) ⟶ a'(Lg^*(K ⊗^L L)) ⟶ a'(Lg^*K ⊗^L Lg^*L)`
of the map of Stacks 0E5P for `f`, the base change map of Stacks 0E5D and Stacks 07A4 for `g` equals
`L(g')^*(Lf^*K ⊗^L a(L)) ⟶ L(g')^*Lf^*K ⊗^L L(g')^*a(L) ⟶ L(f')^*Lg^*K ⊗^L a'(Lg^*L)`
followed by the map of Stacks 0E5P for `f'`.

Source statement: Let the notation be as in Lemma 4.6, but assume in addition that (i) the map
`τ : f^*v^* ⟶ u^*g^*` is an isomorphism, (ii) the functors `f_*` and `g_*` have right adjoints `f^×`
and `g^×`, (iii) the base-change map `β : v^*g_* ⟶ f_*u^*` is invertible, and hence the base-change
map `Φ : u^*g^× ⟶ f^×v^*` is given as in Definition 4.3, (iv) the projection formula holds for `f^*`
and `g^*`.  Then, for any pair of objects `E, F ∈ 𝒵`, the square relating `u^*χ(g,E,F)`,
`χ(f,v^*E,v^*F)`, `τ^{-1} ⊗ Φ` and `Φ` commutes.

Here `(u, v, g, f)` is `(g', g, f, f')`, `(g^×, f^×)` is `(a, a')` and `(E, F)` is `(K, L)`; the
four assumptions are theorems on `D_QCoh`, and the hexagon of [Nee23, Lemma 4.6] is Stacks 0E48. -/
@[paper Nee23 "4.7"]
theorem quasicoherentDerivedCompareWithPullbackTensor_baseChange
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (quasicoherentDerivedModulePullback g').map
          (quasicoherentDerivedCompareWithPullbackTensor B.contains_terminal f hXqc hXqs hYqs K L) ≫
        (quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs hY'qc
          hY'qs
          hTor).app (((quasicoherentDerivedTensor B S hS Y).obj K).obj L) ≫
        (quasicoherentDerivedRightAdjoint B.contains_terminal f'
          (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hXqc hYqs hY'qc)
          (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hXqs hY'qs) hY'qs).map
          ((quasicoherentDerivedPullbackTensorComparison g).app (L, K)) =
      (quasicoherentDerivedPullbackTensorComparison g').app
          ((quasicoherentDerivedRightAdjoint B.contains_terminal f hXqc hXqs hYqs).obj L,
            (quasicoherentDerivedModulePullback f).obj K) ≫
        ((quasicoherentDerivedTensor B S hS X').map
            (ObjectProperty.homMk
              ((smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
                (smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
              (quasicoherentDerivedModulePullback g').obj
                  ((quasicoherentDerivedModulePullback f).obj K) ⟶
                (quasicoherentDerivedModulePullback f').obj
                  ((quasicoherentDerivedModulePullback g).obj K))).app
            ((quasicoherentDerivedModulePullback g').obj
              ((quasicoherentDerivedRightAdjoint B.contains_terminal f hXqc hXqs hYqs).obj L)) ≫
          ((quasicoherentDerivedTensor B S hS X').obj ((quasicoherentDerivedModulePullback f').obj
              ((quasicoherentDerivedModulePullback g).obj K))).map
            ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs
              hY'qc hY'qs
                hTor).app L) ≫
            quasicoherentDerivedCompareWithPullbackTensor B.contains_terminal f'
              (isQuasiCompactSpace_of_isPullback B.contains_terminal sq hXqc hYqs hY'qc)
              (isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hXqs hY'qs) hY'qs
              ((quasicoherentDerivedModulePullback g).obj K)
              ((quasicoherentDerivedModulePullback g).obj L) :=
  have := isIso_squareBaseChange B.contains_terminal sq hXqc hXqs hYqs hY'qc hY'qs hTor
  have hX'qc := isQuasiCompactSpace_of_isPullback B.contains_terminal sq hXqc hYqs hY'qc
  have hX'qs := isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hXqs hY'qs
  let D := quasicoherentDualityData B.contains_terminal f hXqc hXqs hYqs
  let D' := quasicoherentDualityData B.contains_terminal f' hX'qc hX'qs hY'qs
  let adj := quasicoherentDualityAdjunction B.contains_terminal f hXqc hXqs hYqs
  let adj' := quasicoherentDualityAdjunction B.contains_terminal f' hX'qc hX'qs hY'qs
  CategoryTheory.Adjunction.comparison_baseChange adj adj'
    D.projectionFormulaMap D'.projectionFormulaMap
    (fun φ K ↦ D'.projectionFormulaMap_naturality_right φ K)
    (quasicoherentDerivedCompareWithPullbackTensor B.contains_terminal f hXqc hXqs hYqs)
    (D.map_compareWithPullbackTensor_comp_counit adj)
    (quasicoherentDerivedCompareWithPullbackTensor B.contains_terminal f' hX'qc hX'qs hY'qs)
    (D'.map_compareWithPullbackTensor_comp_counit adj')
    (quasicoherentDerivedModulePullback g) (quasicoherentDerivedModulePullback g')
    (fun E ↦ (squareBaseChange B.contains_terminal sq hXqc hXqs hYqs hY'qc hY'qs).app E)
    (fun φ ↦ (squareBaseChange B.contains_terminal sq hXqc hXqs hYqs hY'qc hY'qs).naturality φ)
    (fun L ↦ (quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs
      hY'qc hY'qs
      hTor).app L)
    (quasicoherentDerivedRightAdjointBaseChangeMap_trace B.contains_terminal sq hXqc hXqs hYqs hY'qc
      hY'qs hTor)
    _
    (fun K L ↦ (quasicoherentDerivedPullbackTensorComparison g).app (L, K))
    (fun K _ _ φ ↦ swapUncurry_naturality_right _ _ _
      (quasicoherentDerivedPullbackTensorComparison g) K φ)
    (fun M N ↦ (quasicoherentDerivedPullbackTensorComparison g').app (N, M))
    (quasicoherentDualityData_projectionFormulaMap_baseChange B.contains_terminal sq hXqc hXqs hYqs
      hY'qc hY'qs)
    K L

include hTor in
/-- Let `K ∈ D_QCoh(𝒪_Y)` be perfect.  After any functor `P`, the base change map of Stacks 0E5D at
`K ⊗^L L` is an isomorphism if and only if its tensor product with `L(f')^*Lg^*K` at `L` is. -/
theorem isIso_map_quasicoherentDerivedRightAdjointBaseChangeMap_app_tensor_iff
    {C : Type*} [Category C] (P : QuasicoherentDerivedCategory.{u, u} B S hS X'.1 X'.2 ⥤ C)
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hK : RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2) K.obj) :
    IsIso (P.map ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs
      hYqs hY'qc hY'qs
        hTor).app (((quasicoherentDerivedTensor B S hS Y).obj K).obj L))) ↔
      IsIso (P.map (((quasicoherentDerivedTensor B S hS X').obj
        ((quasicoherentDerivedModulePullback f').obj
          ((quasicoherentDerivedModulePullback g).obj K))).map
            ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hXqc hXqs hYqs
              hY'qc hY'qs
              hTor).app L))) := by
  have hX'qc := isQuasiCompactSpace_of_isPullback B.contains_terminal sq hXqc hYqs hY'qc
  have hX'qs := isAbsolutelyQuasiSeparated_of_isPullback B.contains_terminal sq hXqs hY'qs
  have := isIso_quasicoherentDerivedCompareWithPullbackTensor_of_isPerfect B.contains_terminal f
    hXqc hXqs hYqs K hK
    L
  have := isIso_quasicoherentDerivedCompareWithPullbackTensor_of_isPerfect B.contains_terminal f'
    hX'qc hX'qs hY'qs
    ((quasicoherentDerivedModulePullback g).obj K)
    (isPerfect_smallEtaleDerivedModulePullback g K.obj hK)
    ((quasicoherentDerivedModulePullback g).obj L)
  have hs : IsIso (ObjectProperty.homMk
      ((smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom.app K.obj ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv.app K.obj) :
      (quasicoherentDerivedModulePullback g').obj ((quasicoherentDerivedModulePullback f).obj K) ⟶
        (quasicoherentDerivedModulePullback f').obj
          ((quasicoherentDerivedModulePullback g).obj K)) :=
    (isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)).1
      (IsIso.comp_isIso' (NatIso.hom_app_isIso _ _) (NatIso.inv_app_isIso _ _))
  exact Functor.isIso_map_iff_of_comp_eq P
    (quasicoherentDerivedCompareWithPullbackTensor_baseChange sq hXqc hXqs hYqs hY'qc hY'qs hTor
      K L) inferInstance inferInstance inferInstance inferInstance inferInstance

end AlgebraicGeometry.Space

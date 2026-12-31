/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedCoherentScheme
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FiniteHom
public import Preliminaries.DerivedCategories.Shift.ConjugateByEquivalence
public import TopicsForDerivedCategoriesInGeometry.Duality.SelfExtensionOfPoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.DiagonalSum
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.SmoothProduct
public import TriangulatedCategories.Mates.AdjunctionUnits
public import TriangulatedCategories.TwoCategory.TriangulatedOfFunctor

/-!
# An adjunction whose unit is not induced by a morphism of kernels

Let `X` be the algebraic space represented by a smooth proper curve over a field `k`, let `Δ` be the
diagonal of `X ×_k X`, and let `K = RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦1⟧` and `Kʳ = RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦-1⟧`. The
2-category of triangulated categories has an adjunction `Φ_K ⊣ Φ_{Kʳ}` between endofunctors of
`D^b_coh(X)` whose unit is not induced by a morphism of kernels.

No finite-dimensional space contains all transformations `𝟭 ⟶ [1]` of `D^b_coh(X)` that commute with
the shifts ([CS12]), while those induced by morphisms of kernels are the image of the
finite-dimensional space `Hom(RΔ_*𝒪_X, RΔ_*𝒪_X⟦1⟧)`. A transformation `ζ` outside this image twists
the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`, and `ζ` is a component of the unit.

The shift `[1]` carries the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the sign
`(-1)^(m * n)`, for which it is a triangulated functor.

## Main definitions

* `DCAG.IntegralTransform.transformHom`, `DCAG.IntegralTransform.transformHom₂`: the
  transform `Φ_K` on `D^b_coh` and the transformation `Φ_w` in the 2-category `Triang`.
* `DCAG.IntegralTransform.transformHomBaseAdjunction`: the adjunction `Φ_K ⊣ Φ_{Kʳ}` that is
  the direct sum of `𝟭 ⊣ 𝟭` and `[1] ⊣ [-1]`.
* `DCAG.IntegralTransform.transformHomAut`: the automorphism `τ` of `Φ_{Kʳ}` defined by `ζ`.
* `DCAG.IntegralTransform.transformHomAdjunction`: the adjunction twisted by `τ`.

## Main results

* `DCAG.IntegralTransform.exists_natTrans_shift_one_ne`: a transformation `𝟭 ⟶ [1]` that is
  not induced by a morphism of kernels.
* `DCAG.IntegralTransform.perf_isRelativelyPerfect_diagSum`: `K` is perfect, and relatively
  perfect over both factors.
* `DCAG.IntegralTransform.exists_adjunction_unit_ne`: Example-Claim C.4.

## References

* [GL26] Example-Claim C.4 (`cmp:ex:unit`).
* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Proposition 2.3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.CategoricalPreliminaries.Triang DCAG.RelativelyPerfect
open scoped CategoryTheory.Bicategory

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
-- The zero morphisms of `D^b_coh` are those of its preadditive structure, as in the lemmas on
-- additive functors.
attribute [-instance] ObjectProperty.instHasZeroMorphismsFullSubcategory
attribute [local instance] shiftFunctorSignedCommShift

/-! ### The transformations induced by morphisms of kernels -/

/-- The restriction of `Φ_w` to `D^b_coh` is `k`-linear in `w`. -/
theorem transformDbMap_smul {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {k : Type u} [CommRing k] {P : BigFppfOver B S hS}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) {Y₁ Y₂ Z : AlgebraicSpaces B S hS}
    {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z} {K L : D B S hS (pullback g₁ g₂)} (h : Y₂ ⟶ schemeSpace P)
    (hK : preservesDbCoh g₁ g₂ K) (hL : preservesDbCoh g₁ g₂ L) (a : k) (w : K ⟶ L) :
    letI := modulesLinearOver k p h
    letI := modulesLinearOver k p (pullback.snd g₁ g₂ ≫ h)
    transformDbMap hK hL (a • w) = a • transformDbMap hK hL w := by
  let _ := modulesLinearOver k p h
  let _ := modulesLinearOver k p (pullback.snd g₁ g₂ ≫ h)
  ext A
  refine (transformDbMap_app_hom hK hL (a • w) A).trans
    (Eq.trans ?_ (congr_arg (a • ·) (transformDbMap_app_hom hK hL w A).symm))
  simp only [transformOverMap_eq]
  exact spanTransformMap_smul_app k p _ _ h a w A.obj

/-! ### Infinitely many transformations -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {P T : BigFppfOver B S hS} (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) (q : T ⟶ P)
  [IsCurve k ((BigFppfOver.toScheme B S hS).map q ≫ p)]
  [Smooth ((BigFppfOver.toScheme B S hS).map q ≫ p)]
  [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map q ≫ p)]

/-- **No finite-dimensional space contains all transformations `𝟭 ⟶ [1]` of `D^b_coh(X)` that
commute with the shifts**, for the algebraic space `X` represented by a smooth proper curve. -/
theorem exists_natTrans_shift_one_notMem_dbCoh :
    letI := modulesLinearOver k p (schemeSpaceMap (hS := hS) q)
    ∀ (V : Submodule k (𝟭 (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory ⟶
        shiftFunctor (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory (1 : ℤ)))
      [FiniteDimensional k V],
      ∃ ζ : 𝟭 (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory ⟶
          shiftFunctor (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory (1 : ℤ),
        NatTrans.CommShift ζ ℤ ∧ ζ ∉ V := by
  let X : Over (Spec (.of k)) := Over.mk ((BigFppfOver.toScheme B S hS).map q ≫ p)
  have : _root_.AlgebraicGeometry.IsProper X.hom := ‹_›
  have : Smooth X.hom := ‹_›
  have : IsCurve k X.hom := ‹_›
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (IsNoetherian X.left)
  let _ := modulesLinearOver k p (schemeSpaceMap (hS := hS) q)
  let : Linear k ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    AlgebraicGeometry.modulesLinear k X
  intro V _
  let E := (boundedCoherentAssociated T).asEquivalence
  let _ : E.functor.CommShift ℤ := instCommShiftBoundedCoherentAssociated T
  have : E.functor.IsTriangulated := instIsTriangulatedBoundedCoherentAssociated T
  have : E.functor.Linear k := linear_boundedCoherentAssociated T k p q
  exact E.exists_natTrans_shift_notMem (k := k) 1 (Duality.exists_natTrans_shift_one_notMem X) V

/-- A morphism `q : T ⟶ P` of schemes that is proper over `Spec k`, with `P ≅ Spec k`, is proper as
a morphism of algebraic spaces. -/
theorem isProperHom_schemeSpaceMap_of_comp {P T : BigFppfOver B S hS} {Z : Scheme.{u}}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Z) [IsIso p] (q : T ⟶ P)
    [hq : _root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map q ≫ p)] :
    IsProperHom (schemeSpaceMap (hS := hS) q) :=
  isProper_yoneda_map B S hS q ((MorphismProperty.cancel_right_of_respectsIso
    (@_root_.AlgebraicGeometry.IsProper) _ p).1 hq)

/-- **There is a transformation `ζ : 𝟭 ⟶ [1]` of `D^b_coh(X)` that commutes with the shifts and is
not induced by a morphism of kernels `RΔ_*𝒪_X ⟶ RΔ_*𝒪_X⟦1⟧`**, for the algebraic space `X`
represented by a smooth proper curve over a field: the map `w ↦ Φ_w` is linear, and `Hom(RΔ_*𝒪_X,
RΔ_*𝒪_X⟦1⟧)` is finite-dimensional. -/
theorem exists_natTrans_shift_one_ne [IsIso p] :
    letI hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
    ∃ ζ : 𝟭 (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory ⟶
        shiftFunctor (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory (1 : ℤ),
      NatTrans.CommShift ζ ℤ ∧
        ∀ w : diagKernel (schemeSpaceMap (hS := hS) q) ⟶
            (diagKernel (schemeSpaceMap (hS := hS) q))⟦(1 : ℤ)⟧,
          ζ ≠ (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel _ hf)
            (preservesDbCoh_diagKernel_shift _ hf 1) w ≫ (diagShiftDbIso hf 1).hom := by
  have hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
  let f := schemeSpaceMap (hS := hS) q
  let _ := modulesLinearOver k p f
  let _ := modulesLinearOver k p (pullback.snd f f ≫ f)
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj P) :=
    isNoetherian_of_locallyOfFiniteType p
  have hΔ : DbCoh (pullback f f) (diagKernel f) :=
    DCAG.IntegralTransform.dbCoh_diagKernel
      (isNoetherian_yoneda_of_isNoetherian P) hf
  have : FiniteDimensional k (diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧) :=
    finiteDimensional_hom_dbCoh_pullback k p q hΔ ((DbCoh _).le_shift 1 _ hΔ)
  let Θ : (diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧) →ₗ[k]
      (𝟭 (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory ⟶
        shiftFunctor (DbCoh (schemeSpace (hS := hS) T)).FullSubcategory (1 : ℤ)) :=
    { toFun w := (diagDbIso hf).inv ≫ transformDbMap (preservesDbCoh_diagKernel f hf)
        (preservesDbCoh_diagKernel_shift f hf 1) w ≫ (diagShiftDbIso hf 1).hom
      map_add' w w' := by
        rw [transformDbMap_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' a w := by
        rw [transformDbMap_smul p f, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
  obtain ⟨ζ, hζ, h⟩ := exists_natTrans_shift_one_notMem_dbCoh p q (LinearMap.range Θ)
  exact ⟨ζ, hζ, fun w hw ↦ h ⟨w, hw.symm⟩⟩

/-! ### The adjunction in `Triang` -/

section Triang

variable {Y Z : AlgebraicSpaces B S hS}

/-- `D^b_coh(Y)` as an object of the 2-category `Triang`.  An abbreviation, so that the zero
morphism and the shift of `D^b_coh(Y)` apply to the values of its 1-morphisms. -/
abbrev dbCohTriang (Y : AlgebraicSpaces B S hS) : TriangCat.{u + 1, u + 1} :=
  TriangCat.of.{u + 1, u + 1} (DbCoh Y).FullSubcategory

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} {g₁ : Y₁ ⟶ Z} {g₂ : Y₂ ⟶ Z}

/-- The transform `Φ_K : D^b_coh(Y₁) ⟶ D^b_coh(Y₂)` as a 1-morphism of `Triang`. -/
def transformHom {K : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K) :
    dbCohTriang Y₁ ⟶ dbCohTriang Y₂ :=
  Triang.homOf (transformDb hK)

/-- The functor of the 1-morphism `transformHom hK` is `Φ_K` on `D^b_coh`. -/
theorem transformHom_F {K : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K) :
    (transformHom hK).F = transformDb hK :=
  rfl

/-- The transformation `Φ_w` as a 2-morphism of `Triang` ([GL26, Definition C.3]). -/
def transformHom₂ {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (w : K ⟶ L) : transformHom hK ⟶ transformHom hL :=
  Triang.hom₂Of (transformDbMap hK hL w)

/-- The transformation of the 2-morphism `transformHom₂` is `Φ_w` on `D^b_coh`. -/
theorem transformHom₂_τ {K L : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K)
    (hL : preservesDbCoh g₁ g₂ L) (w : K ⟶ L) :
    (transformHom₂ hK hL w).τ = transformDbMap hK hL w :=
  rfl

variable {f : Y ⟶ Z} (hf : IsProperHom f)

/-- `Φ_{RΔ_*𝒪_Y} ≅ id` in `Triang` ([GL26, Lemma 2.25]). -/
def transformHomDiagIso : transformHom (preservesDbCoh_diagKernel f hf) ≅ 𝟙 (dbCohTriang Y) :=
  Triang.isoOf (F' := 𝟭 (DbCoh Y).FullSubcategory) (diagDbIso hf)

/-- The transformation of `transformHomDiagIso` is the isomorphism `Φ_{RΔ_*𝒪_Y} ≅ 𝟭` on
`D^b_coh(Y)`. -/
theorem transformHomDiagIso_hom_τ : (transformHomDiagIso hf).hom.τ = (diagDbIso hf).hom :=
  rfl

/-- The transformation of the inverse of `transformHomDiagIso` is the inverse of `Φ_{RΔ_*𝒪_Y} ≅ 𝟭`
on `D^b_coh(Y)`. -/
theorem transformHomDiagIso_inv_τ : (transformHomDiagIso hf).inv.τ = (diagDbIso hf).inv :=
  rfl

/-- For `n + m = 0`, the composite in `Triang` of the transforms with kernels
`RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` and `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦m⟧` is the transform with kernel
`RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧ ⊕ RΔ_*𝒪_Y⟦m⟧ ⊕ RΔ_*𝒪_Y` ([GL26, (`cmp:eq:composite`)]). -/
def transformHomCompositeIso (n m : ℤ) (hnm : n + m = 0) :
    transformHom (preservesDbCoh_diagCompositeKernel hf n m) ≅
      transformHom (preservesDbCoh_diagSum hf n) ≫ transformHom (preservesDbCoh_diagSum hf m) :=
  Triang.isoOf (F' := transformDb (preservesDbCoh_diagSum hf n) ⋙
    transformDb (preservesDbCoh_diagSum hf m)) (diagCompositeIso hf n m hnm)

/-- The transformation of `transformHomCompositeIso` is `diagCompositeIso`. -/
theorem transformHomCompositeIso_hom_τ (n m : ℤ) (hnm : n + m = 0) :
    (transformHomCompositeIso hf n m hnm).hom.τ = (diagCompositeIso hf n m hnm).hom :=
  rfl

/-- The transformation of the inverse of `transformHomCompositeIso` is the inverse of
`diagCompositeIso`. -/
theorem transformHomCompositeIso_inv_τ (n m : ℤ) (hnm : n + m = 0) :
    (transformHomCompositeIso hf n m hnm).inv.τ = (diagCompositeIso hf n m hnm).inv :=
  rfl

/-- The adjunction `Φ_K ⊣ Φ_{Kʳ}` in `Triang` that is the direct sum of the adjunctions `𝟭 ⊣ 𝟭` and
`[1] ⊣ [-1]`, for `K = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦1⟧` and `Kʳ = RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦-1⟧`. -/
def transformHomBaseAdjunction :
    Bicategory.Adjunction (transformHom (preservesDbCoh_diagSum hf 1))
      (transformHom (preservesDbCoh_diagSum hf (-1))) :=
  have (n : ℤ) : (diagSumBicone hf n).pt.IsTriangulated :=
    instIsTriangulatedTransformDb (preservesDbCoh_diagSum hf n)
  (Triang.adjunctionOf (diagSumBaseAdjunction hf) :)

variable (ζ : 𝟭 (DbCoh Y).FullSubcategory ⟶ shiftFunctor (DbCoh Y).FullSubcategory (1 : ℤ))
  [NatTrans.CommShift ζ ℤ]

/-- The automorphism `τ` of `Φ_{Kʳ} ≅ 𝟭 ⊕ [-1]` in `Triang` with matrix `(1, ζ; 0, 1)`, for a
transformation `ζ : 𝟭 ⟶ [1]` that commutes with the shifts. -/
def transformHomAut : transformHom (preservesDbCoh_diagSum hf (-1)) ≅
    transformHom (preservesDbCoh_diagSum hf (-1)) :=
  have : (diagSumBicone hf (-1)).pt.IsTriangulated :=
    instIsTriangulatedTransformDb (preservesDbCoh_diagSum hf (-1))
  (Triang.isoOf (diagSumAut hf ζ) :)

/-- The transformation of `transformHomAut` is the automorphism `diagSumAut` with matrix `(1, ζ; 0,
1)`. -/
theorem transformHomAut_hom_τ : (transformHomAut hf ζ).hom.τ = (diagSumAut hf ζ).hom :=
  rfl

/-- The transformation of the inverse of `transformHomAut` is the inverse of `diagSumAut`. -/
theorem transformHomAut_inv_τ : (transformHomAut hf ζ).inv.τ = (diagSumAut hf ζ).inv :=
  rfl

/-- The adjunction `Φ_K ⊣ Φ_{Kʳ}` in `Triang` twisted by the automorphism `τ` of `Φ_{Kʳ}` defined by
`ζ`: its unit is `(τΦ_K) ∘ η` and its counit `ε ∘ (Φ_Kτ⁻¹)`, for the unit `η` and the counit `ε` of
the untwisted adjunction (`Bicategorical.twist`, [GL26, Lemma C.1 (1)]). -/
def transformHomAdjunction : Bicategory.Adjunction (transformHom (preservesDbCoh_diagSum hf 1))
    (transformHom (preservesDbCoh_diagSum hf (-1))) :=
  Bicategorical.twist (transformHomBaseAdjunction hf) (transformHomAut hf ζ)

/-- `transformHomAdjunction hf ζ` is `transformHomBaseAdjunction hf` twisted by
`transformHomAut hf ζ`. -/
theorem transformHomAdjunction_eq : transformHomAdjunction hf ζ =
    Bicategorical.twist (transformHomBaseAdjunction hf) (transformHomAut hf ζ) :=
  rfl

/-- For a proper morphism `f : Y ⟶ Z` and a natural transformation `ζ : 𝟭 ⟶ ⟦1⟧` on `D^b_coh(Y)`
that commutes with the shifts, the natural transformation underlying the unit of the adjunction
`transformHomAdjunction hf ζ` in the 2-category of triangulated categories is the unit of the
adjunction of functors `diagSumAdjunction hf ζ`. -/
theorem transformHomAdjunction_unit_τ :
    (transformHomAdjunction hf ζ).unit.τ = (diagSumAdjunction hf ζ).unit :=
  rfl

/-- For a proper morphism `f : Y ⟶ Z` and a natural transformation `ζ : 𝟭 ⟶ ⟦1⟧` on `D^b_coh(Y)`
that commutes with the shifts, the natural transformation underlying the counit of the adjunction
`transformHomAdjunction hf ζ` in the 2-category of triangulated categories is the counit of the
adjunction of functors `diagSumAdjunction hf ζ`. -/
theorem transformHomAdjunction_counit_τ :
    (transformHomAdjunction hf ζ).counit.τ = (diagSumAdjunction hf ζ).counit :=
  rfl

variable {ζ}

/-- **If `ζ` is not induced by a morphism of kernels, neither is the unit of the twisted
adjunction**, under `Φ_{RΔ_*𝒪_Y} ≅ id` and the isomorphism of
`DCAG.IntegralTransform.transformHomCompositeIso`. -/
theorem transformHomAdjunction_unit_ne
    (hζ : ∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧, ζ ≠ (diagDbIso hf).inv ≫
      transformDbMap (preservesDbCoh_diagKernel f hf) (preservesDbCoh_diagKernel_shift f hf 1) w ≫
        (diagShiftDbIso hf 1).hom)
    (u : diagKernel f ⟶ diagCompositeKernel f 1 (-1)) :
    (transformHomAdjunction hf ζ).unit ≠ (transformHomDiagIso hf).inv ≫
      transformHom₂ (preservesDbCoh_diagKernel f hf)
        (preservesDbCoh_diagCompositeKernel hf 1 (-1)) u ≫
          (transformHomCompositeIso hf 1 (-1) (by simp)).hom :=
  fun hu ↦ diagSumAdjunction_unit_ne hf ζ hζ u (congr_arg Triang.Hom₂.τ hu)

end Triang

/-! ### The kernel `RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦1⟧` -/

/-- `D^b_coh(X)` is closed under direct sums. -/
theorem dbCoh_biprod {X : AlgebraicSpaces B S hS} {K L : D B S hS X} (hK : DbCoh X K)
    (hL : DbCoh X L) : DbCoh X (K ⊞ L) :=
  (DbCoh X).ext_of_isTriangulatedClosed₂ (Pretriangulated.binaryBiproductTriangle K L)
    (Pretriangulated.binaryBiproductTriangle_distinguished K L) hK hL

/-- The kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` lies in `D^b_coh(Y ×_Z Y)`, for a proper morphism `Y ⟶ Z` to
a Noetherian algebraic space. -/
theorem dbCoh_diagSum {Y Z : AlgebraicSpaces B S hS} {f : Y ⟶ Z}
    (hN : IsNoetherianSpace Z) (hf : IsProperHom f) (n : ℤ) :
    DbCoh (pullback f f) (diagKernel f ⊞ (diagKernel f)⟦n⟧) :=
  have hΔ : DbCoh (pullback f f) (diagKernel f) := dbCoh_diagKernel hN hf
  dbCoh_biprod hΔ ((DbCoh _).le_shift n _ hΔ)

omit [IsCurve k ((BigFppfOver.toScheme B S hS).map q ≫ p)]
  [Smooth ((BigFppfOver.toScheme B S hS).map q ≫ p)]
  [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map q ≫ p)] in
/-- **Example-Claim C.4** (`cmp:ex:unit`), the kernel `K`. Let `f : X ⟶ Spec k` be a smooth proper
algebraic space over a field `k`. The kernel `K = RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦n⟧` on `X ×_k X` is perfect, and
it is relatively perfect over both factors.

Source statement: "Since $X\times_k X$ is regular, $K$ is perfect
\cite[\href{https://stacks.math.columbia.edu/tag/0FDC}{Tag 0FDC}]{StacksProject}. Hence, by
\Cref{rmk:relative_perfects}\eqref{rmk:relative_perfects3}, $K$ is $p_i$-perfect for each canonical
projection $p_i\colon X\times_k X \to X$."

In print `X` is a smooth projective curve and `n = 1`. The base `Spec k` is an object `P` of the
site with an isomorphism `p : P ≅ Spec k`. -/
@[paper GL26 "cmp:ex:unit" "(K is perfect)"]
theorem perf_isRelativelyPerfect_diagSum [IsIso p] {X : AlgebraicSpaces B S hS}
    {f : X ⟶ schemeSpace P} (hf : IsProperHom f) (hs : IsSmoothHom f) (n : ℤ) :
    Perf _ (diagKernel f ⊞ (diagKernel f)⟦n⟧) ∧
      IsRelPerfOverFst f f (diagKernel f ⊞ (diagKernel f)⟦n⟧) ∧
        IsRelPerfOverSnd f f (diagKernel f ⊞ (diagKernel f)⟦n⟧) := by
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj P) :=
    isNoetherian_of_locallyOfFiniteType p
  have hP : IsNoetherianSpace (schemeSpace (hS := hS) P) :=
    isNoetherian_yoneda_of_isNoetherian P
  have hW := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f f)
    (BaseChange.isNoetherianSpace_of_isProperHom f hP hf)
      (BaseChange.isProperHom_snd hf)
  have hfl : IsFlatHom f := isFlat_of_isSmooth B S hS _ hs
  have hK := Perfectness.dbCoh_le_perf_of_isRegularSpace hW.1
    (isRegularSpace_pullback_schemeSpace p hs hs) _ (dbCoh_diagSum hP hf n)
  exact ⟨hK,
    isRelativelyPerfect_of_isFlatHom_of_perf _
      (isFlatHom_of_isPullback (IsPullback.of_hasPullback f f).flip hfl) hW.1 hK,
    isRelativelyPerfect_of_isFlatHom_of_perf _
      (isFlatHom_of_isPullback (IsPullback.of_hasPullback f f) hfl) hW.1 hK⟩

/-! ### The example -/

/-- **Example-Claim C.4** (`cmp:ex:unit`). Let `X` be the algebraic space represented by a smooth
proper curve over a field `k`, and let `K = RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦1⟧` and
`Kʳ = RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦-1⟧` on `X ×_k X`. There is an adjunction `Φ_K ⊣ Φ_{Kʳ}` in `Triang`
between endofunctors of `D^b_coh(X)` whose unit is not induced by a morphism of kernels: under
`𝟭 ≅ Φ_{RΔ_*𝒪_X}` and `Φ_{Kʳ} Φ_K ≅ Φ_N`, where
`N = RΔ_*𝒪_X ⊕ RΔ_*𝒪_X⟦1⟧ ⊕ RΔ_*𝒪_X⟦-1⟧ ⊕ RΔ_*𝒪_X`, the unit is not `Φ_u` for any
`u : RΔ_*𝒪_X ⟶ N`.

Source statement: "Let $k$ be an algebraically closed field. Suppose $Y_1=Y_2=X$ is a smooth
projective curve over $S=\operatorname{Spec}(k)$. We claim that there exists an endoadjunction
$\Phi_K\dashv\Phi_{K^r}$ on $D^b_{\operatorname{coh}}(X)$ in $\mathbf{Triang}$ whose unit is not
induced by a morphism of kernels. Denote by $\Delta\colon X\to X\times_k X$ the diagonal. Consider
the kernels
$$K=\mathbf{R}\Delta_\ast\mathcal{O}_X\oplus\mathbf{R}\Delta_\ast\mathcal{O}_X[1],
\qquad K^r=\mathbf{R}\Delta_\ast\mathcal{O}_X\oplus\mathbf{R}\Delta_\ast\mathcal{O}_X[-1]$$
in $D^b_{\operatorname{coh}}(X\times_k X)$."

The base `Spec k` is any object `P` of the site with an isomorphism `p : P ≅ Spec k`, and `X` is
proper over `k`; the field is arbitrary. That `K` is perfect and relatively perfect over both
factors is `DCAG.IntegralTransform.perf_isRelativelyPerfect_diagSum`, and that `Kʳ` is the
right-adjoint kernel of `K` is `DCAG.BaseChange.rightAdjointKernelDiagSumIso`. -/
@[paper GL26 "cmp:ex:unit"]
theorem exists_adjunction_unit_ne [IsIso p] :
    letI hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
    ∃ adj : Bicategory.Adjunction (transformHom (preservesDbCoh_diagSum hf 1))
        (transformHom (preservesDbCoh_diagSum hf (-1))),
      ∀ u : diagKernel (schemeSpaceMap (hS := hS) q) ⟶
          diagCompositeKernel (schemeSpaceMap (hS := hS) q) 1 (-1),
        adj.unit ≠ (transformHomDiagIso hf).inv ≫ transformHom₂ (preservesDbCoh_diagKernel _ hf)
          (preservesDbCoh_diagCompositeKernel hf 1 (-1)) u ≫
            (transformHomCompositeIso hf 1 (-1) (by simp)).hom := by
  have hf := isProperHom_schemeSpaceMap_of_comp (hS := hS) p q
  obtain ⟨ζ, _, h⟩ := exists_natTrans_shift_one_ne p q
  exact ⟨transformHomAdjunction hf ζ, transformHomAdjunction_unit_ne hf h⟩

end DCAG.IntegralTransform

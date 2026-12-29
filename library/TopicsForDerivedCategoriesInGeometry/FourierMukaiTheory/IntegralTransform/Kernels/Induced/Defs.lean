/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
public import Preliminaries.CohomologyOnSites.DerivedTensor.UnitLawNaturality
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs

/-!
# Transformations of integral transforms induced by morphisms of kernels

The vocabulary of Example-Claim C.4 and Remark C.5 of [GL26]: the transformation `Φ_w` given by a
morphism of kernels `w`, the restriction of `Φ_K` to `D^b_coh`, and the maps by which the transforms
with the kernels `RΔ_*𝒪` and `RΔ_*𝒪⟦n⟧` are identified with the identity and with the shift by `n`.
This file holds definitions only; their API starts in
`FourierMukaiTheory/IntegralTransform/Kernels/Induced/Basic.lean`, which imports it.

## Main definitions

* `DCAG.IntegralTransform.transformOverMap`: the transformation `Φ_w`.
* `DCAG.IntegralTransform.preservesDbCoh`, `DCAG.IntegralTransform.transformDb`: the
  kernels whose transform preserves `D^b_coh`, and the restricted transform.
* `DCAG.IntegralTransform.sectionCounit`: the map `Rq_*(Lp^*A ⊗^L RΔ_*𝒪) ⟶ A` for a common
  section `Δ` of `p` and `q`.
* `DCAG.IntegralTransform.diagCounit`, `DCAG.IntegralTransform.diagShiftCounit`: the
  maps `Φ_{RΔ_*𝒪}(A) ⟶ A` and `Φ_{RΔ_*𝒪⟦n⟧}(A) ⟶ A⟦n⟧`.
* `DCAG.IntegralTransform.IsDiagCompositeIso`: the isomorphism of the composite of the
  transforms with kernels `RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧` and `RΔ_*𝒪 ⊕ RΔ_*𝒪⟦m⟧`, for `n + m = 0`, with the
  transform with kernel `RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧ ⊕ RΔ_*𝒪⟦m⟧ ⊕ RΔ_*𝒪`.

## References

* [GL26] Definition C.3 (`cmp:def:induced`), Example-Claim C.4 (`cmp:ex:unit`), Remark C.5
  (`cmp:rem:enhanced`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace DCAG

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace IntegralTransform

open DCAG.AlgebraicSpace

section Span

variable {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)

/-- **`Φ_w`** for a span `Y₁ ←p− W −q→ Y₂` and a morphism `w : M ⟶ N` in `D(𝒪_W)`: the natural
transformation `Rq_*(Lp^*(-) ⊗^L M) ⟶ Rq_*(Lp^*(-) ⊗^L N)` with components `Rq_*(Lp^*A ⊗^L w)`. -/
def spanTransformMap {M N : D B S hS W} (w : M ⟶ N) : spanTransform p q M ⟶ spanTransform p q N :=
  Functor.whiskerLeft (pull p) (Functor.whiskerRight ((tensor W).flip.map w) (push q))

/-- `Φ_K = Rq_*(Lp^*(-) ⊗^L K)` commutes with the shifts: the composite of the shift structures of
`Lp^*`, `- ⊗^L K` and `Rq_*`, which are AxiomMath's. -/
instance instCommShiftSpanTransform (K : D B S hS W) : (spanTransform p q K).CommShift ℤ :=
  letI : ((tensor W).flip.obj K).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS W).commShift_left K
  Functor.CommShift.ofIso (spanTransformIsoComp p q K).symm ℤ

end Span

section Over

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)

/-- **Definition C.3** (`cmp:def:induced`): the 2-morphism `Φ_w : Φ_M ⇒ Φ_N` induced by a
morphism of kernels `w : M ⟶ N` in `D(𝒪_{Y₁ ×_Z Y₂})`, with components
`(Φ_w)_A = R(p₂)_*(L(p₁)^*A ⊗^L w)` (`transformOverMap_app`; `p₁ = pullback.fst g₁ g₂`,
`p₂ = pullback.snd g₁ g₂`).  Defined for any morphisms `g_i` and on all of `D(𝒪)`. -/
@[paper GL26 "cmp:def:induced" "on D(𝒪), for any morphisms g_i"]
def transformOverMap {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) :
    transformOver g₁ g₂ M ⟶ transformOver g₁ g₂ N :=
  spanTransformMap (pullback.fst g₁ g₂) (pullback.snd g₁ g₂) w

/-- `Φ_K` over `Z` commutes with the shifts (`instCommShiftSpanTransform`). -/
instance instCommShiftTransformOver (K : D B S hS (pullback g₁ g₂)) :
    (transformOver g₁ g₂ K).CommShift ℤ :=
  instCommShiftSpanTransform _ _ K

/-- The kernels `K` whose transform maps `D^b_coh(Y₁)` to `D^b_coh(Y₂)`. -/
def preservesDbCoh : ObjectProperty (D B S hS (pullback g₁ g₂)) :=
  fun K ↦ ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver g₁ g₂ K).obj A)

variable {g₁ g₂}

/-- **The restriction of `Φ_K` to `D^b_coh`.**  An abbreviation, so that the shift of the restricted
functor applies. -/
abbrev transformDb {K : D B S hS (pullback g₁ g₂)} (hK : preservesDbCoh g₁ g₂ K) :
    (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory :=
  (DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver g₁ g₂ K) fun A ↦ hK A.obj A.property

/-- The restriction of `Φ_K` to `D^b_coh` commutes with the shifts. -/
instance instCommShiftTransformDb [(DbCoh Y₁).IsStableUnderShift ℤ]
    [(DbCoh Y₂).IsStableUnderShift ℤ] {K : D B S hS (pullback g₁ g₂)}
    (hK : preservesDbCoh g₁ g₂ K) : (transformDb hK).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

end Over

section Diagonal

variable {S' Y : AlgebraicSpaces B S hS}

/-- `Lp^* ⋙ LΔ^* ≅ 𝟭` for a section `Δ` of `p`: the composite of `LΔ^*Lp^* ≅ L(𝟙)^*` (Stacks 0D6D)
and `L(𝟙)^* ≅ 𝟭`, both of AxiomMath's canonical datum. -/
def pullCompPullIso {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p : W ⟶ Y) (h : Δ ≫ p = 𝟙 Y) :
    pull p ⋙ pull Δ ≅ 𝟭 (D B S hS Y) :=
  (DerivedPullbackComposition.canonical B S hS).iso Δ p (𝟙 Y) h ≪≫
    (DerivedPullbackComposition.canonical B S hS).idIso Y

/-- **The map `Rq_*(Lp^*A ⊗^L RΔ_*𝒪) ⟶ A`** for a section `Δ : Y ⟶ W` of `p, q : W ⟶ Y`: with
`M = Lp^*A ⊗^L RΔ_*𝒪`, the composite

`Rq_*M ≅ LΔ^*Lq^*Rq_*M ⟶ LΔ^*M ≅ LΔ^*Lp^*A ⊗^L LΔ^*RΔ_*𝒪 ⟶ LΔ^*Lp^*A ⊗^L 𝒪 ≅ LΔ^*Lp^*A ≅ A`

of the counit of `Lq^* ⊣ Rq_*`, restricted along `Δ`, and the counit of `LΔ^* ⊣ RΔ_*`. -/
def sectionCounit {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p q : W ⟶ Y) (hp : Δ ≫ p = 𝟙 Y)
    (hq : Δ ≫ q = 𝟙 Y) (A : D B S hS Y) :
    (spanTransform p q ((push Δ).obj (structureObj Y))).obj A ⟶ A :=
  (pullCompPullIso Δ q hq).inv.app
      ((push q).obj (tensorObj ((pull p).obj A) ((push Δ).obj (structureObj Y)))) ≫
    (pull Δ).map ((pullPushAdj q).counit.app
        (tensorObj ((pull p).obj A) ((push Δ).obj (structureObj Y)))) ≫
      (smallEtaleDerivedPullbackTensorIso Δ).hom.app
          ((pull p).obj A, (push Δ).obj (structureObj Y)) ≫
        ((tensor Y).obj ((pull Δ).obj ((pull p).obj A))).map
            ((pullPushAdj Δ).counit.app (structureObj Y)) ≫
          (smallEtaleDerivedTensorProduct B S hS Y).unitNatIso.hom.app
              ((pull Δ).obj ((pull p).obj A)) ≫
            (pullCompPullIso Δ p hp).hom.app A

variable (f : Y ⟶ S')

/-- **The map `Φ_{RΔ_*𝒪}(A) ⟶ A`** ([GL26, Lemma 2.25]), for the diagonal `Δ` of `f : Y ⟶ S'` and
the projections of `Y ×_{S'} Y`: the map `sectionCounit`. -/
def diagCounit (A : D B S hS Y) : (transformOver f f (diagKernel f)).obj A ⟶ A :=
  sectionCounit (W := pullback f f) (pullback.diagonal f) (pullback.fst f f) (pullback.snd f f)
    (pullback.diagonal_fst f) (pullback.diagonal_snd f) A

/-- **The map `Φ_{RΔ_*𝒪⟦n⟧}(A) ⟶ A⟦n⟧`**: the isomorphism `Φ_{K⟦n⟧}(A) ≅ (Φ_K(A))⟦n⟧` for
`K = RΔ_*𝒪`, as `Lp₁^*A ⊗^L -` and `Rp₂_*` commute with the shifts, followed by the shift of
`Φ_{RΔ_*𝒪}(A) ⟶ A`. -/
def diagShiftCounit (n : ℤ) (A : D B S hS Y) :
    (transformOver f f ((diagKernel f)⟦n⟧)).obj A ⟶ A⟦n⟧ :=
  letI : ((tensor (pullback f f)).obj ((pull (pullback.fst f f)).obj A)).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS (pullback f f)).commShift_right _
  (((tensor (pullback f f)).obj ((pull (pullback.fst f f)).obj A) ⋙
      push (pullback.snd f f)).commShiftIso n).hom.app (diagKernel f) ≫ (diagCounit f A)⟦n⟧'

/-- The kernel `RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧`. -/
abbrev diagSumKernel (n : ℤ) : D B S hS (pullback f f) :=
  diagKernel f ⊞ (diagKernel f)⟦n⟧

/-- The kernel `(RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧) ⊕ (RΔ_*𝒪_Y⟦m⟧ ⊕ RΔ_*𝒪_Y)`. For `n + m = 0` its transform is
the composite of the transform with kernel `RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦n⟧` and the one with kernel
`RΔ_*𝒪_Y ⊕ RΔ_*𝒪_Y⟦m⟧`. -/
abbrev diagCompositeKernel (n m : ℤ) : D B S hS (pullback f f) :=
  (diagKernel f ⊞ (diagKernel f)⟦n⟧) ⊞ ((diagKernel f)⟦m⟧ ⊞ diagKernel f)

/-- **The identification of the composite of two transforms** ([GL26, (`cmp:eq:composite`)]).  Let
`n + m = 0`, let `K_n = RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧` and `N = (RΔ_*𝒪 ⊕ RΔ_*𝒪⟦n⟧) ⊕ (RΔ_*𝒪⟦m⟧ ⊕ RΔ_*𝒪)`, and
write `Φ_N(A) ⟶ A ⊕ A⟦n⟧ ⊕ A⟦m⟧ ⊕ A` and `Φ_{K_m}(Φ_{K_n}(A)) ⟶ A ⊕ A⟦n⟧ ⊕ A⟦m⟧ ⊕ A` for the maps
given by the projections of the kernels and by `diagCounit`, `diagShiftCounit` and
`A⟦n⟧⟦m⟧ ≅ A`.  An isomorphism `κ : Φ_N ≅ Φ_{K_m} Φ_{K_n}` of functors on `D^b_coh` is the
identification of the composite if it is compatible with these maps.  The four equations are the
four components, in this order.  For `f` proper the maps are isomorphisms on `D^b_coh`, so the
equations determine `κ`. -/
def IsDiagCompositeIso {n m : ℤ} (hnm : n + m = 0)
    {hN : preservesDbCoh f f (diagCompositeKernel f n m)}
    {hn : preservesDbCoh f f (diagSumKernel f n)} {hm : preservesDbCoh f f (diagSumKernel f m)}
    (κ : transformDb hN ≅ transformDb hn ⋙ transformDb hm) : Prop :=
  ∀ A : (DbCoh Y).FullSubcategory,
    let C : D B S hS Y := (transformOver f f (diagSumKernel f n)).obj A.obj
    let k : (transformOver f f (diagCompositeKernel f n m)).obj A.obj ⟶
      (transformOver f f (diagSumKernel f m)).obj C := (κ.hom.app A).hom
    let a : C ⟶ A.obj := (transformOverMap f f biprod.fst).app A.obj ≫ diagCounit f A.obj
    let b : C ⟶ A.obj⟦n⟧ := (transformOverMap f f biprod.snd).app A.obj ≫ diagShiftCounit f n A.obj
    k ≫ (transformOverMap f f biprod.fst).app C ≫ diagCounit f C ≫ a =
        (transformOverMap f f (biprod.fst ≫ biprod.fst)).app A.obj ≫ diagCounit f A.obj ∧
      k ≫ (transformOverMap f f biprod.fst).app C ≫ diagCounit f C ≫ b =
        (transformOverMap f f (biprod.fst ≫ biprod.snd)).app A.obj ≫ diagShiftCounit f n A.obj ∧
      k ≫ (transformOverMap f f biprod.snd).app C ≫ diagShiftCounit f m C ≫ a⟦m⟧' =
        (transformOverMap f f (biprod.snd ≫ biprod.fst)).app A.obj ≫ diagShiftCounit f m A.obj ∧
      k ≫ (transformOverMap f f biprod.snd).app C ≫ diagShiftCounit f m C ≫ b⟦m⟧' ≫
          (shiftFunctorCompIsoId (D B S hS Y) n m hnm).hom.app A.obj =
        (transformOverMap f f (biprod.snd ≫ biprod.snd)).app A.obj ≫ diagCounit f A.obj

end Diagonal

end IntegralTransform

end DCAG

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/PowerTransitionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionColimit

/-!
# The transitions are natural

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  For `a > 0`, the
transition `F_d(T) → F_{a d}(T)` is natural in `T`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.comparePairIso`: the isomorphism of the Laurent
  algebras of the modules of two quadruples that are compatible at `(a, 1)` with a third.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_of_compatibleAt_one`:
  two such quadruples are strictly equivalent.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.pullback_scale`: the transitions are natural.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] isInvertible_piece

/-- Two multiplicative families of isomorphisms from one grading differ by a multiplicative family,
in an arbitrary monoidal category. -/
private theorem conj_mul_square_id {C : Type*} [Category C] [MonoidalCategory C]
    {A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ D₃ : C}
    (p₁ : A₁ ≅ B₁) (p₂ : A₂ ≅ B₂) (p₃ : A₃ ≅ B₃)
    (q₁ : A₁ ≅ D₁) (q₂ : A₂ ≅ D₂) (q₃ : A₃ ≅ D₃)
    (mA : A₁ ⊗ A₂ ⟶ A₃) (mB : B₁ ⊗ B₂ ⟶ B₃) (mD : D₁ ⊗ D₂ ⟶ D₃)
    (hp : mA ≫ p₃.hom = (p₁.hom ⊗ₘ p₂.hom) ≫ mB)
    (hq : mA ≫ q₃.hom = (q₁.hom ⊗ₘ q₂.hom) ≫ mD) :
    mB ≫ p₃.inv ≫ q₃.hom = ((p₁.inv ≫ q₁.hom) ⊗ₘ (p₂.inv ≫ q₂.hom)) ≫ mD := by
  have h := conj_mul_square p₁ p₂ p₃ q₁ q₂ q₃ mA mB mA mD
    (CategoryStruct.id A₁) (CategoryStruct.id A₂) (CategoryStruct.id A₃) hp hq (by simp)
  simp only [Category.id_comp] at h
  exact h

section ComparePair

variable {T : Scheme.{u}}
  {L LY LZ : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) LY]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) LZ]
  {a : ℤ}

/-- The isomorphism `L^{⊗ i a} ≅ (L')^{⊗ i}` of a family for the pair `(a, 1)`. -/
abbrev oneFamilyAt (γ : ScaledFamily L LY a 1) (i : ℤ) :
    (laurent L).piece (i * a) ≅ (laurent LY).piece i :=
  familyAt γ i ≪≫ reindexIso LY (show i * 1 = i by ring)

/-- The isomorphisms `oneFamilyAt γ i` of a multiplicative family are multiplicative. -/
theorem mulSheaf_oneFamilyAt (γ : ScaledFamily L LY a 1) (hmul : IsMulScaledFamily γ) (i j : ℤ) :
    (mulPairIso L (degMul (rfl : i + j = i + j) a)).hom ≫ (oneFamilyAt γ (i + j)).hom =
      ((oneFamilyAt γ i).hom ⊗ₘ (oneFamilyAt γ j).hom) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent LY) i j := by
  have hre := mulPairIso_reindex LY (show i * 1 = i by ring) (show j * 1 = j by ring)
    (show (i + j) * 1 = i + j by ring) (degMul (rfl : i + j = i + j) (1 : ℤ))
    (rfl : i + j = i + j)
  change (mulPairIso L (degMul (rfl : i + j = i + j) a)).hom ≫
      (familyAt γ (i + j)).hom ≫ (reindexIso LY (show (i + j) * 1 = i + j by ring)).hom =
    (((familyAt γ i).hom ≫ (reindexIso LY (show i * 1 = i by ring)).hom) ⊗ₘ
        ((familyAt γ j).hom ≫ (reindexIso LY (show j * 1 = j by ring)).hom)) ≫
      SheafOfModules.GradedAlgebra.mulSheaf (laurent LY) i j
  rw [mulSheaf_laurent, ← Category.assoc, mulPairIso_familyAt γ hmul i j, Category.assoc, hre,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [mulPairIso, Iso.trans_hom, reindexIso_self, Iso.refl_hom, Category.comp_id]

/-- The morphism between the tensor powers of the modules of two quadruples compatible at `(a, 1)`
with a third. -/
def comparePairApp (γ : ScaledFamily L LY a 1) (δ : ScaledFamily L LZ a 1) (i : ℤ) :
    (laurent LY).piece i ⟶ (laurent LZ).piece i :=
  (oneFamilyAt γ i).inv ≫ (oneFamilyAt δ i).hom

/-- The morphisms `comparePairApp γ δ i` are multiplicative. -/
theorem comparePairApp_mulSheaf (γ : ScaledFamily L LY a 1) (hγ : IsMulScaledFamily γ)
    (δ : ScaledFamily L LZ a 1) (hδ : IsMulScaledFamily δ) (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent LY) i j ≫ comparePairApp γ δ (i + j) =
      (comparePairApp γ δ i ⊗ₘ comparePairApp γ δ j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent LZ) i j :=
  conj_mul_square_id (oneFamilyAt γ i) (oneFamilyAt γ j) (oneFamilyAt γ (i + j))
    (oneFamilyAt δ i) (oneFamilyAt δ j) (oneFamilyAt δ (i + j)) _ _ _
    (mulSheaf_oneFamilyAt γ hγ i j) (mulSheaf_oneFamilyAt δ hδ i j)

/-- The isomorphism of the Laurent algebras of the modules of two quadruples compatible at `(a, 1)`
with a third. -/
def comparePairIso (γ : ScaledFamily L LY a 1) (hγ : IsMulScaledFamily γ)
    (δ : ScaledFamily L LZ a 1) (hδ : IsMulScaledFamily δ) : laurent LY ≅ laurent LZ where
  hom := homOfMulSheaf _ _ (comparePairApp γ δ) (comparePairApp_mulSheaf γ hγ δ hδ)
  inv := homOfMulSheaf _ _ (comparePairApp δ γ) (comparePairApp_mulSheaf δ hδ γ hγ)
  hom_inv_id := SheafOfModules.GradedAlgebra.Hom.ext fun i ↦ by
    change comparePairApp γ δ i ≫ comparePairApp δ γ i =
      CategoryStruct.id ((laurent LY).piece i)
    simp only [comparePairApp, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  inv_hom_id := SheafOfModules.GradedAlgebra.Hom.ext fun i ↦ by
    change comparePairApp δ γ i ≫ comparePairApp γ δ i =
      CategoryStruct.id ((laurent LZ).piece i)
    simp only [comparePairApp, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- The components of `comparePairIso γ hγ δ hδ`. -/
@[simp] theorem comparePairIso_hom_app (γ : ScaledFamily L LY a 1) (hγ : IsMulScaledFamily γ)
    (δ : ScaledFamily L LZ a 1) (hδ : IsMulScaledFamily δ) (i : ℤ) :
    (comparePairIso γ hγ δ hδ).hom.app i = comparePairApp γ δ i :=
  rfl

end ComparePair

namespace Quadruple

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d e a : ℤ}

/-- The isomorphisms `oneFamilyAt γ n` of a compatibility at `(a, 1)` carry `ψ` to `ψ'`. -/
private theorem app_comp_oneFamilyAt (X : Quadruple f A d) (Y : Quadruple f A e)
    (hm : a * d = 1 * e) (γ : ScaledFamily X.L Y.L a 1)
    (hψ : ∀ (p q : ℤ) (h : IsScaledPair a 1 p q),
      X.twisting.app p ≫ (γ p q h).hom =
        (pullbackFunctor (ringedSpaceHom f)).map
            (eqToHom (congrArg A.piece (h.degree_eq hm))) ≫ Y.twisting.app q)
    (n : ℤ) :
    X.twisting.app (n * a) ≫ (oneFamilyAt γ n).hom =
      (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece
            (show n * a * d = n * e by rw [mul_assoc, hm, one_mul]))) ≫
        Y.twisting.app n := by
  have h1 := hψ (n * a) (n * 1) ⟨n, rfl, rfl⟩
  have h2 := Y.twisting.app_reindex (show n * 1 = n by ring)
  change X.twisting.app (n * a) ≫
      (γ (n * a) (n * 1) ⟨n, rfl, rfl⟩).hom ≫
        (reindexIso Y.L (show n * 1 = n by ring)).hom = _
  rw [← Category.assoc, h1, Category.assoc, h2]
  simp only [CategoryTheory.eqToHom_map, eqToHom_trans_assoc]

/-- Two quadruples of the same degree that are compatible at `(a, 1)` with a third are strictly
equivalent. -/
theorem strictlyEquivalent_of_compatibleAt_one {X : Quadruple f A d} {Y Z : Quadruple f A e}
    (hY : CompatibleAt X Y a 1) (hZ : CompatibleAt X Z a 1) : StrictlyEquivalent Y Z := by
  obtain ⟨hm, γ, hγ, -, hψY⟩ := hY
  obtain ⟨hm', δ, hδ, -, hψZ⟩ := hZ
  refine (strictlyEquivalent_iff_exists_hom _ _).mpr ⟨comparePairIso γ hγ δ hδ, fun n ↦ ?_⟩
  have hY' := app_comp_oneFamilyAt X Y hm γ hψY n
  have hZ' := app_comp_oneFamilyAt X Z hm' δ hψZ n
  have hdeg : n * a * d = n * e := by rw [mul_assoc, hm, one_mul]
  refine (CategoryTheory.cancel_epi ((pullbackFunctor (ringedSpaceHom f)).map
    (eqToHom (congrArg A.piece hdeg)))).mp ?_
  change (pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg A.piece hdeg)) ≫
      Y.twisting.app n ≫ comparePairApp γ δ n = _
  rw [← Category.assoc, ← hY', Category.assoc]
  simp only [comparePairApp, Iso.hom_inv_id_assoc]
  exact hZ'

/-- The pullback of the transition of a quadruple is strictly equivalent to the transition of its
pullback. -/
theorem strictlyEquivalent_pullback_scale {T' : Scheme.{u}} (P : Quadruple f A d) {a : ℤ}
    (ha : 0 < a) (g : T' ⟶ T) :
    StrictlyEquivalent ((P.scale ha).pullback g) ((P.pullback g).scale ha) :=
  strictlyEquivalent_of_compatibleAt_one ((P.compatibleAt_scale ha).pullback g)
    ((P.pullback g).compatibleAt_scale ha)

end Quadruple

/-- The transitions `F_d(T) → F_{a d}(T)` commute with pullback along `g : T' ⟶ T`. -/
theorem Fd.pullback_scale {T' T S : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d a : ℤ}
    (ha : 0 < a) (g : T' ⟶ T) (ξ : Fd A d T) :
    Fd.pullback g (Fd.scale ha ξ) = Fd.scale ha (Fd.pullback g ξ) := by
  obtain ⟨f, x⟩ := ξ
  induction x using Quotient.ind with
  | _ P => exact (Fd.mk_eq_mk_iff _ _).mpr (P.strictlyEquivalent_pullback_scale ha g)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

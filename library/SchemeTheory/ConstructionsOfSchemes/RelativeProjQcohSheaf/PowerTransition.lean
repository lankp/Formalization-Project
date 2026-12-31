/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/PowerTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Equivalence
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.EquivalenceDescent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback

/-!
# The transition of a quadruple to a multiple of its degree

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  For an invertible
module `L` on `T` there are isomorphisms `L^{⊗ i a} ≅ (L^{⊗ a})^{⊗ i}`, multiplicative and unital.
Hence a quadruple of degree `d` with module `L` gives, for `a > 0`, one of degree `a d` with module
`L^{⊗ a}`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.powPowIso`: the isomorphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.scale` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.scale`: the transitions.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.powPowIso_mul` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.powPairIso_oneHom`: the isomorphisms are
  multiplicative and unital.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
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

variable {T : Scheme.{u}}

section Reindex

variable (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]

/-- The multiplications `mulPairIso` are compatible with the isomorphisms given by equal degrees. -/
theorem mulPairIso_reindex {p p' s q q' t : ℤ} (hp : p = q) (hp' : p' = q') (hs : s = t)
    (h : p + p' = s) (h' : q + q' = t) :
    (mulPairIso M h).hom ≫ (reindexIso M hs).hom =
      ((reindexIso M hp).hom ⊗ₘ (reindexIso M hp').hom) ≫ (mulPairIso M h').hom := by
  subst hp
  subst hp'
  subst hs
  simp only [reindexIso_self, Iso.refl_hom, Category.comp_id, id_tensorHom_id, Category.id_comp]

end Reindex

/-- An automorphism of the unit of a monoidal category that is multiplicative for the right unitor
is the identity. -/
private theorem unitIso_hom_eq_id {C : Type*} [Category C] [MonoidalCategory C]
    (g : (𝟙_ C) ≅ (𝟙_ C))
    (h : (g.hom ⊗ₘ g.hom) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom ≫ g.hom) :
    g.hom = 𝟙 (𝟙_ C) := by
  have h1 : (g.hom ⊗ₘ g.hom) ≫ (ρ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom ≫ g.hom ≫ g.hom := by
    rw [tensorHom_def, Category.assoc, ← MonoidalCategory.unitors_equal,
      MonoidalCategory.leftUnitor_naturality, MonoidalCategory.unitors_equal, ← Category.assoc,
      MonoidalCategory.rightUnitor_naturality, Category.assoc]
  rw [h1] at h
  have h2 : g.hom ≫ g.hom = g.hom := (Iso.cancel_iso_hom_left (ρ_ (𝟙_ C)) _ _).mp h
  have : IsIso g.hom := g.isIso_hom
  exact (cancel_epi g.hom).mp (h2.trans (Category.comp_id g.hom).symm)

section PowPow

variable (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The module `L^{⊗ a}`. -/
abbrev powModule (a : ℤ) : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace) :=
  (laurent L).piece a

/-- The isomorphism `L^{⊗ 1 a} ≅ (L^{⊗ a})^{⊗ 1 1}` that gives the isomorphisms `powPowIso`. -/
def powBeta (a : ℤ) :
    (laurent L).piece (1 * a) ≅ (laurent (powModule L a)).piece (1 * 1) :=
  reindexIso L (one_mul a) ≪≫ (oneIsoL (powModule L a)).symm ≪≫
    reindexIso (powModule L a) (show (1 : ℤ) = 1 * 1 by ring)

/-- The isomorphism `L^{⊗ i a} ≅ (L^{⊗ a})^{⊗ i}`, for every integer `i`. -/
def powPowIso (a i : ℤ) : (laurent L).piece (i * a) ≅ (laurent (powModule L a)).piece i :=
  scaledIso (powBeta L a) i ≪≫ reindexIso (powModule L a) (mul_one i)

/-- The isomorphisms `L^{⊗ i a} ≅ (L^{⊗ a})^{⊗ i}` are multiplicative. -/
theorem powPowIso_mul (a i j : ℤ) :
    (mulPairIso L (degMul (rfl : i + j = i + j) a)).hom ≫ (powPowIso L a (i + j)).hom =
      ((powPowIso L a i).hom ⊗ₘ (powPowIso L a j).hom) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) i j := by
  have key := scaledIso_mul (powBeta L a) i j (i + j) rfl rfl
  have hre := mulPairIso_reindex (powModule L a) (mul_one i) (mul_one j) (mul_one (i + j))
    (degMul (rfl : i + j = i + j) (1 : ℤ)) (rfl : i + j = i + j)
  change (mulPairIso L (degMul (rfl : i + j = i + j) a)).hom ≫
      (scaledIso (powBeta L a) (i + j)).hom ≫
        (reindexIso (powModule L a) (mul_one (i + j))).hom = _
  rw [← Category.assoc, key, Category.assoc, hre, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, mulSheaf_laurent]
  simp only [powPowIso, mulPairIso, Iso.trans_hom, reindexIso_self, Iso.refl_hom,
    Category.comp_id]

/-- The isomorphism `L^{⊗ p} ≅ (L^{⊗ a})^{⊗ i}` for `p = i a`. -/
def powPairIso (a : ℤ) {p i : ℤ} (hp : p = i * a) :
    (laurent L).piece p ≅ (laurent (powModule L a)).piece i :=
  reindexIso L hp ≪≫ powPowIso L a i

/-- The isomorphisms `powPairIso` are multiplicative. -/
theorem powPairIso_mul (a : ℤ) {p p' s i j : ℤ} (hp : p = i * a) (hp' : p' = j * a)
    (hs : s = (i + j) * a) (h : p + p' = s) :
    (mulPairIso L h).hom ≫ (powPairIso L a hs).hom =
      ((powPairIso L a hp).hom ⊗ₘ (powPairIso L a hp').hom) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) i j := by
  have hre := mulPairIso_reindex L hp hp' hs h (degMul (rfl : i + j = i + j) a)
  have hpm := powPowIso_mul L a i j
  rw [mulSheaf_laurent] at hpm
  rw [mulSheaf_laurent]
  change (mulPairIso L h).hom ≫ (reindexIso L hs).hom ≫ (powPowIso L a (i + j)).hom = _
  rw [← Category.assoc, hre, Category.assoc, hpm, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]
  rfl

/-- The isomorphism `powPairIso` for `i = 0` is the identity. -/
theorem powPairIso_zero_hom (a : ℤ) :
    (powPairIso L a (show (0 : ℤ) = 0 * a from (zero_mul a).symm)).hom =
      𝟙 (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))) := by
  have h0 : (0 : ℤ) = 0 * a := (zero_mul a).symm
  have hs : (0 : ℤ) = (0 + 0) * a := (zero_mul a).symm
  refine unitIso_hom_eq_id (powPairIso L a h0) ?_
  have hmul := powPairIso_mul L a h0 h0 hs (rfl : (0 : ℤ) + 0 = 0)
  have e1 : SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) 0 0 =
      (ρ_ (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)))).hom :=
    (mulSheaf_laurent (powModule L a) 0 0).trans (mulIso_zero_zero (powModule L a))
  have e2 : (mulPairIso L (rfl : (0 : ℤ) + 0 = 0)).hom =
      (ρ_ (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)))).hom := by
    simp only [mulPairIso, Iso.trans_hom, reindexIso_self, Iso.refl_hom, Category.comp_id]
    exact mulIso_zero_zero L
  exact (congrArg (fun z ↦ ((powPairIso L a h0).hom ⊗ₘ (powPairIso L a h0).hom) ≫ z) e1).symm.trans
    (hmul.symm.trans (congrArg (· ≫ (powPairIso L a hs).hom) e2))

/-- The isomorphism `powPairIso` for `i = 0` preserves the unit. -/
theorem powPairIso_oneHom (a : ℤ) :
    SheafOfModules.GradedAlgebra.oneHom (laurent L) ≫
        (powPairIso L a (show (0 : ℤ) = 0 * a from (zero_mul a).symm)).hom =
      SheafOfModules.GradedAlgebra.oneHom (laurent (powModule L a)) :=
  ((congrArg (fun z ↦ SheafOfModules.GradedAlgebra.oneHom (laurent L) ≫ z)
          (powPairIso_zero_hom L a)).trans
        (Category.comp_id (SheafOfModules.GradedAlgebra.oneHom (laurent L)))).trans
    ((oneHom_laurent L).trans (oneHom_laurent (powModule L a)).symm)

end PowPow

section Scale

variable {S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The pullback of the multiplication of `𝒜` is compatible with the isomorphisms given by equal
degrees. -/
private theorem pullbackMulSheaf_transport
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace))
    {p q p' q' t t' w : ℤ} (hp : p = p') (hq : q = q')
    (u : p + q = t) (v : t = w) (u' : p' + q' = t') (v' : t' = w)
    {Y : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    (z : (pullbackFunctor (ringedSpaceHom f)).obj (A.piece w) ⟶ Y) :
    ((pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg A.piece hp)) ⊗ₘ
          (pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg A.piece hq))) ≫
        inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece p') (A.piece q')) ≫
          (pullbackFunctor (ringedSpaceHom f)).map
              (SheafOfModules.GradedAlgebra.mulSheaf A p' q' ≫
                eqToHom (congrArg A.piece u')) ≫
            (pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg A.piece v')) ≫ z =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece p) (A.piece q)) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (SheafOfModules.GradedAlgebra.mulSheaf A p q ≫ eqToHom (congrArg A.piece u)) ≫
          (pullbackFunctor (ringedSpaceHom f)).map (eqToHom (congrArg A.piece v)) ≫ z := by
  subst hp
  subst hq
  subst v'
  subst v
  simp

namespace Twisting

/-- The components of `ψ` are compatible with the isomorphisms given by equal degrees. -/
theorem app_reindex (ψ : Twisting f A d L) {m n : ℤ} (h : m = n) :
    ψ.app m ≫ (reindexIso L h).hom =
      (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (congrArg (fun k ↦ k * d) h))) ≫ ψ.app n := by
  subst h
  simp only [reindexIso_self, Iso.refl_hom, Category.comp_id, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The component of degree `i` of the transition of `ψ`: that of degree `i a` of `ψ`, followed by
`L^{⊗ i a} ≅ (L^{⊗ a})^{⊗ i}`. -/
def scaleApp (ψ : Twisting f A d L) (a i : ℤ) :
    (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (i * (a * d))) ⟶
      (laurent (powModule L a)).piece i :=
  (pullbackFunctor (ringedSpaceHom f)).map
      (eqToHom (congrArg A.piece (by ring : i * (a * d) = i * a * d))) ≫
    ψ.app (i * a) ≫ (powPowIso L a i).hom

/-- The transition of `ψ` is multiplicative. -/
theorem scaleApp_mul (ψ : Twisting f A d L) (a i j : ℤ) :
    (ψ.scaleApp a i ⊗ₘ ψ.scaleApp a j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) i j =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (i * (a * d)))
          (A.piece (j * (a * d)))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (SheafOfModules.GradedAlgebra.mulSheaf A (i * (a * d)) (j * (a * d)) ≫
              eqToHom (congrArg A.piece
                (by ring : i * (a * d) + j * (a * d) = (i + j) * (a * d)))) ≫
          ψ.scaleApp a (i + j) := by
  have hpm := powPowIso_mul L a i j
  rw [mulSheaf_laurent] at hpm
  have hmul := ψ.app_mul (i * a) (j * a)
  rw [mulSheaf_laurent] at hmul
  have hmul' := congrArg (fun z ↦ z ≫
    (reindexIso L (degMul (rfl : i + j = i + j) a)).hom ≫ (powPowIso L a (i + j)).hom) hmul
  have hre' := congrArg (fun z ↦ z ≫ (powPowIso L a (i + j)).hom)
    (ψ.app_reindex (degMul (rfl : i + j = i + j) a))
  simp only [Category.assoc] at hmul' hre'
  rw [mulSheaf_laurent]
  simp only [scaleApp, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rw [← hpm]
  simp only [mulPairIso, Iso.trans_hom, Category.assoc]
  rw [hmul', hre']
  exact pullbackMulSheaf_transport A (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) _

/-- The transition of `ψ` preserves the unit. -/
theorem scaleApp_one (ψ : Twisting f A d L) (a : ℤ) :
    DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
        (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * (a * d)))) ≫
        ψ.scaleApp a 0 =
      SheafOfModules.GradedAlgebra.oneHom (laurent (powModule L a)) := by
  have hzero : (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * (a * d)))) ≫ ψ.scaleApp a 0 =
      (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ ψ.app 0 ≫
        (powPairIso L a (show (0 : ℤ) = 0 * a from (zero_mul a).symm)).hom := by
    have hr := congrArg (fun z ↦ z ≫ (powPowIso L a 0).hom)
      (ψ.app_reindex (show (0 : ℤ) = 0 * a from (zero_mul a).symm))
    simp only [Category.assoc] at hr
    simp only [scaleApp, powPairIso, Iso.trans_hom]
    rw [hr]
    simp only [← Functor.map_comp_assoc, eqToHom_trans]
  rw [hzero, powPairIso_zero_hom]
  refine Eq.trans ?_ ψ.app_one
  exact congrArg (fun z ↦ DCAG.PullbackGradedAlgebra.pullbackOne (ringedSpaceHom f) A ≫
    (pullbackFunctor (ringedSpaceHom f)).map
        (eqToHom (congrArg A.piece (by ring : (0 : ℤ) = 0 * d))) ≫ z)
    (Category.comp_id (ψ.app 0))

/-- The transition of `ψ` from degree `d` to degree `a d`, with the module `L^{⊗ a}`. -/
def scale (ψ : Twisting f A d L) (a : ℤ) : Twisting f A (a * d) (powModule L a) where
  app i := ψ.scaleApp a i
  app_mul i j := ψ.scaleApp_mul a i j
  app_one := ψ.scaleApp_one a

/-- The components of the transition of `ψ`. -/
@[simp] theorem scale_app (ψ : Twisting f A d L) (a i : ℤ) :
    (ψ.scale a).app i = ψ.scaleApp a i := rfl

end Twisting

namespace Quadruple

/-- The transition of a quadruple from degree `d` to degree `a d`, for `a > 0`. -/
def scale (P : Quadruple f A d) {a : ℤ} (ha : 0 < a) : Quadruple f A (a * d) where
  L := powModule P.L a
  isInvertible := isInvertible_piece P.L a
  twisting := P.twisting.scale a
  epi_app_one := by
    have h1 : Epi (P.twisting.app (1 * a)) :=
      P.twisting.epi_app_of_pos P.epi_app_one (by rw [one_mul]; exact ha)
    change Epi ((pullbackFunctor (ringedSpaceHom f)).map
        (eqToHom (congrArg A.piece (by ring : (1 : ℤ) * (a * d) = 1 * a * d))) ≫
      P.twisting.app (1 * a) ≫ (powPowIso P.L a 1).hom)
    infer_instance

/-- The invertible module of the transition is `L^{⊗ a}`. -/
@[simp] theorem scale_L (P : Quadruple f A d) {a : ℤ} (ha : 0 < a) :
    (P.scale ha).L = powModule P.L a := rfl

/-- The components of the graded map of the transition. -/
@[simp] theorem scale_twisting_app (P : Quadruple f A d) {a : ℤ} (ha : 0 < a) (i : ℤ) :
    (P.scale ha).twisting.app i = P.twisting.scaleApp a i := rfl

end Quadruple

end Scale

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

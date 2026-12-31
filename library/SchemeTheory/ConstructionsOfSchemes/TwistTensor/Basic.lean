/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOnSpaces.Stalk.Restrict
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover

/-!
# The multiplication map `𝒪(a) ⊗ 𝒪(b) → 𝒪(a + b)` on `D₊(pq)`

Let `S` be a graded ring and `X = Proj S`.  Let `p` and `q` be homogeneous of degrees
`e + d` and `e`.  On `D₊(pq)` the quotient `p / q` is a unit of degree `d`, so that `(p / q)ⁿ`
trivializes `𝒪(nd)`.  Hence the multiplication map `𝒪(nd) ⊗ 𝒪(md) ⟶ 𝒪(nd + md)` is an isomorphism on
`D₊(pq)`.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.twistMultiplicationMap_tmul`: the multiplication map on pure
  tensors of sections.
* `DCAG.AlgebraicGeometry.TwistTensor.isIso_twistMultiplicationMap_over_basicOpen_mul`: the
  isomorphism on `D₊(pq)`.
* `DCAG.AlgebraicGeometry.TwistTensor.ratioLocus_le_whereInvertible`: the union of the `D₊(fg)` with
  `deg f = deg g + d` is contained in the largest open on which the twists by multiples of `d` are
  invertible and multiply isomorphically ([Stacks, Tag 01MU]).
* `DCAG.AlgebraicGeometry.TwistTensor.isIso_twistMultiplicationMap_of_ratioLocus_eq_top`: if this
  union is `Proj S`, the multiplication map is an isomorphism.

## References

* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
open DCAG.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Let `A`, `B` and `C` be free of rank one.  A map `A ⊗ B → C` that is linear in the first factor
and sends the tensor of the generators to the generator is bijective. -/
private lemma bijective_of_tmul_generators (eA : R ≃ₗ[R] A) (eB : R ≃ₗ[R] B) (eC : R ≃ₗ[R] C)
    (h : A ⊗[R] B → C)
    (hsmul : ∀ (r : R) (x : A) (y : B), h ((r • x) ⊗ₜ[R] y) = r • h (x ⊗ₜ[R] y))
    (hgen : h (eA 1 ⊗ₜ[R] eB 1) = eC 1) : Function.Bijective h := by
  set ψ : R ≃ₗ[R] A ⊗[R] B := (TensorProduct.lid R R).symm.trans (TensorProduct.congr eA eB)
    with hψ
  have hψ_apply : ∀ r : R, ψ r = (r • eA 1) ⊗ₜ[R] eB 1 := by
    intro r
    have h1 : ψ r = eA 1 ⊗ₜ[R] eB r := by
      rw [hψ]
      simp [TensorProduct.congr_tmul]
    rw [h1, show eB r = r • eB 1 by rw [← eB.map_smul, smul_eq_mul, mul_one],
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have key : ∀ r : R, h (ψ r) = eC r := by
    intro r
    rw [hψ_apply, hsmul, hgen, ← eC.map_smul, smul_eq_mul, mul_one]
  have hcomp : (h : A ⊗[R] B → C) = (eC : R → C) ∘ (ψ.symm : A ⊗[R] B → R) := by
    funext z
    have := key (ψ.symm z)
    rwa [LinearEquiv.apply_symm_apply] at this
  rw [hcomp]
  exact eC.bijective.comp ψ.symm.bijective

/-- The localization of `S ⊗ S ≃ S`, on the tensor product of the localizations, is multiplication.
-/
private lemma map_lid_tensorLocalization (P : Submonoid S) (u v : LocalizedModule P S) :
    LocalizedModule.map P (TensorProduct.lid S S).toLinearMap
      (tensorLocalizationEquivOverLocalization (S := S) (M := S) (N := S) P (u ⊗ₜ[S] v))
      = u * v := by
  induction u using LocalizedModule.induction_on with
  | h x s =>
    induction v using LocalizedModule.induction_on with
    | h y t =>
      rw [tensorLocalizationEquivOverLocalization_mk, LocalizedModule.map_mk,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul]
      exact (Localization.mk_mul _ _ _ _).symm

variable {p q : S} {e d : ℕ}

/-- The product of `(p / q)ⁿ` and `(p / q)ᵐ` is `(p / q)ⁿ⁺ᵐ` at every point of `D₊(pq)`. -/
lemma ratioFun_mul (n m : ℤ) {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 (p * q)) (x : W) :
    ratioFun 𝒮 n hW x * ratioFun 𝒮 m hW x = ratioFun 𝒮 (n + m) hW x := by
  rw [ratioFun, ratioFun, ratioFun, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp only [Submonoid.coe_mul]
  calc q ^ (n + m).toNat * p ^ (-(n + m)).toNat
        * (p ^ n.toNat * q ^ (-n).toNat * (p ^ m.toNat * q ^ (-m).toNat))
      = p ^ (n.toNat + m.toNat + (-(n + m)).toNat)
        * q ^ ((-n).toNat + (-m).toNat + (n + m).toNat) := by
        simp only [pow_add]
        ring
    _ = p ^ ((n + m).toNat + (-n).toNat + (-m).toNat)
        * q ^ ((-(n + m)).toNat + n.toNat + m.toNat) := by congr 2 <;> lia
    _ = q ^ n.toNat * p ^ (-n).toNat * (q ^ m.toNat * p ^ (-m).toNat)
        * (p ^ (n + m).toNat * q ^ (-(n + m)).toNat) := by
        simp only [pow_add]
        ring

/-- The multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` sends the pure tensor of two sections to the
section whose value at each point is the product of their values. -/
lemma twistMultiplicationMap_tmul (a b : ℤ) (W : Opens (ProjectiveSpectrum.top 𝒮))
    (ς : ProjectiveSpectrum.Proj.moduleSections 𝒮 (twistGrading (S := S) 𝒮 a) W)
    (τ : ProjectiveSpectrum.Proj.moduleSections 𝒮 (twistGrading (S := S) 𝒮 b) W) (x : W) :
    ((((twistMultiplicationMap 𝒮 a b).val.app (op W)).hom
      (toTensorSheafSection (AlgebraicGeometry.Proj 𝒮).toRingedSpace
        (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b) (op W) (ς ⊗ₜ[_] τ))).1 x)
      = ς.1 x * τ.1 x := by
  let _ := tensorGradingDecomposition (S := S) 𝒮 (twistGrading (S := S) 𝒮 a)
    (twistGrading (S := S) 𝒮 b)
  let _ := tensorGrading_gradedSMul (S := S) 𝒮 (twistGrading (S := S) 𝒮 a)
    (twistGrading (S := S) 𝒮 b)
  have hcomp : ((twistMultiplicationMap 𝒮 a b).val.app (op W)).hom
      (toTensorSheafSection (AlgebraicGeometry.Proj 𝒮).toRingedSpace
        (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b) (op W) (ς ⊗ₜ[_] τ))
      = ((associatedModuleSheafMap 𝒮
          (DCAG.GradedModule.tensorGrading (S := S) (twistGrading (S := S) 𝒮 a)
            (twistGrading (S := S) 𝒮 b))
          (twistGrading (S := S) 𝒮 (a + b)) (TensorProduct.lid S S).toLinearMap
          (twistMultiplication_preserves_grading 𝒮 a b)).val.app (op W)).hom
        (((associatedModuleSheafTensorMap 𝒮 (twistGrading (S := S) 𝒮 a)
            (twistGrading (S := S) 𝒮 b)).val.app (op W)).hom
          (toTensorSheafSection (AlgebraicGeometry.Proj 𝒮).toRingedSpace
            (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b) (op W) (ς ⊗ₜ[_] τ))) := rfl
  have hstep : ((twistMultiplicationMap 𝒮 a b).val.app (op W)).hom
      (toTensorSheafSection (AlgebraicGeometry.Proj 𝒮).toRingedSpace
        (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b) (op W) (ς ⊗ₜ[_] τ))
      = ((associatedModuleSheafMap 𝒮
          (DCAG.GradedModule.tensorGrading (S := S) (twistGrading (S := S) 𝒮 a)
            (twistGrading (S := S) 𝒮 b))
          (twistGrading (S := S) 𝒮 (a + b)) (TensorProduct.lid S S).toLinearMap
          (twistMultiplication_preserves_grading 𝒮 a b)).val.app (op W)).hom
        (tensorModuleSectionsAddHom 𝒮 (twistGrading (S := S) 𝒮 a)
          (twistGrading (S := S) 𝒮 b) W (ς ⊗ₜ[_] τ)) :=
    hcomp.trans (congrArg _ (associatedModuleSheafTensorMap_app_toTensorSheafSection 𝒮
      (twistGrading (S := S) 𝒮 a) (twistGrading (S := S) 𝒮 b) (op W) _))
  rw [hstep, tensorModuleSectionsAddHom_tmul]
  exact map_lid_tensorLocalization _ _ _

/-- The trivialization of `𝒪(nd)` on an open of `D₊(pq)` sends `1` to `(p / q)ⁿ`. -/
lemma ratioEquiv_one (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e) {n c : ℤ}
    (hc : (n : ℤ) * d = c) {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 (p * q)) :
    ratioEquiv 𝒮 hp hq hc hW 1 = ratioSection 𝒮 hp hq hc hW := by
  change ratioHom 𝒮 hp hq hc hW 1 = _
  rw [ratioHom, LinearMap.toSpanSingleton_apply, one_smul]

/-- For an open `W` of `D₊(pq)`, the map `𝒪(a)(W) ⊗ 𝒪(b)(W) → 𝒪(a + b)(W)` is bijective. -/
lemma bijective_twistMultiplicationMap_toTensorSheafSection
    (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e) {n m a b : ℤ}
    (ha : (n : ℤ) * d = a) (hb : (m : ℤ) * d = b)
    {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 (p * q)) :
    Function.Bijective (fun z ↦ ((twistMultiplicationMap 𝒮 a b).val.app (op W)).hom
      (toTensorSheafSection (AlgebraicGeometry.Proj 𝒮).toRingedSpace
        (twistingSheaf 𝒮 a) (twistingSheaf 𝒮 b) (op W) z)) := by
  have hab : (n + m : ℤ) * d = a + b := by
    rw [← ha, ← hb]
    ring
  refine bijective_of_tmul_generators (ratioEquiv 𝒮 hp hq ha hW) (ratioEquiv 𝒮 hp hq hb hW)
    (ratioEquiv 𝒮 hp hq hab hW) _ (fun r x y ↦ ?_) ?_
  · refine Subtype.ext (funext fun z ↦ ?_)
    calc _ = (r • x).1 z * y.1 z := twistMultiplicationMap_tmul 𝒮 a b W (r • x) y z
      _ = HomogeneousLocalization.val (r.1 z) * (x.1 z * y.1 z) := mul_assoc _ _ _
      _ = _ := congrArg (fun t ↦ HomogeneousLocalization.val (r.1 z) * t)
        (twistMultiplicationMap_tmul 𝒮 a b W x y z).symm
  · rw [ratioEquiv_one, ratioEquiv_one, ratioEquiv_one]
    refine Subtype.ext (funext fun x ↦ ?_)
    exact (twistMultiplicationMap_tmul 𝒮 a b W _ _ x).trans (ratioFun_mul 𝒮 n m hW x)

/-- The image in `Y` of an open of an open subspace `U` is contained in `U`. -/
lemma imF_obj_le {Y : TopCat} (U : Opens Y)
    (V : Opens ((Opens.toTopCat Y).obj U)) : (TopCat.Presheaf.imF U).obj V ≤ U := by
  rintro y ⟨v, -, rfl⟩
  exact v.2

/-- The unit of the sheafification adjunction is an isomorphism on stalks. -/
private lemma isIso_stalkFunctor_map_sheafificationForgetAdjunction_unit {T : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology T) CommRingCat.{u}) (x : T)
    (P : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf R).obj).map
        ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).unit.app P))) := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app,
    ← DCAG.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, Functor.map_comp,
    PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  exact IsIso.comp_isIso' (IsIso.comp_isIso'
    (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P.presheaf)
    inferInstance) inferInstance

/-- The map from the presheaf tensor product of `𝒪(a)` and `𝒪(b)` to its sheafification, on the
presheaves of abelian groups. -/
def twistUnitAb (a b : ℤ) :=
  (PresheafOfModules.toPresheaf.{u} (DCAG.SheafOfModules.TensorStalkRingedSpace.O
    (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      (⟨(AlgebraicGeometry.Proj 𝒮).toRingedSpace.presheaf,
        (AlgebraicGeometry.Proj 𝒮).toRingedSpace.IsSheaf⟩ : Sheaf _ CommRingCat.{u})).unit.app
      (PresheafOfModules.tensorObj (O := (AlgebraicGeometry.Proj 𝒮).toRingedSpace.presheaf)
        (twistingSheaf 𝒮 a).val (twistingSheaf 𝒮 b).val))

/-- The multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)`, on the presheaves of abelian groups. -/
def twistMultAb (a b : ℤ) :=
  (PresheafOfModules.toPresheaf.{u} (DCAG.SheafOfModules.TensorStalkRingedSpace.O
    (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map
    (twistMultiplicationMap 𝒮 a b).val

/-- The multiplication map is an isomorphism on the stalks at the points of `D₊(pq)`. -/
lemma isIso_stalkFunctor_map_twistMultiplication
    (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e) {n m a b : ℤ}
    (ha : (n : ℤ) * d = a) (hb : (m : ℤ) * d = b)
    {x : ProjectiveSpectrum.top 𝒮}
    (hx : x ∈ ProjectiveSpectrum.basicOpen 𝒮 (p * q)) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (twistMultAb 𝒮 a b)) := by
  set U : Opens ↑(AlgebraicGeometry.Proj 𝒮).toRingedSpace.toPresheafedSpace :=
    ProjectiveSpectrum.basicOpen 𝒮 (p * q) with hU
  have hwhisk : IsIso (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
      (twistUnitAb 𝒮 a b ≫ twistMultAb 𝒮 a b)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_twistMultiplicationMap_toTensorSheafSection 𝒮 hp hq ha hb
      (W := (TopCat.Presheaf.imF U).obj V.unop) (imF_obj_le U V.unop)
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
      (⟨x, hx⟩ : ↥U)).map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
      (twistUnitAb 𝒮 a b ≫ twistMultAb 𝒮 a b))) := inferInstance
  have h3 := (TopCat.Presheaf.isIso_stalkFunctor_map_whiskerLeft_iff U _ _
    (twistUnitAb 𝒮 a b ≫ twistMultAb 𝒮 a b) ⟨x, hx⟩).mp h2
  have h4 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (U.inclusion' ⟨x, hx⟩)).map
      (twistUnitAb 𝒮 a b ≫ twistMultAb 𝒮 a b)
      = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (U.inclusion' ⟨x, hx⟩)).map
          (twistUnitAb 𝒮 a b) ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (U.inclusion' ⟨x, hx⟩)).map
          (twistMultAb 𝒮 a b) := Functor.map_comp _ _ _
  rw [h4] at h3
  have hηiso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
      (U.inclusion' ⟨x, hx⟩)).map (twistUnitAb 𝒮 a b)) :=
    isIso_stalkFunctor_map_sheafificationForgetAdjunction_unit _ _ _
  exact (@isIso_comp_left_iff _ _ _ _ _ _ _ hηiso).mp h3

/-- The multiplication map is bijective on sections over every open of `D₊(pq)`. -/
lemma bijective_twistMultiplicationMap_app
    (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e) {n m a b : ℤ}
    (ha : (n : ℤ) * d = a) (hb : (m : ℤ) * d = b)
    {W : Opens (ProjectiveSpectrum.top 𝒮)}
    (hW : W ≤ ProjectiveSpectrum.basicOpen 𝒮 (p * q)) :
    Function.Bijective (ConcreteCategory.hom ((twistMultAb 𝒮 a b).app (op W))) := by
  refine TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
    ((SheafOfModules.toSheaf.{u} (structureSheafRing
      (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map (twistMultiplicationMap 𝒮 a b)) W
    (fun x hx ↦ ?_)
  have h := isIso_stalkFunctor_map_twistMultiplication 𝒮 hp hq ha hb (x := x) (hW hx)
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

/-- A morphism of sheaves of modules is an isomorphism if it is one of sheaves of abelian groups. -/
private lemma isIso_of_isIso_toSheaf_map {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) (h : IsIso ((SheafOfModules.toSheaf.{u} R).map f)) : IsIso f :=
  @isIso_of_reflects_iso _ _ _ _ _ _ f (SheafOfModules.toSheaf.{u} R) h
    PresheafOfModules.instReflectsIsomorphismsSheafOfModulesSheafAddCommGrpCatToSheaf_1

/-- For `p` and `q` homogeneous of degrees `e + d` and `e`, and `a` and `b` divisible by `d`, the
multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` is an isomorphism on `D₊(pq)`. -/
theorem isIso_twistMultiplicationMap_over_basicOpen_mul
    (hp : p ∈ 𝒮 (e + d)) (hq : q ∈ 𝒮 e) {n m a b : ℤ}
    (ha : (n : ℤ) * d = a) (hb : (m : ℤ) * d = b) :
    IsIso ((twistMultiplicationMap 𝒮 a b).over
      (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q))) := by
  have hmap : IsIso ((SheafOfModules.forget.{u}
      ((structureSheafRing (AlgebraicGeometry.Proj
        𝒮).toRingedSpace).over
        (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q))) ⋙
      PresheafOfModules.toPresheaf.{u} _).map ((twistMultiplicationMap 𝒮 a b).over
        (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_twistMultiplicationMap_app 𝒮 hp hq ha hb (W := V.unop.left)
      (leOfHom V.unop.hom)
  have hsheaf : IsIso ((SheafOfModules.toSheaf.{u}
      ((structureSheafRing (AlgebraicGeometry.Proj 𝒮).toRingedSpace).over
        (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)))).map
      ((twistMultiplicationMap 𝒮 a b).over
        (AlgebraicGeometry.Proj.basicOpen 𝒮 (p * q)))) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf _ _) hmap inferInstance
  exact isIso_of_isIso_toSheaf_map _ hsheaf

/-- The union of the opens `D₊(fg)` with `deg f = deg g + k` is contained in `W_k`. -/
theorem ratioLocus_le_whereInvertible (k : ℕ) :
    DCAG.AlgebraicGeometry.ProjShared.ratioLocus 𝒮 k ≤ whereInvertible 𝒮 k :=
  ratioLocus_le_whereInvertible_of_isIso_mul 𝒮 k fun _ f g n m ↦
    isIso_twistMultiplicationMap_over_basicOpen_mul 𝒮 f.2 g.2 (mul_comm (n : ℤ) (k : ℤ))
      (mul_comm (m : ℤ) (k : ℤ))

/-- If the opens `D₊(fg)` with `deg f = deg g + k` cover `Proj S`, the multiplication map
`𝒪(kn) ⊗ 𝒪(km) ⟶ 𝒪(kn + km)` is an isomorphism.  For `k = 1` this holds if `S` is generated in
degree one. -/
theorem isIso_twistMultiplicationMap_of_ratioLocus_eq_top {k : ℕ}
    (hk : DCAG.AlgebraicGeometry.ProjShared.ratioLocus 𝒮 k = ⊤) (n m : ℤ) :
    IsIso (twistMultiplicationMap 𝒮 ((k : ℤ) * n) ((k : ℤ) * m)) := by
  have hstalk : ∀ x : ↑↑(AlgebraicGeometry.Proj 𝒮).toRingedSpace.toPresheafedSpace,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((SheafOfModules.toSheaf.{u} (structureSheafRing
          (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map
          (twistMultiplicationMap 𝒮 ((k : ℤ) * n) ((k : ℤ) * m))).hom) := by
    intro x
    have hx : x ∈ (⨆ (j : ℕ) (f : 𝒮 (j + k)) (g : 𝒮 j),
        AlgebraicGeometry.Proj.basicOpen 𝒮 ((f : S) * (g : S))) := by
      rw [iSup_basicOpen_mul_eq_ratioLocus, hk]
      trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    obtain ⟨f, hf⟩ := Opens.mem_iSup.mp hj
    obtain ⟨g, hg⟩ := Opens.mem_iSup.mp hf
    exact isIso_stalkFunctor_map_twistMultiplication 𝒮 f.2 g.2 (mul_comm (n : ℤ) (k : ℤ))
      (mul_comm (m : ℤ) (k : ℤ)) hg
  have h := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    ((SheafOfModules.toSheaf.{u} (structureSheafRing
      (AlgebraicGeometry.Proj 𝒮).toRingedSpace)).map
      (twistMultiplicationMap 𝒮 ((k : ℤ) * n) ((k : ℤ) * m)))
  exact isIso_of_isIso_toSheaf_map _ h

end DCAG.AlgebraicGeometry.TwistTensor

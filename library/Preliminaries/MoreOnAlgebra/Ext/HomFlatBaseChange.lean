/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocalizedOfTensorProductEquiv
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Ext.FlatBaseChange

/-!
# Flat base change of morphisms and of classes in Ext

Let $A \to B$ be a flat ring map, $K \in D(A)$ pseudo-coherent and bounded below and $M \in D(A)$
bounded below.  The base change map of derived Hom is an isomorphism
(`DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange`, [Stacks, Tag 0A6A]), so
$B \otimes_A \operatorname{Hom}(K, M) \cong \operatorname{Hom}(K_B, M_B)$, and this isomorphism is
natural in $K$ and $M$.  It follows that it sends $1 \otimes x$ to the extension of scalars $x_B$,
up to an automorphism of $K_B$ which does not depend on $x$.  For modules this describes the
isomorphism $B \otimes_A \operatorname{Ext}^n_A(M, N) \cong \operatorname{Ext}^n_B(M_B, N_B)$ on
classes.

## Main definitions

* `DCAG.DerivedHom.BaseChangeIso.homBaseChangeEquiv`: the isomorphism
  $B \otimes_A \operatorname{Hom}(K, M) \cong \operatorname{Hom}(K_B, M_B)$, which is $H^0$ of the
  base change map.
* `DCAG.DerivedHom.BaseChangeIso.homExtendEquiv`: the same, normalized to send $1 \otimes x$ to
  $x_B$.
* `DCAG.DerivedHom.BaseChangeIso.extBaseChangeEquiv`,
  `DCAG.DerivedHom.BaseChangeIso.extBaseChange`: the isomorphism for Ext of modules, and the base
  change of a class.

## Main results

* `DCAG.DerivedHom.BaseChangeIso.homExtendEquiv_one_tmul`,
  `DCAG.DerivedHom.BaseChangeIso.extBaseChange_hom`: the values on $1 \otimes x$.
* `DCAG.DerivedHom.BaseChangeIso.isLocalizedModule_extBaseChange`: for $B = A_t$, the base change
  of classes is a localization.

## Implementation notes

The derived categories are the standard model.  The derived Hom is that of
`DCAG.DerivedHom.derivedHomAdjunctionOverRing`.

## References

* [Stacks, Tags 0A6A, 0E1X]

## Tags

derived Hom, Ext, flat base change
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.DerivedHom.BaseChangeIso

open DCAG.DerivedHom DCAG.DerivedHom.ExtComparison DCAG.DerivedHom

section DegreeZero

variable (A : Type u) [CommRing A] (K M : DerivedCategory (ModuleCat.{u} A))

/-- Morphisms from the unit of the derived tensor product to $N$ are $H^0(N)$: AxiomMath's
`DCAG.DerivedHom.ExtComparison.homologyZeroNatIso`. -/
def homologyZeroEquiv (N : DerivedCategory (ModuleCat.{u} A)) :
    (derivedTensorUnit.{u, u, u + 1} A ⟶ N) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj N : Type u) :=
  Linear.homCongr A (unitIsoSingle.{u, u} A) (Iso.refl _) ≪≫ₗ
      ((homologyZeroNatIso.{u, u} A).app N).toLinearEquiv ≪≫ₗ
        ULift.moduleEquiv (R := A)
          (M := ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj N))

/-- The isomorphism `homologyZeroEquiv` sends `x` to the class in $H^0(N)$ that AxiomMath's
`homologyZeroNatIso` assigns to `x`, read as a morphism from `A` placed in degree zero. -/
theorem homologyZeroEquiv_apply (N : DerivedCategory (ModuleCat.{u} A))
    (x : derivedTensorUnit.{u, u, u + 1} A ⟶ N) :
    homologyZeroEquiv A N x = ULift.down ((homologyZeroNatIso.{u, u} A).hom.app N
      ((unitIsoSingle.{u, u} A).inv ≫ x : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (ULift.{u} A)) ⟶ N)) := by
  refine congrArg (fun y ↦ ULift.down ((homologyZeroNatIso.{u, u} A).hom.app N y)) ?_
  exact (Linear.homCongr_apply A _ _ _).trans (by simp)

/-- The isomorphism `homologyZeroEquiv` is natural. -/
theorem homologyZeroEquiv_comp {N N' : DerivedCategory (ModuleCat.{u} A)} (g : N ⟶ N')
    (x : derivedTensorUnit.{u, u, u + 1} A ⟶ N) :
    homologyZeroEquiv A N' (x ≫ g) =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map g (homologyZeroEquiv A N x) := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((homologyZeroNatIso.{u, u} A).hom.naturality g)) ((unitIsoSingle.{u, u} A).inv ≫ x :
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (ULift.{u} A)) ⟶ N)
  rw [homologyZeroEquiv_apply, homologyZeroEquiv_apply]
  refine Eq.trans ?_ (congrArg ULift.down h)
  exact congrArg (fun y ↦ ULift.down ((homologyZeroNatIso.{u, u} A).hom.app N' y))
    (Category.assoc _ _ _).symm

/-- The isomorphism $\operatorname{Hom}(K, M) \cong H^0(R\operatorname{Hom}_A(K, M))$, for the
derived Hom with which AxiomMath states [Stacks, Tags 0E1X, 0A6A]. -/
def homLinearEquivHomologyZero : (K ⟶ M) ≃ₗ[A]
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
      ((ScalarTransportedInternalHom.hom.{u, u} A).obj (op K, M)) : Type u) :=
  (homZeroLinearEquivOverRing.{u, u} A K M).symm ≪≫ₗ homologyZeroEquiv A _

variable {A K M} {K' M' : DerivedCategory (ModuleCat.{u} A)}

/-- The isomorphism of AxiomMath between morphisms from the unit to $R\operatorname{Hom}(K, M)$ and
morphisms $K \to M$ is natural in $M$. -/
theorem homZeroEquivOverRing_naturality_right (m : M ⟶ M')
    (u : derivedTensorUnit.{u, u, u + 1} A ⟶
      (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.obj (op K, M)) :
    homZeroEquivOverRing.{u, u} A K M'
        (u ≫ (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.map (𝟙 (op K), m)) =
      homZeroEquivOverRing.{u, u} A K M u ≫ m := by
  dsimp only [homZeroEquivOverRing, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [DerivedHomAdjunction.homEquiv_naturality_right, Category.assoc]

/-- The same isomorphism is natural in $K$ and $M$. -/
theorem homZeroEquivOverRing_naturality (k : K' ⟶ K) (m : M ⟶ M')
    (u : derivedTensorUnit.{u, u, u + 1} A ⟶
      (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.obj (op K, M)) :
    homZeroEquivOverRing.{u, u} A K' M' (u ≫ (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.map
        ((k.op, m) : (op K, M) ⟶ (op K', M'))) =
      k ≫ homZeroEquivOverRing.{u, u} A K M u ≫ m := by
  have h : (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.map
        ((k.op, m) : (op K, M) ⟶ (op K', M')) =
      (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.map
          ((𝟙 (op K), m) : (op K, M) ⟶ (op K, M')) ≫
        (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.map
          ((k.op, 𝟙 M') : (op K, M') ⟶ (op K', M')) := by
    rw [← Functor.map_comp]
    exact congrArg _ (Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm)
  rw [h, ← Category.assoc, homZeroEquivOverRing_naturality_left,
    homZeroEquivOverRing_naturality_right]

/-- The isomorphism `homLinearEquivHomologyZero` is natural in $K$ and $M$. -/
theorem homLinearEquivHomologyZero_naturality (k : K' ⟶ K) (m : M ⟶ M') (x : K ⟶ M) :
    homLinearEquivHomologyZero A K' M' (k ≫ x ≫ m) =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
        ((ScalarTransportedInternalHom.hom.{u, u} A).map
          ((k.op, m) : (op K, M) ⟶ (op K', M'))) (homLinearEquivHomologyZero A K M x) := by
  have h : (homZeroLinearEquivOverRing.{u, u} A K' M').symm (k ≫ x ≫ m) =
      (homZeroLinearEquivOverRing.{u, u} A K M).symm x ≫
        (derivedHomAdjunctionOverRing.{u, u, u + 1} A).hom.map
          ((k.op, m) : (op K, M) ⟶ (op K', M')) := by
    rw [LinearEquiv.symm_apply_eq]
    refine Eq.symm ((homZeroEquivOverRing_naturality k m _).trans ?_)
    exact congrArg (fun y ↦ k ≫ y ≫ m)
      ((homZeroLinearEquivOverRing.{u, u} A K M).apply_symm_apply x)
  exact (congrArg (homologyZeroEquiv A _) h).trans (homologyZeroEquiv_comp A _ _)

end DegreeZero

section BaseChange

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)

variable (L : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  (comparison : DerivedCategory.Q ⋙ L ⟶
    (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
  [L.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]

/-- For $A \to B$ flat, $H^0(N) \otimes_A B \cong H^0(N \otimes_A^{\mathbf{L}} B)$, naturally in
$N$. Here $- \otimes_A^{\mathbf{L}} B$ is any total left derived functor `L` of extension of
scalars. -/
def extendHomologyNatIso :
    DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0 ⋙ ModuleCat.extendScalars.{u, u, u} f ≅
      L ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0 :=
  haveI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  haveI := RingTheory.TorIndependence.isLeftDerivedFunctor_mapDerivedCategory
    (ModuleCat.extendScalars.{u, u, u} f)
  (DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
      (ModuleCat.extendScalars.{u, u, u} f) 0).symm ≪≫
    Functor.isoWhiskerRight (Functor.leftDerivedNatIso
      (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategory L
        (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.hom comparison
          (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) (Iso.refl _))
      (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0)

variable (K M : DerivedCategory (ModuleCat.{u} A))
  (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
  (hM : (DerivedCategory.TStructure.t).plus M)

/-- For $A \to B$ flat, $K$ pseudo-coherent and $M$ bounded below, the isomorphism of $B$-modules $B
\otimes_A \operatorname{Hom}(K, M) \cong \operatorname{Hom}(K_B, M_B)$ given by [Stacks, Tag 0A6A]:
it is $H^0$ of `DCAG.DerivedHom.BaseChangeIso.derivedHomBaseChangeIso`, the isomorphism
$R\operatorname{Hom}_A(K, M) \otimes_A^{\mathbf{L}} B \cong R\operatorname{Hom}_B(K_B, M_B)$.
AxiomMath has it as `DCAG.DerivedHom.HomModuleBaseChange.homBaseChangeLinearEquiv`; it is a
composite of natural isomorphisms here, so that `homBaseChangeEquiv_naturality` can be read off. -/
def homBaseChangeEquiv :
    letI := f.toAlgebra
    B ⊗[A] (K ⟶ M) ≃ₗ[B] (L.obj K ⟶ L.obj M) :=
  letI := f.toAlgebra
  LinearEquiv.baseChange A B _ _ (homLinearEquivHomologyZero A K M) ≪≫ₗ
    ((extendHomologyNatIso f hf L comparison).app _).toLinearEquiv ≪≫ₗ
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).mapIso
        (derivedHomBaseChangeIso f hf L comparison K M hK hM)).toLinearEquiv ≪≫ₗ
          (homLinearEquivHomologyZero B _ _).symm

variable {K M} {K' M' : DerivedCategory (ModuleCat.{u} A)}
  (hK' : DCAG.PseudoCoherence.IsPseudoCoherent K')
  (hM' : (DerivedCategory.TStructure.t).plus M')

/-- The base change isomorphism $R\operatorname{Hom}_A(K, M) \otimes_A^L B \cong
R\operatorname{Hom}_B(K \otimes_A^L B, M \otimes_A^L B)$ is natural in $K$ and $M$. -/
theorem derivedHomBaseChangeIso_naturality (k : K' ⟶ K) (m : M ⟶ M') :
    L.map ((ScalarTransportedInternalHom.hom.{u, u} A).map
          ((k.op, m) : (op K, M) ⟶ (op K', M'))) ≫
        (derivedHomBaseChangeIso f hf L comparison K' M' hK' hM').hom =
      (derivedHomBaseChangeIso f hf L comparison K M hK hM).hom ≫
        (ScalarTransportedInternalHom.hom.{u, u} B).map
          (((L.map k).op, L.map m) :
            (op (L.obj K), L.obj M) ⟶
              (op (L.obj K'), L.obj M')) :=
  DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange_naturality.{u, u, u} f
    L comparison k m

/-- The isomorphism `homBaseChangeEquiv` is natural in $K$ and $M$. -/
theorem homBaseChangeEquiv_naturality (k : K' ⟶ K) (m : M ⟶ M') (x : K ⟶ M) :
    letI := f.toAlgebra
    homBaseChangeEquiv f hf L comparison K' M' hK' hM' (1 ⊗ₜ (k ≫ x ≫ m)) =
      L.map k ≫ homBaseChangeEquiv f hf L comparison K M hK hM (1 ⊗ₜ x) ≫
        L.map m := by
  let := f.toAlgebra
  apply (homLinearEquivHomologyZero B _ _).injective
  rw [homLinearEquivHomologyZero_naturality]
  refine ((homLinearEquivHomologyZero B _ _).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (congrArg (fun y ↦ (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
    ((ScalarTransportedInternalHom.hom.{u, u} B).map
          (((L.map k).op, L.map m) :
            (op (L.obj K), L.obj M) ⟶
              (op (L.obj K'), L.obj M'))) y)
        ((homLinearEquivHomologyZero B _ _).apply_symm_apply _)).symm
  let y := homLinearEquivHomologyZero A K M x
  let g := (ScalarTransportedInternalHom.hom.{u, u} A).map ((k.op, m) : (op K, M) ⟶ (op K', M'))
  let e : (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).obj (L.obj _) :=
    (extendHomologyNatIso f hf L comparison).hom.app _ ((1 : B) ⊗ₜ[A] y)
  have h₁ : (extendHomologyNatIso f hf L comparison).hom.app _
      ((1 : B) ⊗ₜ[A] (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map g y) =
        (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map (L.map g) e :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((extendHomologyNatIso f hf L comparison).hom.naturality g))
      ((1 : B) ⊗ₜ[A] y)
  have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
      (derivedHomBaseChangeIso_naturality f hf L comparison hK hM hK' hM' k m))) e
  rw [Functor.map_comp, Functor.map_comp] at h₂
  refine Eq.trans (congrArg (fun z ↦ (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 0).map
    (derivedHomBaseChangeIso f hf L comparison K' M' hK' hM').hom z) ?_) h₂
  refine Eq.trans ?_ h₁
  exact congrArg (fun z ↦ (extendHomologyNatIso f hf L comparison).hom.app _ ((1 : B) ⊗ₜ[A] z))
    (homLinearEquivHomologyZero_naturality k m x)

section Value

variable (hKp : (DerivedCategory.TStructure.t).plus K)

/-- The endomorphism of $K_B$ which corresponds to $1 \otimes \operatorname{id}_K$ under
`homBaseChangeEquiv`. -/
def homBaseChangeUnit : L.obj K ⟶ L.obj K :=
  letI := f.toAlgebra
  homBaseChangeEquiv f hf L comparison K K hK hKp (1 ⊗ₜ 𝟙 K)

/-- The value of `homBaseChangeEquiv` on $1 \otimes x$ is $x_B$ composed with the endomorphism
`homBaseChangeUnit` of the source, by naturality. -/
theorem homBaseChangeEquiv_one_tmul (x : K ⟶ M) :
    letI := f.toAlgebra
    homBaseChangeEquiv f hf L comparison K M hK hM (1 ⊗ₜ x) =
      homBaseChangeUnit f hf L comparison hK hKp ≫ L.map x := by
  let := f.toAlgebra
  have h := homBaseChangeEquiv_naturality f hf L comparison hK hKp hK hM (𝟙 K) x (𝟙 K)
  rwa [Category.id_comp, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- For an endomorphism $x$ of $K$, the value of `homBaseChangeEquiv` on $1 \otimes x$ is
`homBaseChangeUnit` composed after $x_B$. -/
theorem homBaseChangeEquiv_one_tmul_eq_map_comp (x : K ⟶ K) :
    letI := f.toAlgebra
    homBaseChangeEquiv f hf L comparison K K hK hKp (1 ⊗ₜ x) =
      L.map x ≫ homBaseChangeUnit f hf L comparison hK hKp := by
  let := f.toAlgebra
  have h := homBaseChangeEquiv_naturality f hf L comparison hK hKp hK hKp x (𝟙 K) (𝟙 K)
  rwa [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id] at h

/-- The endomorphism `homBaseChangeUnit` is an automorphism. -/
instance instIsIsoHomBaseChangeUnit : IsIso (homBaseChangeUnit f hf L comparison hK hKp) := by
  let := f.toAlgebra
  have key (z : B ⊗[A] (K ⟶ K)) : ∃ g, homBaseChangeEquiv f hf L comparison K K hK hKp z =
      homBaseChangeUnit f hf L comparison hK hKp ≫ g ∧
        homBaseChangeEquiv f hf L comparison K K hK hKp z =
        g ≫ homBaseChangeUnit f hf L comparison hK hKp := by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz =>
      obtain ⟨g, h₁, h₂⟩ := hy
      obtain ⟨g', h₁', h₂'⟩ := hz
      exact ⟨g + g', by rw [map_add, h₁, h₁', Preadditive.comp_add],
        by rw [map_add, h₂, h₂', Preadditive.add_comp]⟩
    | tmul b x =>
      have hb : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      refine ⟨b • L.map x, ?_, ?_⟩
      · rw [hb, map_smul, homBaseChangeEquiv_one_tmul f hf L comparison hK hKp hKp,
          Linear.comp_smul]
      · rw [hb, map_smul, homBaseChangeEquiv_one_tmul_eq_map_comp f hf L comparison hK hKp,
          Linear.smul_comp]
  obtain ⟨g, h₁, h₂⟩ := key ((homBaseChangeEquiv f hf L comparison K K hK hKp).symm (𝟙 _))
  rw [LinearEquiv.apply_symm_apply] at h₁ h₂
  exact ⟨g, h₁.symm, h₂.symm⟩

/-- For $A \to B$ flat, $K$ pseudo-coherent and bounded below and $M$ bounded below, the isomorphism
$B \otimes_A \operatorname{Hom}(K, M) \cong \operatorname{Hom}(K_B, M_B)$ of [Stacks, Tag 0A6A]
(`homBaseChangeEquiv`), composed with the inverse of the automorphism `homBaseChangeUnit` of $K_B$.
It sends $1 \otimes x$ to $x_B$ (`homExtendEquiv_one_tmul`). -/
def homExtendEquiv :
    letI := f.toAlgebra
    B ⊗[A] (K ⟶ M) ≃ₗ[B] (L.obj K ⟶ L.obj M) :=
  letI := f.toAlgebra
  homBaseChangeEquiv f hf L comparison K M hK hM ≪≫ₗ
    Linear.homCongr B (asIso (homBaseChangeUnit f hf L comparison hK hKp)) (Iso.refl _)

/-- The isomorphism `homExtendEquiv` sends $1 \otimes x$ to $x_B$. -/
theorem homExtendEquiv_one_tmul (x : K ⟶ M) :
    letI := f.toAlgebra
    homExtendEquiv f hf L comparison hK hM hKp (1 ⊗ₜ x) = L.map x := by
  let := f.toAlgebra
  refine (Linear.homCongr_apply B (asIso (homBaseChangeUnit f hf L comparison hK hKp))
    (Iso.refl (L.obj M)) _).trans ?_
  refine (congrArg (fun y ↦ ((asIso (homBaseChangeUnit f hf L comparison hK hKp)).inv ≫ y) ≫
    (Iso.refl (L.obj M)).hom) (homBaseChangeEquiv_one_tmul f hf L comparison hK hM hKp x)).trans ?_
  simp

end Value

end BaseChange

section Total

open CochainComplex.DerivedExtensionScalars
variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
  {K M : DerivedCategory (ModuleCat.{u} A)}
  (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
  (hM : (DerivedCategory.TStructure.t).plus M)
  (hKp : (DerivedCategory.TStructure.t).plus K)

/-- The comparison of AxiomMath's derived extension of scalars with extension of scalars, in the
form of the statements above. -/
def totalComparison : DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} f).functor ⟶
    (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q := (totalDerivedExtensionScalars.{u, u, u} f).comparison

/-- AxiomMath's derived extension of scalars is a left derived functor. -/
instance instIsLeftDerivedFunctorTotalComparison :
    (totalDerivedExtensionScalars.{u, u, u} f).functor.IsLeftDerivedFunctor (totalComparison f)
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) :=
  (totalDerivedExtensionScalars.{u, u, u} f).isLeftDerived

/-- The isomorphism `homExtendEquiv` for AxiomMath's derived extension of scalars. -/
def totalHomExtendEquiv :
    letI := f.toAlgebra
    B ⊗[A] (K ⟶ M) ≃ₗ[B] ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, u} f).functor.obj M) :=
  homExtendEquiv f hf _ (totalComparison f) hK hM hKp

/-- The isomorphism `totalHomExtendEquiv` sends $1 \otimes x$ to $x_B$. -/
theorem totalHomExtendEquiv_one_tmul (x : K ⟶ M) :
    letI := f.toAlgebra
    totalHomExtendEquiv f hf hK hM hKp (1 ⊗ₜ x) =
      (totalDerivedExtensionScalars.{u, u, u} f).functor.map x :=
  homExtendEquiv_one_tmul f hf _ (totalComparison f) hK hM hKp x

end Total

section Ext

open CochainComplex.DerivedExtensionScalars CategoryTheory.Abelian
variable {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] (f : A →+* B) (hf : f.Flat)
  {M N : ModuleCat.{u} A} [Module.Finite A M] {M' N' : ModuleCat.{u} B}
  (e : (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
    ((DerivedCategory.singleFunctor _ 0).obj M) ≅ (DerivedCategory.singleFunctor _ 0).obj M')
  (e' : (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
    ((DerivedCategory.singleFunctor _ 0).obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj N')
  (n : ℕ)

/-- Let $M_B \cong M'$ and $N_B \cong N'$ be isomorphisms for modules $M$, $N$ over $A$ and $M'$,
$N'$ over $B$ in degree zero.  This is the morphism $M' \to N'[n]$ which corresponds to the
extension of scalars of a morphism $x \colon M \to N[n]$. -/
def baseChangeShiftedHom (x : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N)⟦(n : ℤ)⟧) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M' ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj N')⟦(n : ℤ)⟧ :=
  e.inv ≫ (totalDerivedExtensionScalars.{u, u, u} f).functor.map x ≫
    ((totalDerivedExtensionScalars.{u, u, u} f).functor.commShiftIso (n : ℤ)).hom.app _ ≫
      e'.hom⟦(n : ℤ)⟧'

/-- For $A \to B$ flat with $A$ Noetherian, $M$ finite and $M_B \cong M'$, $N_B \cong N'$, the
isomorphism $B \otimes_A \operatorname{Hom}(M, N[n]) \cong \operatorname{Hom}(M', N'[n])$ of flat
base change. -/
def homShiftBaseChangeEquiv :
    letI := f.toAlgebra
    B ⊗[A] ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N)⟦(n : ℤ)⟧) ≃ₗ[B]
    ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj M' ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj N')⟦(n : ℤ)⟧) :=
  totalHomExtendEquiv f hf (Dualizing.isPseudoCoherent_singleFunctor_obj M)
      ((DerivedCategory.TStructure.t).plus.le_shift (n : ℤ) _ ⟨0, inferInstance⟩)
        ⟨0, inferInstance⟩ ≪≫ₗ
    Linear.homCongr B e
      (((totalDerivedExtensionScalars.{u, u, u} f).functor.commShiftIso (n : ℤ)).app _ ≪≫
        (shiftFunctor _ (n : ℤ)).mapIso e')

/-- The value of `homShiftBaseChangeEquiv` on $1 \otimes x$. -/
theorem homShiftBaseChangeEquiv_compMkOne (x) :
    letI := f.toAlgebra
    (homShiftBaseChangeEquiv f hf e e' n).compMkOne x = baseChangeShiftedHom f e e' n x := by
  let := f.toAlgebra
  refine (Linear.homCongr_apply B e
      (((totalDerivedExtensionScalars.{u, u, u} f).functor.commShiftIso (n : ℤ)).app _ ≪≫
        (shiftFunctor _ (n : ℤ)).mapIso e') _).trans ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  exact congrArg (fun y ↦ e.inv ≫ y ≫ _) (totalHomExtendEquiv_one_tmul f hf _ _ _ x)

/-- For $A \to B$ flat with $A$ Noetherian, a finite $A$-module $M$, an $A$-module $N$ and
$B$-modules $M' \cong M_B$ and $N' \cong N_B$, the isomorphism of $B$-modules $B \otimes_A
\operatorname{Ext}^n_A(M, N) \cong \operatorname{Ext}^n_B(M', N')$. -/
def extBaseChangeEquiv :
    letI := f.toAlgebra
    B ⊗[A] Ext M N n ≃ₗ[B] Ext M' N' n :=
  letI := f.toAlgebra
  LinearEquiv.baseChange A B _ _ (Ext.homLinearEquiv (R := A)) ≪≫ₗ
    (homShiftBaseChangeEquiv f hf e e' n ≪≫ₗ (Ext.homLinearEquiv (R := B)).symm)

/-- The base change $\operatorname{Ext}^n_A(M, N) \to \operatorname{Ext}^n_B(M', N')$ of a class:
the image of $1 \otimes \xi$ under `extBaseChangeEquiv`. -/
def extBaseChange : Ext M N n →+ Ext M' N' n :=
  letI := f.toAlgebra
  (extBaseChangeEquiv f hf e e' n).compMkOne

/-- The morphism of the base change of a class is the extension of scalars of its morphism. -/
theorem extBaseChange_hom (ξ : Ext M N n) :
    (extBaseChange f hf e e' n ξ).hom = baseChangeShiftedHom f e e' n ξ.hom := by
  let := f.toAlgebra
  exact ((Ext.homLinearEquiv (R := B)).apply_symm_apply _).trans
    (homShiftBaseChangeEquiv_compMkOne f hf e e' n ξ.hom)

/-- The base change of classes is semilinear. -/
theorem extBaseChange_smul (a : A) (ξ : Ext M N n) :
    extBaseChange f hf e e' n (a • ξ) = f a • extBaseChange f hf e e' n ξ := by
  let := f.toAlgebra
  rw [extBaseChange, LinearEquiv.compMkOne_smul, RingHom.algebraMap_toAlgebra]

/-- Let $B = A_t$, and let a ring $R$ act on $\operatorname{Ext}^n_A(M, N)$ and
$\operatorname{Ext}^n_B(M', N')$ such that $t$ acts as $s^m$ for some $s \in R$ which is invertible
on the second one.  Then the base change of classes is the localization at $s$. -/
theorem isLocalizedModule_extBaseChange {R : Type*} [CommRing R] [Module R (Ext M N n)]
    [Module R (Ext M' N' n)] (t : A) (ht : letI := f.toAlgebra; IsLocalization.Away t B) (s : R)
    (m : ℕ) (h₁ : ∀ ξ : Ext M N n, t • ξ = s ^ m • ξ) (h₂ : ∀ ξ : Ext M' N' n, f t • ξ = s ^ m • ξ)
    (hs : IsUnit (algebraMap R (Module.End R (Ext M' N' n)) s)) (l : Ext M N n →ₗ[R] Ext M' N' n)
    (hl : ∀ ξ, l ξ = extBaseChange f hf e e' n ξ) : IsLocalizedModule (Submonoid.powers s) l := by
  let := f.toAlgebra
  refine IsLocalizedModule.powers_of_tensorProduct_linearEquiv t s m
    (extBaseChangeEquiv f hf e e' n) h₁ (fun ξ ↦ ?_) hs l fun ξ ↦ ?_
  · rw [RingHom.algebraMap_toAlgebra, h₂]
  · rw [hl, extBaseChange]

end Ext

end DCAG.DerivedHom.BaseChangeIso

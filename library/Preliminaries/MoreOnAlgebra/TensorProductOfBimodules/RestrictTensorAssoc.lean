/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.RestrictScalarsLaxTensorProjectionLeft
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorChange
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.TensorOver

/-!
# Associativity of tensor products of complexes of bimodules

Let `a : A → C₁`, `j : B → C₁` and `a' : B → C₂`, `j' : C → C₂` be homomorphisms of commutative
rings, and let `D` be the pushout of `j` and `a'`, with `i₁ : C₁ → D` and `i₂ : C₂ → D`.  Let `a'' :
A → E`, `j'' : C → E` and `e : E → D` be compatible with them.  For complexes `P` of `C₁`-modules,
`Q` of `C₂`-modules and `M` of `C`-modules there is an isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C
M` of complexes of `A`-modules, natural in the three complexes, where `P ⊗_B Q` is the complex `(D
⊗_{C₁} P) ⊗_D (D ⊗_{C₂} Q)` of `E`-modules.

For algebras `A`, `B`, `C` over a ring `k` and `C₁ = A ⊗_k B`, `C₂ = B ⊗_k C`, `D = A ⊗_k B ⊗_k C`,
`E = A ⊗_k C`, this is the associativity of the tensor product of bimodules.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorAssocIso`: the isomorphism.

## Main results

* `CochainComplex.ExtendScalars.associator_hom_f_ιTensorObj`: the associator of the total tensor
  product on elements.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.KFlatBifunctor

section Left

variable {C D : Type u} [CommRing C] [CommRing D] (h : C →+* D)

/-- For a complex `K` of `C`-modules and a complex `L` of `D`-modules, the isomorphism
`K ⊗_C L ≅ (D ⊗_C K) ⊗_D L` of complexes of `C`-modules: AxiomMath's `leftProjectionMap` (Stacks
06Y6). -/
def leftProjectionIso (K : CochainComplex (ModuleCat.{u} C) ℤ)
    (L : CochainComplex (ModuleCat.{u} D) ℤ) :
    totalComplex (curriedTensor (ModuleCat.{u} C)) K (((ModuleCat.restrictScalars.{u, u, u}
        h).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ≅
      ((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (totalComplex (curriedTensor (ModuleCat.{u} D)) ((mapCochainComplex h).obj K) L) :=
  (asIso (leftProjectionMap h K L) :)

/-- The isomorphism `K ⊗_C L ≅ (D ⊗_C K) ⊗_D L` sends `x ⊗ y` to `(1 ⊗ x) ⊗ y`. -/
lemma leftProjectionIso_hom_f_mk (K : CochainComplex (ModuleCat.{u} C) ℤ)
    (L : CochainComplex (ModuleCat.{u} D) ℤ) (p q n : ℤ) (hn : p + q = n) (x : K.X p)
    (y : (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L).X q) :
    (leftProjectionIso h K L).hom.f n (HomologicalComplex.ιTensorObj K
        (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
          p q n hn (x ⊗ₜ[C] y)) =
      HomologicalComplex.ιTensorObj ((mapCochainComplex h).obj K) L p q n hn
        (ExtendScalars.mk h 1 x ⊗ₜ[D] (show L.X q from y)) :=
  (congrArg (fun r ↦ r (x ⊗ₜ[C] y)) (ιTensorObj_leftProjectionMap_f h K L p q n hn)).trans
    (congrArg (HomologicalComplex.ιTensorObj ((mapCochainComplex h).obj K) L p q n hn)
      (leftProjectionModuleMap_tmul h (K.X p) (L.X q) x y))

end Left

section Assoc

variable {D : Type u} [CommRing D]

private lemma iso_inv_f_hom_f_apply {K L : CochainComplex (ModuleCat.{u} D) ℤ} (φ : K ≅ L) (n : ℤ)
    (x : K.X n) : φ.inv.f n (φ.hom.f n x) = x :=
  congrArg (fun u ↦ u x) (HomologicalComplex.congr_hom φ.hom_inv_id n)

/-- The associator of the total tensor product sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`. -/
lemma associator_hom_f_ιTensorObj (K L N : CochainComplex (ModuleCat.{u} D) ℤ) (p q r s t n : ℤ)
    (hs : p + q = s) (ht : q + r = t) (hn : s + r = n) (hn' : p + t = n) (x : K.X p) (y : L.X q)
    (z : N.X r) :
    (α_ K L N).hom.f n (HomologicalComplex.ιTensorObj (K ⊗ L) N s r n hn
        (HomologicalComplex.ιTensorObj K L p q s hs (x ⊗ₜ[D] y) ⊗ₜ[D] z)) =
      HomologicalComplex.ιTensorObj K (L ⊗ N) p t n hn'
        (x ⊗ₜ[D] HomologicalComplex.ιTensorObj L N q r t ht (y ⊗ₜ[D] z)) := by
  subst hs ht
  exact congrArg (fun u ↦ u ((x ⊗ₜ[D] y) ⊗ₜ[D] z)) (ιTensorObj_associator_hom K L N p q r n hn)

variable {A B C C₁ C₂ E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing C₁]
  [CommRing C₂] [CommRing E] {a : A →+* C₁} {j : B →+* C₁} {a' : B →+* C₂} {j' : C →+* C₂}
  {i₁ : C₁ →+* D} {i₂ : C₂ →+* D} {a'' : A →+* E} {j'' : C →+* E} {e : E →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a') (CommRingCat.ofHom j) (CommRingCat.ofHom i₂)
    (CommRingCat.ofHom i₁)) (ha : i₁.comp a = e.comp a'') (hj : e.comp j'' = i₂.comp j')
  (P : CochainComplex (ModuleCat.{u} C₁) ℤ) (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)
  (M : CochainComplex (ModuleCat.{u} C) ℤ)

/-- The first half of `restrictTensorAssocIso`: the complex `P ⊗_B (Q ⊗_C M)` is the complex of
`A`-modules underlying `((D ⊗ P) ⊗_D (D ⊗ Q)) ⊗_D (D ⊗_C M)`. -/
def restrictTensorAssocSourceIso :
    restrictTensor a j P (restrictTensor a' j' Q M) ≅
      ((ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.restrictScalars.{u, u, u} i₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((mapCochainComplex i₁).obj P ⊗ (mapCochainComplex i₂).obj Q) ⊗
            (mapCochainComplex (i₂.comp j')).obj M)) :=
  ((ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
    (((totalBifunctor (curriedTensor (ModuleCat.{u} C₁))).obj P).mapIso
        (extendRestrictTensorIso hsq rfl Q M) ≪≫
      leftProjectionIso i₁ P _ ≪≫
      ((ModuleCat.restrictScalars.{u, u, u} i₁).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (α_ _ _ _).symm)

/-- The second half of `restrictTensorAssocIso`: for a complex `W` of `D`-modules, the complex
`W ⊗_C M` is the complex of `A`-modules underlying `W ⊗_D (D ⊗_C M)`.  It is applied to
`W = (D ⊗ P) ⊗_D (D ⊗ Q)`. -/
def restrictTensorAssocTargetIso (W : CochainComplex (ModuleCat.{u} D) ℤ) :
    restrictTensor a'' j'' (((ModuleCat.restrictScalars.{u, u, u} e).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj W) M ≅
      ((ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.restrictScalars.{u, u, u} i₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (W ⊗ (mapCochainComplex (i₂.comp j')).obj M)) :=
  ((ModuleCat.restrictScalars.{u, u, u} a'').mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (projectionIso e W ((mapCochainComplex j'').obj M) ≪≫
        ((ModuleCat.restrictScalars.{u, u, u} e).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj W).mapIso
            ((NatIso.mapHomologicalComplex (extendScalarsComp' hj) (ComplexShape.up ℤ)).app M))) ≪≫
    (NatIso.mapHomologicalComplex
        (RingTheory.TorIndependence.restrictSquareIso.{u, u, u, u, u} a'' a e i₁ ha.symm)
        (ComplexShape.up ℤ)).app _

/-- **Associativity.** The isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` of complexes of
`A`-modules, for complexes `P` of `C₁`-modules, `Q` of `C₂`-modules and `M` of `C`-modules. -/
def restrictTensorAssocIso :
    restrictTensor a j P (restrictTensor a' j' Q M) ≅
      restrictTensor a'' j'' (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q) M :=
  restrictTensorAssocSourceIso hsq P Q M ≪≫ (restrictTensorAssocTargetIso ha hj M _).symm

/-- The first half of the associativity isomorphism sends `x ⊗ (y ⊗ m)` to
`((1 ⊗ x) ⊗ (1 ⊗ y)) ⊗ (1 ⊗ m)`. -/
lemma restrictTensorAssocSourceIso_hom_f_mk (p q r s t n : ℤ) (hs : p + q = s) (ht : q + r = t)
    (hn : p + t = n) (hn' : s + r = n) (x : P.X p) (y : Q.X q) (m : M.X r) :
    (restrictTensorAssocSourceIso (a := a) (j' := j') hsq P Q M).hom.f n (restrictTensorMk a j P
        (restrictTensor a' j' Q M) p t n hn x (restrictTensorMk a' j' Q M q r t ht y m)) =
      HomologicalComplex.ιTensorObj ((mapCochainComplex i₁).obj P ⊗ (mapCochainComplex i₂).obj Q)
        ((mapCochainComplex (i₂.comp j')).obj M) s r n hn'
          (HomologicalComplex.ιTensorObj ((mapCochainComplex i₁).obj P)
            ((mapCochainComplex i₂).obj Q) p q s hs
              (ExtendScalars.mk i₁ 1 x ⊗ₜ[D] ExtendScalars.mk i₂ 1 y) ⊗ₜ[D]
                ExtendScalars.mk (i₂.comp j') 1 m) := by
  let P' := (mapCochainComplex i₁).obj P
  let Q' := (mapCochainComplex i₂).obj Q
  let M' := (mapCochainComplex (i₂.comp j')).obj M
  let φ := (extendRestrictTensorIso (j := j') hsq rfl Q M).hom
  let z : (Q' ⊗ M').X t := HomologicalComplex.ιTensorObj Q' M' q r t ht
    (ExtendScalars.mk i₂ 1 y ⊗ₜ[D] ExtendScalars.mk (i₂.comp j') 1 m)
  have h₁ := congrArg (fun u ↦ u (x ⊗ₜ[C₁] ExtendScalars.mk j 1 (restrictTensorMk a' j' Q M q r t ht
    y m))) (ιTensorObj_comp_map_right_f P φ p t n hn)
  have h₂ : φ.f t (ExtendScalars.mk j 1 (restrictTensorMk a' j' Q M q r t ht y m)) = z :=
    extendRestrictTensorIso_hom_f_mk hsq rfl Q M q r t ht y m
  have h₃ := leftProjectionIso_hom_f_mk i₁ P (Q' ⊗ M') p t n hn x z
  have h₄ := associator_hom_f_ιTensorObj P' Q' M' p q r s t n hs ht hn' hn (ExtendScalars.mk i₁ 1 x)
    (ExtendScalars.mk i₂ 1 y) (ExtendScalars.mk (i₂.comp j') 1 m)
  have h₅ := h₁.trans (congrArg (fun u ↦
    HomologicalComplex.ιTensorObj P (((ModuleCat.restrictScalars
    i₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj (Q' ⊗ M')) p t n hn (x ⊗ₜ[C₁] u)) h₂)
  have h₆ := (congrArg ((leftProjectionIso i₁ P (Q' ⊗ M')).hom.f n) h₅).trans h₃
  exact (congrArg ((α_ P' Q' M').inv.f n) (h₆.trans h₄.symm)).trans
    (iso_inv_f_hom_f_apply (α_ P' Q' M') n _)

/-- The second half of the associativity isomorphism sends `w ⊗ m` to `w ⊗ (1 ⊗ m)`. -/
lemma restrictTensorAssocTargetIso_hom_f_mk (W : CochainComplex (ModuleCat.{u} D) ℤ) (s r n : ℤ)
    (hn : s + r = n) (w : (((ModuleCat.restrictScalars.{u, u, u} e).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj W).X s) (m : M.X r) :
    (restrictTensorAssocTargetIso ha hj M W).hom.f n (restrictTensorMk a'' j'' _ M s r n hn w m) =
      HomologicalComplex.ιTensorObj W ((mapCochainComplex (i₂.comp j')).obj M) s r n hn
        ((show W.X s from w) ⊗ₜ[D] ExtendScalars.mk (i₂.comp j') 1 m) := by
  let L := (mapCochainComplex j'').obj M
  let L' := (mapCochainComplex (i₂.comp j')).obj M
  let c := ((NatIso.mapHomologicalComplex (extendScalarsComp' hj) (ComplexShape.up ℤ)).app M).hom
  have h₁ := projectionIso_hom_f_mk e W L s r n hn w (ExtendScalars.mk j'' 1 m)
  have h₂ : HomologicalComplex.ιTensorObj W ((mapCochainComplex e).obj L) s r n hn ≫
      (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj W).map c).f n =
        (W.X s ◁ c.f r) ≫ HomologicalComplex.ιTensorObj W L' s r n hn :=
    ιTensorObj_comp_map_right_f W c s r n hn
  have h₃ := congrArg (fun t ↦ t ((show W.X s from w) ⊗ₜ[D]
    ExtendScalars.mk e 1 (ExtendScalars.mk j'' 1 m))) h₂
  have h₄ := congrArg (fun l ↦ HomologicalComplex.ιTensorObj W L' s r n hn
    ((show W.X s from w) ⊗ₜ[D] l)) (extendScalarsComp'_hom_app_mk_one hj (M.X r) m)
  exact (congrArg (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj W).map c |>.f n)
    h₁).trans (h₃.trans h₄)

/-- **Associativity on elements.** The isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` sends
`x ⊗ (y ⊗ m)` to `(x ⊗ y) ⊗ m`. -/
lemma restrictTensorAssocIso_hom_f_mk (p q r s t n : ℤ) (hs : p + q = s) (ht : q + r = t)
    (hn : p + t = n) (hn' : s + r = n) (x : P.X p) (y : Q.X q) (m : M.X r) :
    (restrictTensorAssocIso hsq ha hj P Q M).hom.f n (restrictTensorMk a j P
        (restrictTensor a' j' Q M) p t n hn x (restrictTensorMk a' j' Q M q r t ht y m)) =
      restrictTensorMk a'' j'' (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q) M s r n hn'
        (restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q p q s hs
          (ExtendScalars.mk i₁ 1 x) y)
          m := by
  let W := (mapCochainComplex i₁).obj P ⊗ (mapCochainComplex i₂).obj Q
  let B := restrictTensorAssocTargetIso (j' := j') ha hj M W
  have h₁ := restrictTensorAssocSourceIso_hom_f_mk (a := a) (j' := j') hsq P Q M
    p q r s t n hs ht hn hn' x y m
  have h₂ := restrictTensorAssocTargetIso_hom_f_mk (j' := j') ha hj M W s r n hn'
    (restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q p q s hs (ExtendScalars.mk i₁ 1 x) y) m
  exact (congrArg (B.inv.f n) (h₁.trans h₂.symm)).trans
    (iso_inv_f_hom_f_apply B n _)

/-! ### Naturality -/

section Naturality

variable {P Q M}

/-- Two morphisms of complexes out of `P ⊗_B (Q ⊗_C M)` are equal if they agree on the elements
`x ⊗ (y ⊗ m)`. -/
lemma restrictTensor_restrictTensor_hom_ext {N : CochainComplex (ModuleCat.{u} A) ℤ}
    {u v : restrictTensor a j P (restrictTensor a' j' Q M) ⟶ N}
    (huv : ∀ (p q r : ℤ) (x : P.X p) (y : Q.X q) (m : M.X r),
      u.f (p + (q + r)) (restrictTensorMk a j P (restrictTensor a' j' Q M) p (q + r) _ rfl x
          (restrictTensorMk a' j' Q M q r _ rfl y m)) =
        v.f (p + (q + r)) (restrictTensorMk a j P (restrictTensor a' j' Q M) p (q + r) _ rfl x
          (restrictTensorMk a' j' Q M q r _ rfl y m))) : u = v := by
  refine restrictTensor_hom_ext fun p t n hn x τ ↦ ?_
  subst hn
  refine DFunLike.congr_fun (restrictTensor_addHom_ext (a := a') (j := j')
    (r := (u.f (p + t)).hom.toAddMonoidHom.comp (restrictTensorMkRight a j P _ p t _ rfl x))
    (s := (v.f (p + t)).hom.toAddMonoidHom.comp (restrictTensorMkRight a j P _ p t _ rfl x))
    fun q r hqr y m ↦ ?_) τ
  subst hqr
  exact huv p q r x y m

/-- The associativity isomorphism is natural in `P`. -/
lemma restrictTensorAssocIso_hom_naturality_left {P' : CochainComplex (ModuleCat.{u} C₁) ℤ}
    (f : P ⟶ P') :
    restrictTensorMap a j f (restrictTensor a' j' Q M) ≫
        (restrictTensorAssocIso hsq ha hj P' Q M).hom =
      (restrictTensorAssocIso hsq ha hj P Q M).hom ≫
        restrictTensorMap a'' j'' (restrictTensorMap e i₂ ((mapCochainComplex i₁).map f) Q) M := by
  refine restrictTensor_restrictTensor_hom_ext fun p q r x y m ↦ ?_
  have h₁ := restrictTensorMap_f_mk a j f (restrictTensor a' j' Q M) p (q + r) _ rfl x
    (restrictTensorMk a' j' Q M q r _ rfl y m)
  have h₂ := restrictTensorAssocIso_hom_f_mk hsq ha hj P' Q M p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) (f.f p x) y m
  have h₃ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q M p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) x y m
  have h₄ := restrictTensorMap_f_mk e i₂ ((mapCochainComplex i₁).map f) Q p q _ rfl
    (ExtendScalars.mk i₁ 1 x) y
  have h₅ := restrictTensorMap_f_mk a'' j''
    (restrictTensorMap e i₂ ((mapCochainComplex i₁).map f) Q) M (p + q) r _ (add_assoc p q r)
      (restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q p q _ rfl
        (ExtendScalars.mk i₁ 1 x) y) m
  have h₆ : ((mapCochainComplex i₁).map f).f p (ExtendScalars.mk i₁ 1 x) =
      ExtendScalars.mk i₁ 1 (f.f p x) := ExtendScalars.map_mk i₁ (f.f p) 1 x
  rw [h₆] at h₄
  exact ((congrArg ((restrictTensorAssocIso hsq ha hj P' Q M).hom.f _) h₁).trans h₂).trans
    ((congrArg ((restrictTensorMap a'' j'' _ M).f _) h₃).trans (h₅.trans
      (congrArg (fun z ↦ restrictTensorMk a'' j'' _ M (p + q) r _ (add_assoc p q r) z m) h₄))).symm

/-- The associativity isomorphism is natural in `Q`. -/
lemma restrictTensorAssocIso_hom_naturality_middle {Q' : CochainComplex (ModuleCat.{u} C₂) ℤ}
    (g : Q ⟶ Q') :
    ((restrictTensorBifunctor a j).obj P).map (restrictTensorMap a' j' g M) ≫
        (restrictTensorAssocIso hsq ha hj P Q' M).hom =
      (restrictTensorAssocIso hsq ha hj P Q M).hom ≫ restrictTensorMap a'' j''
        (((restrictTensorBifunctor e i₂).obj ((mapCochainComplex i₁).obj P)).map g) M := by
  refine restrictTensor_restrictTensor_hom_ext fun p q r x y m ↦ ?_
  have h₀ := restrictTensorMap_f_mk a' j' g M q r _ rfl y m
  have h₁ := restrictTensorBifunctor_obj_map_f_mk a j P (restrictTensorMap a' j' g M) p (q + r) _
    rfl x (restrictTensorMk a' j' Q M q r _ rfl y m)
  rw [h₀] at h₁
  have h₂ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q' M p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) x (g.f q y) m
  have h₃ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q M p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) x y m
  have h₄ := restrictTensorBifunctor_obj_map_f_mk e i₂ ((mapCochainComplex i₁).obj P) g p q _ rfl
    (ExtendScalars.mk i₁ 1 x) y
  have h₅ := restrictTensorMap_f_mk a'' j''
    (((restrictTensorBifunctor e i₂).obj ((mapCochainComplex i₁).obj P)).map g) M (p + q) r _
      (add_assoc p q r) (restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q p q _ rfl
        (ExtendScalars.mk i₁ 1 x) y) m
  exact ((congrArg ((restrictTensorAssocIso hsq ha hj P Q' M).hom.f _) h₁).trans h₂).trans
    ((congrArg ((restrictTensorMap a'' j'' _ M).f _) h₃).trans (h₅.trans
      (congrArg (fun z ↦ restrictTensorMk a'' j'' _ M (p + q) r _ (add_assoc p q r) z m) h₄))).symm

/-- The associativity isomorphism is natural in `M`. -/
lemma restrictTensorAssocIso_hom_naturality_right {M' : CochainComplex (ModuleCat.{u} C) ℤ}
    (g : M ⟶ M') :
    ((restrictTensorBifunctor a j).obj P).map (((restrictTensorBifunctor a' j').obj Q).map g) ≫
        (restrictTensorAssocIso hsq ha hj P Q M').hom =
      (restrictTensorAssocIso hsq ha hj P Q M).hom ≫ ((restrictTensorBifunctor a'' j'').obj
        (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q)).map g := by
  refine restrictTensor_restrictTensor_hom_ext fun p q r x y m ↦ ?_
  have h₀ := restrictTensorBifunctor_obj_map_f_mk a' j' Q g q r _ rfl y m
  have h₁ := restrictTensorBifunctor_obj_map_f_mk a j P (((restrictTensorBifunctor a' j').obj Q).map
    g) p (q + r) _ rfl x (restrictTensorMk a' j' Q M q r _ rfl y m)
  rw [h₀] at h₁
  have h₂ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q M' p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) x y (g.f r m)
  have h₃ := restrictTensorAssocIso_hom_f_mk hsq ha hj P Q M p q r _ _ _ rfl rfl rfl
    (add_assoc p q r) x y m
  have h₄ := restrictTensorBifunctor_obj_map_f_mk a'' j''
    (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q) g (p + q) r _ (add_assoc p q r)
      (restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q p q _ rfl
        (ExtendScalars.mk i₁ 1 x) y) m
  exact ((congrArg ((restrictTensorAssocIso hsq ha hj P Q M').hom.f _) h₁).trans h₂).trans
    ((congrArg ((((restrictTensorBifunctor a'' j'').obj _).map g).f _) h₃).trans h₄).symm

end Naturality

end Assoc

end CochainComplex.ExtendScalars

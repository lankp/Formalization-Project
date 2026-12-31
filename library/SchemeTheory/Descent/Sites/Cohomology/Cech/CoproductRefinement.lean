/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/CoproductRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Preliminaries.CohomologyOnSites.Cech.ComplexMapOfARefinement

/-!
# The refinement of a family of morphisms by its coproduct

A family `U_i ⟶ T` with a coproduct is a refinement of the single morphism `∐ U_i ⟶ T`. In a
finitary extensive category, for a finite family and a presheaf that preserves finite products, the
two have the same Čech complex.

## Main definitions

* `DCAG.CechSite.coproductRefinement`: the refinement of a family by the morphism from its
  coproduct.

## Main results

* `DCAG.CechSite.isIso_cechComplexMap_of_preservesFiniteProducts`: the map of Čech complexes is an
  isomorphism.

## References

* [Stacks Project, Tag 03FI](https://stacks.math.columbia.edu/tag/03FI)
* [Stacks Project, Tag 03F4](https://stacks.math.columbia.edu/tag/03F4)
-/

@[expose] public section

universe w v v' u u'

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits

/-- A family of morphisms `U_i ⟶ T` with a coproduct is a refinement of the family with the single
morphism `∐ U_i ⟶ T`. -/
@[stacks 03FI "part (2)"]
noncomputable def coproductRefinement {C : Type u} [Category.{v} C]
    {T : C} (E : PreZeroHypercover.{w} T) [HasCoproduct E.X] :
    E.HomOver (PreZeroHypercover.singleton (Sigma.desc E.f)) (𝟙 T) where
  s₀ _ := PUnit.unit
  h₀ i := Sigma.ι E.X i
  w₀ i := by
    simp only [PreZeroHypercover.singleton_f, Category.comp_id]
    exact Sigma.ι_comp_desc E.f i

section CechComparison

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- The projection of a product over `Fin (n + 1)` to the product of its last `n` factors. -/
private noncomputable abbrev productTailProjection {n : ℕ} (X : Fin (n + 1) → C) :
    ∏ᶜ X ⟶ ∏ᶜ (fun a : Fin n ↦ X a.succ) :=
  Pi.lift (fun a ↦ Pi.π X a.succ)

/-- A product over `Fin (n + 1)` is the fibre product over the terminal object of its first factor
and the product of the others. -/
private noncomputable def isLimitSplitProduct {n : ℕ} (X : Fin (n + 1) → C) :
    IsLimit (PullbackCone.mk (Pi.π X 0) (productTailProjection X)
      (show Pi.π X 0 ≫ terminal.from _ = productTailProjection X ≫ terminal.from _ from
        Subsingleton.elim _ _)) := by
  refine PullbackCone.IsLimit.mk _ (fun s ↦ Pi.lift (Fin.cases s.fst
    (fun a ↦ s.snd ≫ Pi.π _ a))) ?_ ?_ ?_
  · intro s
    simp
  · intro s
    apply Pi.hom_ext
    intro a
    simp [productTailProjection]
  · intro s m h₁ h₂
    apply Pi.hom_ext
    intro a
    induction a using Fin.cases with
    | zero => simpa using h₁
    | succ a =>
      simpa [productTailProjection] using congrArg (fun k ↦ k ≫ Pi.π _ a) h₂

/-- The power `V^n` of the vertex `V` of a cofan, as a cofan of the products of `n` members. -/
private noncomputable abbrev powerCofan {I : Type w} {X : I → C} (c : Cofan X) (n : ℕ) :
    Cofan (fun i : Fin n → I ↦ ∏ᶜ (fun a ↦ X (i a))) :=
  Cofan.mk (∏ᶜ (fun _ : Fin n ↦ c.pt))
    (fun i ↦ Limits.Pi.map (f := fun a ↦ X (i a)) (g := fun _ ↦ c.pt) (fun a ↦ c.inj (i a)))

/-- The cofan `powerCofan c 0` is a coproduct. -/
private theorem nonempty_isColimit_powerCofan_zero {I : Type w} {X : I → C} (c : Cofan X) :
    Nonempty (IsColimit (powerCofan c 0)) := by
  let e (i : Fin 0 → I) : (∏ᶜ (fun a ↦ X (i a))) ≅ ∏ᶜ (fun _ : Fin 0 ↦ c.pt) :=
    { hom := Limits.Pi.map (f := fun a ↦ X (i a)) (g := fun _ ↦ c.pt) (fun a ↦ c.inj (i a))
      inv := Pi.lift (fun a ↦ Fin.elim0 a)
      hom_inv_id := Pi.hom_ext _ _ fun a ↦ a.elim0
      inv_hom_id := Pi.hom_ext _ _ fun a ↦ a.elim0 }
  refine ⟨Cofan.IsColimit.mk _ (fun s ↦ (e default).inv ≫ s.inj default) ?_ ?_⟩
  · intro s i
    obtain rfl : i = default := Subsingleton.elim _ _
    change (e default).hom ≫ (e default).inv ≫ s.inj default = _
    simp
  · intro s m hm
    have h := hm default
    change (e default).hom ≫ m = s.inj default at h
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using
      congrArg (fun k ↦ (e default).inv ≫ k) h

-- At `implicit` transparency the reindexing below must send `0` to the first index and `a.succ` to
-- the `a`-th of the others, and `Fin.cases` is a plain definition.
attribute [local implicit_reducible] Fin.cases Fin.induction Fin.induction.go in
/-- If `powerCofan c n` is a coproduct, then so is `powerCofan c (n + 1)`. -/
private theorem nonempty_isColimit_powerCofan_succ [FinitaryPreExtensive C]
    {I : Type w} [Finite I] {X : I → C} (c : Cofan X) (hc : IsColimit c) (n : ℕ)
    (hn : IsColimit (powerCofan c n)) : Nonempty (IsColimit (powerCofan c (n + 1))) := by
  let e : I × (Fin n → I) ≃ (Fin (n + 1) → I) :=
    { toFun p := Fin.cases p.1 p.2
      invFun i := (i 0, fun a ↦ i a.succ)
      left_inv p := rfl
      right_inv i := by
        funext a
        induction a using Fin.cases <;> rfl }
  apply ((Cofan.isColimitEquivOfEquiv e (powerCofan c (n + 1))).symm).nonempty_congr.mp
  refine IsUniversalColimit.nonempty_isColimit_prod_of_pullbackCone
    (FinitaryPreExtensive.isUniversal_finiteCoproducts hc)
    (FinitaryPreExtensive.isUniversal_finiteCoproducts hn)
    (fun i ↦ terminal.from (X i)) (fun i : Fin n → I ↦ terminal.from (∏ᶜ (fun a ↦ X (i a))))
    (terminal.from c.pt) (terminal.from (powerCofan c n).pt)
    (fun i j ↦ (PullbackCone.mk (Pi.π (fun a ↦ X (e (i, j) a)) 0)
      (productTailProjection (fun a ↦ X (e (i, j) a))) (Subsingleton.elim _ _)))
    (fun i j ↦ isLimitSplitProduct (fun a ↦ X (e (i, j) a)))
    (PullbackCone.mk (Pi.π (fun _ : Fin (n + 1) ↦ c.pt) 0)
      (productTailProjection (fun _ : Fin (n + 1) ↦ c.pt)) (Subsingleton.elim _ _))
    (isLimitSplitProduct (fun _ : Fin (n + 1) ↦ c.pt)) (Iso.refl _)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _) ?_ ?_
  · intro i j
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (Limits.Pi.map_π (fun a ↦ c.inj (e (i, j) a)) 0)
  · intro i j
    apply Pi.hom_ext
    intro a
    dsimp [powerCofan, Cofan.inj, PullbackCone.snd, PullbackCone.mk, productTailProjection]
    simp only [Category.id_comp, Category.assoc, Pi.map_π, Pi.lift_comp_π]
    exact (Pi.lift_comp_π_assoc (f := fun b : Fin n ↦ X (j b))
      (fun b ↦ Pi.π (fun b ↦ X (e (i, j) b)) b.succ) a (c.inj (j a))).symm

/-- In a finitary pre-extensive category, the `n`-fold power of a finite coproduct is the
coproduct, indexed by `n`-tuples of indices, of the corresponding products of the summands. -/
private theorem nonempty_isColimit_powerCofan [FinitaryPreExtensive C]
    {I : Type w} [Finite I] {X : I → C} (c : Cofan X) (hc : IsColimit c) (n : ℕ) :
    Nonempty (IsColimit (powerCofan c n)) := by
  induction n with
  | zero => exact nonempty_isColimit_powerCofan_zero c
  | succ n ih => exact nonempty_isColimit_powerCofan_succ c hc n ih.some

/-- The cofan in `Over T` of the members of the family `E`, with vertex `∐ U_i ⟶ T`. -/
private noncomputable def coproductOverCofan {T : C} (E : PreZeroHypercover.{w} T)
    [HasCoproduct E.X] : Cofan (fun i ↦ Over.mk (E.f i)) :=
  Cofan.mk (Over.mk (Sigma.desc E.f)) (fun i ↦ Over.homMk (Sigma.ι E.X i) (Sigma.ι_comp_desc E.f i))

attribute [local implicit_reducible] coproductOverCofan

/-- The coproduct of the members of `E` is also their coproduct in `Over T`. -/
private noncomputable def isColimitCoproductOverCofan {T : C} (E : PreZeroHypercover.{w} T)
    [HasCoproduct E.X] : IsColimit (coproductOverCofan E) :=
  isColimitOfReflects (Over.forget T)
    ((isColimitMapCoconeCofanMkEquiv (Over.forget T) _ _).symm (coproductIsCoproduct E.X))

/-- For `coproductRefinement` the map of iterated fibre products is the product of the inclusions
into the coproduct. -/
private theorem cechProductMap_coproduct {T : C} (E : PreZeroHypercover.{w} T)
    [HasCoproduct E.X] (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    cechProductMap E (PreZeroHypercover.singleton.{w} (Sigma.desc E.f))
      (coproductRefinement E) n i =
    (Limits.Pi.map (f := fun a ↦ Over.mk (E.f (i a)))
      (g := fun _ : Fin (n + 1) ↦ Over.mk (Sigma.desc E.f))
      (fun a ↦ (coproductOverCofan E).inj (i a))).left := by
  let Q := ∏ᶜ (fun a ↦ Over.mk (E.f (i a)))
  let e : Over.mk (Q.hom ≫ 𝟙 T) ≅ Q := Over.isoMk (Iso.refl Q.left)
  let m : Over.mk (Q.hom ≫ 𝟙 T) ⟶
      ∏ᶜ (fun _ : Fin (n + 1) ↦ Over.mk (Sigma.desc E.f)) :=
    Pi.lift (fun a ↦ Over.homMk
      ((Pi.π (fun b ↦ Over.mk (E.f (i b))) a).left ≫ Sigma.ι E.X (i a)) (by
        change ((Pi.π (fun b ↦ Over.mk (E.f (i b))) a).left ≫
          Sigma.ι E.X (i a)) ≫ Sigma.desc E.f = Q.hom ≫ 𝟙 T
        rw [Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
        exact Over.w (Pi.π (fun b ↦ Over.mk (E.f (i b))) a)))
  change m.left = _
  have hm : e.inv ≫ m = Limits.Pi.map (fun a ↦ (coproductOverCofan E).inj (i a)) := by
    apply Pi.hom_ext
    intro a
    dsimp [m]
    simp only [Category.assoc, Pi.lift_comp_π]
    apply Over.OverMorphism.ext
    simp [e, coproductOverCofan, Cofan.inj]
  simpa [Over.comp_left, e] using congrArg (fun f ↦ f.left) hm

/-- A presheaf that preserves finite products sends the `n + 1`-st power of `∐ U_i ⟶ T` over `T` to
the product of its values at the fibre products of the members of `E`. -/
private theorem isIso_lift_powerCofan [FinitaryExtensive C]
    {T : C} (E : PreZeroHypercover.{w} T) [Finite E.I₀] {A : Type u'} [Category.{v'} A]
    [HasProducts.{w} A] (F : Cᵒᵖ ⥤ A) [PreservesFiniteProducts F] (n : ℕ) :
    IsIso (Pi.lift (fun i : Fin (n + 1) → E.I₀ ↦ ((Over.forget T).op ⋙ F).map
      ((powerCofan (coproductOverCofan E) (n + 1)).inj i).op)) := by
  let : FinitaryExtensive (Over T) :=
    finitaryExtensive_of_preserves_and_reflects (Over.forget T)
  have : PreservesFiniteCoproducts (Over.forget T) := ⟨fun _ ↦ inferInstance⟩
  have : PreservesFiniteProducts (Over.forget T).op := preservesFiniteProducts_op _
  let hc := (nonempty_isColimit_powerCofan _ (isColimitCoproductOverCofan E) (n + 1)).some
  exact (Fan.nonempty_isLimit_iff_isIso_piLift _).mp
    ⟨isLimitFanMkObjOfIsLimit _ _ _ (Cofan.IsColimit.op hc)⟩

-- At `implicit` transparency the objects of the Čech complex must unfold to products.
attribute [local implicit_reducible]
  CategoryTheory.Limits.FormalCoproduct.evalOp
  CategoryTheory.Limits.FormalCoproduct.cosimplicialObjectFunctor
  CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor
  AlgebraicTopology.alternatingCofaceMapComplex
  AlgebraicTopology.AlternatingCofaceMapComplex.obj
  CategoryTheory.PreZeroHypercover.singleton in
/-- In a finitary extensive category, for a finite family of morphisms to `T` and a presheaf that
preserves finite products, the Čech complex of the family is that of the single morphism from its
coproduct. -/
theorem isIso_cechComplexMap_of_preservesFiniteProducts [FinitaryExtensive C]
    {T : C} (E : PreZeroHypercover.{w} T) [Finite E.I₀]
    {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A]
    (F : Cᵒᵖ ⥤ A) [PreservesFiniteProducts F] :
    IsIso (cechComplexMap E
      (PreZeroHypercover.singleton.{w} (Sigma.desc E.f)) (coproductRefinement E) F) := by
  have : ∀ n, IsIso ((cechComplexMap E
      (PreZeroHypercover.singleton.{w} (Sigma.desc E.f)) (coproductRefinement E) F).f n) := by
    intro n
    let c := coproductOverCofan E
    let G := (Over.forget T).op ⋙ F
    let m := Pi.lift (fun i : Fin (n + 1) → E.I₀ ↦ G.map ((powerCofan c (n + 1)).inj i).op)
    have hm : IsIso m := isIso_lift_powerCofan E F n
    have heq : (cechComplexMap E
        (PreZeroHypercover.singleton.{w} (Sigma.desc E.f)) (coproductRefinement E) F).f n =
        Pi.π (fun j : Fin (n + 1) → PUnit.{w + 1} ↦
          F.obj (Opposite.op ((∏ᶜ (fun a ↦ Over.mk
            ((PreZeroHypercover.singleton.{w} (Sigma.desc E.f)).f (j a)))).left)))
          default ≫ m := by
      apply Pi.hom_ext
      intro i
      refine (cechComplexMap_f_Pi_π E
        (PreZeroHypercover.singleton.{w} (Sigma.desc E.f)) (coproductRefinement E) F n i).trans ?_
      dsimp [m, G, c, cechSimplicialObject, cechFormalCoproduct]
      rw [Category.assoc, Pi.lift_comp_π]
      exact congrArg (_ ≫ ·) (congrArg (fun k ↦ F.map k.op) (cechProductMap_coproduct E n i))
    rw [heq]
    have : IsIso (Pi.π (fun j : Fin (n + 1) → PUnit.{w + 1} ↦
        F.obj (Opposite.op ((∏ᶜ (fun a ↦ Over.mk
          ((PreZeroHypercover.singleton.{w} (Sigma.desc E.f)).f (j a)))).left))) default) := by
      rw [← productUniqueIso_hom]
      infer_instance
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

end CechComparison

end DCAG.CechSite

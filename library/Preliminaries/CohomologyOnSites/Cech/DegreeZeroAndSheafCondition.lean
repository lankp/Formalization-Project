/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/DegreeZeroAndSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.Whiskering
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongACoefficientFunctor

/-!
# The Čech complex in degree zero

Let `{U_i ⟶ X}` be a covering and let `F` be a sheaf of abelian groups. A cochain of degree zero of
the Čech complex is a family of sections over the `U_i`, and it is a cocycle if and only if the
sections agree on the `U_i ×_X U_j`. So the cocycles of degree zero are the sections of `F` over
`X`.

## Main definitions

* `DCAG.CechSite.cechAugmentation`: the morphism from `F(X)` to the Čech cochains of degree zero.

## Main results

* `DCAG.CechSite.cechAugmentation_injective` and `DCAG.CechSite.exists_cechAugmentation_eq`: if `F`
  is a sheaf, then the augmentation is injective and its image is the group of cocycles.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public noncomputable section

universe a w v v' u u'

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] {X : C} (E : PreZeroHypercover.{w} X)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]

section General

variable {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A] (F : Cᵒᵖ ⥤ A)

/-- The projection of the Čech cochains of degree `n` to the factor of the indices `i`. -/
def cechComplexπ (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    (cechComplex E F).X n ⟶ F.obj (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left) :=
  Pi.π (fun i : Fin (n + 1) → E.I₀ ↦ F.obj (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left)) i

variable {E F} in
/-- Two morphisms to the Čech cochains of degree `n` that agree in every factor are equal. -/
theorem cechComplex_hom_ext {n : ℕ} {B : A} {f g : B ⟶ (cechComplex E F).X n}
    (h : ∀ i, f ≫ cechComplexπ E F n i = g ≫ cechComplexπ E F n i) : f = g :=
  Pi.hom_ext _ _ h

/-- The differential of the Čech complex is the alternating sum of the restrictions. -/
theorem cechComplex_d_comp_π (n : ℕ) (i : Fin (n + 2) → E.I₀) :
    (cechComplex E F).d n (n + 1) ≫ cechComplexπ E F (n + 1) i =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (cechComplexπ E F n (i ∘ j.succAbove) ≫
        F.map ((cechFormalCoproductMap E j.succAbove).φ i).left.op) := by
  refine (congrArg (· ≫ _) (alternatingCofaceMapComplex_obj_d _ n)).trans ?_
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (Preadditive.zsmul_comp _ _ _).trans (congrArg _ (Pi.lift_comp_π _ i))

variable {F} in
/-- In every factor the morphism of Čech complexes induced by `η` is `η`. -/
theorem cechComplexFunctor_map_f_comp_π {G : Cᵒᵖ ⥤ A} (η : F ⟶ G) (n : ℕ)
    (i : Fin (n + 1) → E.I₀) :
    ((cechComplexFunctor E).map η).f n ≫ cechComplexπ E G n i =
      cechComplexπ E F n i ≫ η.app _ :=
  Pi.map_π (fun i : Fin (n + 1) → E.I₀ ↦ η.app (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left)) i

/-- The morphism from `F(X)` to the Čech cochains of degree zero, given by the restrictions. -/
def cechAugmentation : F.obj (op X) ⟶ (cechComplex E F).X 0 :=
  Pi.lift fun i : Fin 1 → E.I₀ ↦ F.map (∏ᶜ fun k ↦ Over.mk (E.f (i k))).hom.op

/-- The factor of index `i` of the augmentation is the restriction. -/
theorem cechAugmentation_comp_π (i : Fin 1 → E.I₀) :
    cechAugmentation E F ≫ cechComplexπ E F 0 i = F.map (∏ᶜ fun k ↦ Over.mk (E.f (i k))).hom.op :=
  Pi.lift_comp_π _ _

variable {F} in
/-- The augmentation is natural in the presheaf. -/
theorem cechAugmentation_naturality {G : Cᵒᵖ ⥤ A} (η : F ⟶ G) :
    cechAugmentation E F ≫ ((cechComplexFunctor E).map η).f 0 =
      η.app (op X) ≫ cechAugmentation E G :=
  cechComplex_hom_ext fun i ↦ by
    rw [Category.assoc, cechComplexFunctor_map_f_comp_π, ← Category.assoc,
      cechAugmentation_comp_π, Category.assoc, cechAugmentation_comp_π, η.naturality]

/-- The image of the augmentation consists of cocycles. -/
@[reassoc]
theorem cechAugmentation_comp_d : cechAugmentation E F ≫ (cechComplex E F).d 0 1 = 0 :=
  cechComplex_hom_ext fun i ↦ by
    have h (j : Fin 2) : cechAugmentation E F ≫ cechComplexπ E F 0 (i ∘ j.succAbove) ≫
        F.map ((cechFormalCoproductMap E j.succAbove).φ i).left.op =
          F.map (∏ᶜ fun k ↦ Over.mk (E.f (i k))).hom.op := by
      rw [← Category.assoc, cechAugmentation_comp_π, ← F.map_comp, ← op_comp]
      exact congrArg (fun f ↦ F.map f.op) (Over.w ((cechFormalCoproductMap E j.succAbove).φ i))
    rw [Category.assoc, cechComplex_d_comp_π, zero_comp, Fin.sum_univ_two, Preadditive.comp_add,
      Preadditive.comp_zsmul, Preadditive.comp_zsmul, h, h]
    simp

end General

section Sheaf

omit [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))] in
private theorem isSheafFor_forget {J : GrothendieckTopology C}
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{a}} (hF : Presheaf.IsSheaf J F) (hE : E.sieve₀ ∈ J X) :
    (Presieve.ofArrows E.X E.f).IsSheafFor (F ⋙ forget AddCommGrpCat.{a}) :=
  (Presieve.isSheafFor_iff_generate _).2 ((isSheaf_iff_isSheaf_of_type _ _).1
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget AddCommGrpCat.{a}) F hF) _ hE)

/-- The morphism from `U_i` to the fibre product with the one factor `U_i`. -/
private def toSingle (i : E.I₀) : E.X i ⟶ (∏ᶜ fun _ : Fin 1 ↦ Over.mk (E.f i)).left :=
  (Pi.lift fun _ ↦ 𝟙 (Over.mk (E.f i))).left

private theorem toSingle_comp_hom (i : E.I₀) :
    toSingle E i ≫ (∏ᶜ fun _ : Fin 1 ↦ Over.mk (E.f i)).hom = E.f i :=
  Over.w _

private theorem π_comp_toSingle (i : E.I₀) :
    (Pi.π (fun _ : Fin 1 ↦ Over.mk (E.f i)) 0).left ≫ toSingle E i = 𝟙 _ := by
  refine congrArg (·.left) (Pi.hom_ext (Pi.π (fun _ : Fin 1 ↦ Over.mk (E.f i)) 0 ≫
    Pi.lift fun _ ↦ 𝟙 (Over.mk (E.f i))) (𝟙 _) fun k ↦ ?_)
  simp [Fin.fin_one_eq_zero k]

private theorem map_op_map_op_apply (F : Cᵒᵖ ⥤ AddCommGrpCat.{a}) {U V W : C} (f : U ⟶ V)
    (g : V ⟶ W) (x : F.obj (op W)) : F.map f.op (F.map g.op x) = F.map (f ≫ g).op x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]

variable [HasProducts.{w} AddCommGrpCat.{a}] {J : GrothendieckTopology C}
  {F : Cᵒᵖ ⥤ AddCommGrpCat.{a}}

variable {E} in
/-- Two cochains with the same components are equal. -/
theorem cechComplex_ext {n : ℕ} {c c' : (cechComplex E F).X n}
    (h : ∀ i, cechComplexπ E F n i c = cechComplexπ E F n i c') : c = c' := by
  have : PreservesLimit (Discrete.functor fun i : Fin (n + 1) → E.I₀ ↦
      F.obj (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left)) (forget AddCommGrpCat.{a}) :=
    preservesLimit_of_natIso _ AddCommGrpCat.coyonedaObjIsoForget
  exact Concrete.limit_ext _ c c' fun i ↦ h i.as

variable (F) in
/-- Each family of sections over the fibre products is a cochain. -/
theorem exists_cechComplexπ_eq (n : ℕ)
    (x : ∀ i : Fin (n + 1) → E.I₀, F.obj (op (∏ᶜ fun k ↦ Over.mk (E.f (i k))).left)) :
    ∃ c : (cechComplex E F).X n, ∀ i, cechComplexπ E F n i c = x i := by
  let f := fun i ↦ AddCommGrpCat.ofHom (uliftZMultiplesHom _ (x i))
  refine ⟨Pi.lift f (ULift.up 1), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (Pi.lift_comp_π f i) (ULift.up 1)).trans (one_zsmul _)

/-- The sections over the `U_i` that a cochain of degree zero gives. -/
private def familyOf (c : (cechComplex E F).X 0) (i : E.I₀) : F.obj (op (E.X i)) :=
  F.map (toSingle E i).op (cechComplexπ E F 0 (fun _ ↦ i) c)

private theorem cechComplexπ_apply (c : (cechComplex E F).X 0) (i : Fin 1 → E.I₀) :
    cechComplexπ E F 0 i c =
      F.map (Pi.π (fun k ↦ Over.mk (E.f (i k))) 0).left.op (familyOf E c (i 0)) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = fun _ ↦ j := ⟨i 0, funext fun k ↦ congrArg i (Fin.fin_one_eq_zero k)⟩
  rw [familyOf, map_op_map_op_apply, π_comp_toSingle]
  simp

private theorem familyOf_cechAugmentation (u : F.obj (op X)) (i : E.I₀) :
    familyOf E (cechAugmentation E F u) i = F.map (E.f i).op u :=
  (congrArg (F.map (toSingle E i).op) (ConcreteCategory.congr_hom
    (cechAugmentation_comp_π E F fun _ ↦ i) u)).trans
      ((map_op_map_op_apply F _ _ u).trans (by rw [toSingle_comp_hom]))

/-- If `F` is a sheaf, then the augmentation is injective. -/
theorem cechAugmentation_injective (hF : Presheaf.IsSheaf J F) (hE : E.sieve₀ ∈ J X) :
    Function.Injective (cechAugmentation E F) := fun u u' h ↦
  (isSheafFor_forget E hF hE).isSeparatedFor.ext fun _ _ ⟨i⟩ ↦
    (familyOf_cechAugmentation E u i).symm.trans
      ((congrArg (familyOf E · i) h).trans (familyOf_cechAugmentation E u' i))

/-- The components of a cocycle agree on the fibre products `U_i ×_X U_j`. -/
private theorem familyOf_compatible {c : (cechComplex E F).X 0}
    (hc : (cechComplex E F).d 0 1 c = 0) (i : Fin 2 → E.I₀) :
    F.map (Pi.π (fun k ↦ Over.mk (E.f (i k))) 1).left.op (familyOf E c (i 1)) =
      F.map (Pi.π (fun k ↦ Over.mk (E.f (i k))) 0).left.op (familyOf E c (i 0)) := by
  have h (j : Fin 2) : F.map ((cechFormalCoproductMap E j.succAbove).φ i).left.op
      (cechComplexπ E F 0 (i ∘ j.succAbove) c) =
        F.map (Pi.π (fun k ↦ Over.mk (E.f (i k))) (j.succAbove 0)).left.op
          (familyOf E c (i (j.succAbove 0))) := by
    rw [cechComplexπ_apply, map_op_map_op_apply]
    exact congrArg (fun f ↦ F.map f.left.op (familyOf E c (i (j.succAbove 0))))
      (cechFormalCoproductMap_φ_comp_π E j.succAbove i 0)
  have hd : (cechComplex E F).d 0 1 ≫ cechComplexπ E F 1 i =
      cechComplexπ E F 0 (i ∘ Fin.succAbove 0) ≫
          F.map ((cechFormalCoproductMap E (Fin.succAbove 0)).φ i).left.op -
        cechComplexπ E F 0 (i ∘ Fin.succAbove 1) ≫
          F.map ((cechFormalCoproductMap E (Fin.succAbove 1)).φ i).left.op :=
    (cechComplex_d_comp_π E F 0 i).trans (by simp [Fin.sum_univ_two, sub_eq_add_neg])
  have hd := (ConcreteCategory.congr_hom hd c).symm.trans
    ((congrArg (cechComplexπ E F 1 i) hc).trans (map_zero _))
  exact (h 0).symm.trans ((sub_eq_zero.1 hd).trans (h 1))

/-- If `F` is a sheaf, then each cocycle of degree zero is the image of a section over `X`. -/
theorem exists_cechAugmentation_eq (hF : Presheaf.IsSheaf J F) (hE : E.sieve₀ ∈ J X)
    (c : (cechComplex E F).X 0) (hc : (cechComplex E F).d 0 1 c = 0) :
    ∃ u, cechAugmentation E F u = c := by
  obtain ⟨u, hu, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 (isSheafFor_forget E hF hE)
    (familyOf E c) fun i j W f g hfg ↦ by
      let p : ∀ k, Over.mk (f ≫ E.f i) ⟶ Over.mk (E.f ((![i, j] : Fin 2 → E.I₀) k)) :=
        Fin.cons (Over.homMk f) (Fin.cons (Over.homMk g hfg.symm) finZeroElim)
      let v := Pi.lift p
      have hf : v.left ≫ (Pi.π (fun k ↦ Over.mk (E.f ((![i, j] : Fin 2 → E.I₀) k))) 0).left = f :=
        congrArg (·.left) (Pi.lift_comp_π p 0)
      have hg : v.left ≫ (Pi.π (fun k ↦ Over.mk (E.f ((![i, j] : Fin 2 → E.I₀) k))) 1).left = g :=
        congrArg (·.left) (Pi.lift_comp_π p 1)
      have h := congrArg (F.map v.left.op) (familyOf_compatible E hc ![i, j])
      rw [map_op_map_op_apply, map_op_map_op_apply, hf, hg] at h
      exact h.symm
  refine ⟨u, cechComplex_ext fun i ↦ ?_⟩
  refine (ConcreteCategory.congr_hom (cechAugmentation_comp_π E F i) u).trans
    (Eq.trans ?_ (cechComplexπ_apply E c i).symm)
  rw [← hu]
  exact (congrArg (fun f : _ ⟶ X ↦ F.map f.op u)
    (Over.w (Pi.π (fun k ↦ Over.mk (E.f (i k))) 0)).symm).trans
    (map_op_map_op_apply F _ _ u).symm

end Sheaf

end DCAG.CechSite

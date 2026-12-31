/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/LocalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingOnASlice
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism

/-!
# The sections `k ⊗ l` of a total tensor product and the Leibniz rule

Let `(C, O)` be a ringed site and let `K`, `L` be complexes of `O`-modules. Sections `k` of
`K^t` and `l` of `L^r` over an object `W` define a section `k ⊗ l` of `Tot(K ⊗_O L)^(t + r)` over
`W`. It is bilinear and compatible with restriction, and `d(k ⊗ l) = dk ⊗ l + (-1)^t k ⊗ dl`.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorComplexTmulMap`: the morphism of presheaves of modules
  `K^t ⊗ L^r ⟶ Tot(K ⊗_O L)^c`.
* `AlgebraicGeometry.RingedSite.tensorComplexSection`: the section `k ⊗ l`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorComplexSection_restrict`: the restriction of `k ⊗ l`.
* `AlgebraicGeometry.RingedSite.ι_tensorComplex_d`: the differential of `Tot(K ⊗_O L)` on
  `K^t ⊗_O L^r`.
* `AlgebraicGeometry.RingedSite.tensorComplexOverSection_d`: the Leibniz rule.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite DCAG.SheafOfModules.Tensor

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u})

/-- The value of `f + g` at a section is the sum of the values of `f` and `g`. -/
private lemma add_val_app_apply₀
    {A B : SheafOfModules.{u} (ringSheaf X.O)} (f g : A ⟶ B)
    (W : X.Cᵒᵖ) (x : A.val.obj W) :
    (f + g).val.app W x = f.val.app W x + g.val.app W x := by
  with_unfolding_all rfl

/-- The value of `f ≫ g + n • (f' ≫ g')` at a section, for a unit `n` of `ℤ`. -/
private lemma comp_add_units_smul_comp_val_app_apply
    {A B B' D : SheafOfModules.{u} (ringSheaf X.O)} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ B')
    (g' : B' ⟶ D) (n : ℤˣ) (W : X.Cᵒᵖ) (x : A.val.obj W) :
    (f ≫ g + n • (f' ≫ g')).val.app W x =
      g.val.app W (f.val.app W x) + n • g'.val.app W (f'.val.app W x) :=
  (add_val_app_apply₀ X _ _ W x).trans
    (congrArg _ (zsmul_val_app_apply (n : ℤ) (f' ≫ g') W x))

/-- The identity of a complex of `O`-modules acts on sections as the identity. -/
lemma id_f_val_app_apply
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (d : ℤ)
    (W : X.C) (x : (A.X d).val.obj (op W)) :
    (HomologicalComplex.Hom.f (𝟙 A) d).val.app (op W) x = x := rfl

/-- An isomorphism of `O`-modules is bijective on the sections over every object. -/
lemma bijective_val_app_of_iso
    {P Q : SheafOfModules.{u} (ringSheaf X.O)} (φ : P ≅ Q)
    (W : X.Cᵒᵖ) : Function.Bijective (φ.hom.val.app W) := by
  have hiso : IsIso (φ.hom.val.app W) :=
    ((PresheafOfModules.evaluation (ringSheaf X.O).obj W).mapIso
      ((SheafOfModules.forget (ringSheaf X.O)).mapIso φ)).isIso_hom
  exact (ConcreteCategory.isIso_iff_bijective _).1 hiso

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

variable (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-! ### The sections `k ⊗ l` -/

/-- The morphism of presheaves of modules `K^t ⊗ L^r ⟶ Tot(K ⊗_O L)^c` for `t + r = c`: the unit of
sheafification followed by the inclusion of `K^t ⊗_O L^r`. -/
def tensorComplexTmulMap (t r c : ℤ) (htr : t + r = c) :
    (K.X t).val ⊗ (L.X r).val ⟶ ((((tensorComplex X.O).obj K).obj L).X c).val :=
  (sheafificationAdjunction X.O).unit.app ((K.X t).val ⊗ (L.X r).val) ≫
    (HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ) t r c
      (by simpa using htr)).val

variable {K L}

/-- The section `k ⊗ l` of `Tot(K ⊗_O L)^c` over `W`, for sections `k` of `K^t` and `l` of
`L^r` over `W`. -/
def tensorComplexSection (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    ((((tensorComplex X.O).obj K).obj L).X c).val.obj (op W) :=
  (tensorComplexTmulMap X K L t r c htr).app (op W) (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l)

/-- The section `k ⊗ l` of `Tot(K ⊗_O L)^c|_U` over `g : W ⟶ U` is the section `k ⊗ l` of
`Tot(K ⊗_O L)^c` over `W`. -/
lemma tensorComplexOverSection_eq (U : X.C) (t r c : ℤ) (htr : t + r = c) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    tensorComplexOverSection t r c htr g k l = tensorComplexSection X t r c htr k l := rfl

/-- The section `k ⊗ l` is additive in `k`. -/
lemma tensorComplexSection_add_left (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (k k' : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    tensorComplexSection X t r c htr (k + k') l =
      tensorComplexSection X t r c htr k l + tensorComplexSection X t r c htr k' l := by
  have h := TensorProduct.add_tmul (R := (ringSheaf X.O).obj.obj (op W)) k k' l
  exact (congrArg _ h).trans (map_add _ _ _)

/-- The section `k ⊗ l` is additive in `l`. -/
lemma tensorComplexSection_add_right (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (k : (K.X t).val.obj (op W)) (l l' : (L.X r).val.obj (op W)) :
    tensorComplexSection X t r c htr k (l + l') =
      tensorComplexSection X t r c htr k l + tensorComplexSection X t r c htr k l' := by
  have h := TensorProduct.tmul_add (R := (ringSheaf X.O).obj.obj (op W)) k l l'
  exact (congrArg _ h).trans (map_add _ _ _)

/-- One has `(s • k) ⊗ l = s • (k ⊗ l)` for a section `s` of `O`. -/
lemma tensorComplexSection_smul_left (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (s : (ringSheaf X.O).obj.obj (op W)) (k : (K.X t).val.obj (op W))
    (l : (L.X r).val.obj (op W)) :
    tensorComplexSection X t r c htr (s • k) l = s • tensorComplexSection X t r c htr k l := by
  have h := TensorProduct.smul_tmul' (R := (ringSheaf X.O).obj.obj (op W)) s k l
  exact (congrArg _ h.symm).trans (map_smul _ _ _)

/-- One has `k ⊗ (s • l) = s • (k ⊗ l)` for a section `s` of `O`. -/
lemma tensorComplexSection_smul_right (t r c : ℤ) (htr : t + r = c) {W : X.C}
    (s : (ringSheaf X.O).obj.obj (op W)) (k : (K.X t).val.obj (op W))
    (l : (L.X r).val.obj (op W)) :
    tensorComplexSection X t r c htr k (s • l) = s • tensorComplexSection X t r c htr k l := by
  have h := TensorProduct.tmul_smul (R := (ringSheaf X.O).obj.obj (op W)) s k l
  exact (congrArg _ h).trans (map_smul _ _ _)

/-- The restriction of `k ⊗ l` along `h : V ⟶ W` is `k|_V ⊗ l|_V`. -/
lemma tensorComplexSection_restrict (t r c : ℤ) (htr : t + r = c) {W V : X.C} (h : V ⟶ W)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    tensorComplexSection X (K := K) (L := L) (W := V) t r c htr ((K.X t).val.map h.op k)
        ((L.X r).val.map h.op l) =
      ((((tensorComplex X.O).obj K).obj L).X c).val.map h.op
        (tensorComplexSection X t r c htr k l) :=
  (congrArg (fun y ↦ (tensorComplexTmulMap X K L t r c htr).app (op V) y)
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul h.op k l).symm).trans
    (PresheafOfModules.naturality_apply (tensorComplexTmulMap X K L t r c htr) h.op
      (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l))

/-! ### The Leibniz rule -/

variable (K L)

/-- On `K^t ⊗_O L^r` the differential of `Tot(K ⊗_O L)` is `d_K ⊗ 1 + (-1)^t (1 ⊗ d_L)`. -/
lemma ι_tensorComplex_d (t r c : ℤ) (htr : t + r = c) :
    HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ) t r c
          (by simpa using htr) ≫
        (HomologicalComplex.mapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)).d c (c + 1) =
      ((sheafTensor X.O).map (K.d t (t + 1))).app (L.X r) ≫
          HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)
            (t + 1) r (c + 1) (by simp; lia) +
        t.negOnePow • (((sheafTensor X.O).obj (K.X t)).map (L.d r (r + 1)) ≫
          HomologicalComplex.ιMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)
            t (r + 1) (c + 1) (by simp; lia)) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk t (t + 1) rfl) r (c + 1)
      (show ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (t + 1, r) = c + 1 by simp; lia),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ t (ComplexShape.up_mk r (r + 1) rfl) (c + 1)
      (show ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (t, r + 1) = c + 1 by simp; lia)]
  have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (t, r) = 1 := rfl
  have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (t, r) = t.negOnePow := rfl
  rw [hε₁, hε₂, one_smul]

omit [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (ringSheaf.{u, u, u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- The value of `(d_K ⊗ 1) ≫ g + (-1)^t (1 ⊗ d_L) ≫ g'` at the section of `K^t ⊗_O L^r` that `k`
and `l` define. -/
private lemma tensorComplex_d_apply (t r : ℤ) {D : SheafOfModules.{u} (ringSheaf X.O)}
    (g : ((sheafTensor X.O).obj (K.X (t + 1))).obj (L.X r) ⟶ D)
    (g' : ((sheafTensor X.O).obj (K.X t)).obj (L.X (r + 1)) ⟶ D) {W : X.C}
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    (((sheafTensor X.O).map (K.d t (t + 1))).app (L.X r) ≫ g +
        t.negOnePow • (((sheafTensor X.O).obj (K.X t)).map (L.d r (r + 1)) ≫ g')).val.app (op W)
        (((sheafificationAdjunction X.O).unit.app ((K.X t).val ⊗ (L.X r).val)).app (op W)
          (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l)) =
      g.val.app (op W)
          (((sheafificationAdjunction X.O).unit.app ((K.X (t + 1)).val ⊗ (L.X r).val)).app (op W)
            ((K.d t (t + 1)).val.app (op W) k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l)) +
        t.negOnePow • g'.val.app (op W)
          (((sheafificationAdjunction X.O).unit.app ((K.X t).val ⊗ (L.X (r + 1)).val)).app (op W)
            (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] (L.d r (r + 1)).val.app (op W) l)) := by
  have hA := unit_naturality_apply ((K.d t (t + 1)).val ▷ (L.X r).val) (op W)
    (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l)
  have hB := unit_naturality_apply ((K.X t).val ◁ (L.d r (r + 1)).val) (op W)
    (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l)
  exact (comp_add_units_smul_comp_val_app_apply X _ g _ g' _ (op W) _).trans
    (congrArg₂ (· + t.negOnePow • ·) (congrArg (g.val.app (op W)) hA)
      (congrArg (g'.val.app (op W)) hB))

variable {K L}

/-- The Leibniz rule `d(k ⊗ l) = dk ⊗ l + (-1)^t k ⊗ dl` for sections `k` of `K^t` and `l` of `L^r`
over an object of `C/U`. -/
lemma tensorComplexOverSection_d (U : X.C) (t r c c' : ℤ) (htr : t + r = c) (hc : c + 1 = c')
    {W : X.C} (g : W ⟶ U) (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    ((restrictComplex X (((tensorComplex X.O).obj K).obj L) U).d c c').val.app (op (Over.mk g))
        (tensorComplexOverSection t r c htr g k l) =
      tensorComplexOverSection (t + 1) r c' (by lia) g
          ((K.d t (t + 1)).val.app (op W) k) l +
        t.negOnePow • tensorComplexOverSection t (r + 1) c' (by lia) g k
          ((L.d r (r + 1)).val.app (op W) l) := by
  subst hc
  exact (congrArg (fun φ : ((sheafTensor X.O).obj (K.X t)).obj (L.X r) ⟶
      (HomologicalComplex.mapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)).X (c + 1) ↦
        φ.val.app (op W)
          (((sheafificationAdjunction X.O).unit.app ((K.X t).val ⊗ (L.X r).val)).app (op W)
            (k ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] l)))
    (ι_tensorComplex_d X K L t r c htr)).trans
      (tensorComplex_d_apply X K L t r _ _ k l)

end AlgebraicGeometry.RingedSite

end

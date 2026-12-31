/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingOnASlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.CohomologyOnSites.TensorComplex.MorphismsOnASlice
import Preliminaries.Tags.StacksAttribute

/-!
# The curried cochain of a section of an iterated `SheafHom`

Let `X` be a ringed site, let `K`, `L`, `M` be complexes of `O`-modules and let `U` be an object of
the site. A section `α` over `U` of `SheafHom(K, SheafHom(L, M))` of degree `n` gives a cochain
`Tot(K ⊗ L)|_U ⟶ M|_U` of degree `n` with `k ⊗ l ↦ α(k)(l)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.curryRule`: the section `α(k)(l)` of `M`.
* `AlgebraicGeometry.RingedSite.curryCochain`: the cochain with `k ⊗ l ↦ α(k)(l)`.

## Main results

* `AlgebraicGeometry.RingedSite.curryCochain_v_section`: its values on the sections `k ⊗ l`.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

variable (X : RingedSite.{u, u, u}) (U : X.C)
  (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
  (n : ℤ)

/-- The section `α(k)(l)` of `M`, for a section `α` over `U` of `SheafHom(K, SheafHom(L, M))` of
degree `n` and sections `k` of `Kᵗ` and `l` of `Lʳ` over `g : W ⟶ U`. -/
abbrev curryRule
    (α : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U))
    (t r d : ℤ) (hd : r + (t + n) = d) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    (M.X d).val.obj (op W) :=
  applyHomSection X (sheafHomComplex X L M) W (t + n) r d hd
    (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t (t + n)
      rfl α k) l

variable {X U K L M n}
variable (α : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U))

section Rule

variable (t r d : ℤ) (hd : r + (t + n) = d)

/-- The section `α(k)(l)` is additive in `k`. -/
lemma curryRule_add_left {W : X.C} (g : W ⟶ U)
    (k k' : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n α t r d hd g (k + k') l =
      curryRule X U K L M n α t r d hd g k l + curryRule X U K L M n α t r d hd g k' l := by
  rw [curryRule, applyHomSectionOver_add_right, applyHomSection_add_left]

/-- The section `α(k)(l)` is linear in `k`. -/
lemma curryRule_smul_left {W : X.C} (g : W ⟶ U)
    (s : (ringSheaf X.O).obj.obj (op W)) (k : (K.X t).val.obj (op W))
    (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n α t r d hd g (s • k) l =
      s • curryRule X U K L M n α t r d hd g k l := by
  rw [curryRule, applyHomSectionOver_smul_right, applyHomSection_smul_left]

/-- The section `α(k)(l)` is additive in `l`. -/
lemma curryRule_add_right {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l l' : (L.X r).val.obj (op W)) :
    curryRule X U K L M n α t r d hd g k (l + l') =
      curryRule X U K L M n α t r d hd g k l + curryRule X U K L M n α t r d hd g k l' :=
  applyHomSection_add_right X (sheafHomComplex X L M) W (t + n) r d hd _ l l'

/-- The section `α(k)(l)` is linear in `l`. -/
lemma curryRule_smul_right {W : X.C} (g : W ⟶ U)
    (s : (ringSheaf X.O).obj.obj (op W)) (k : (K.X t).val.obj (op W))
    (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n α t r d hd g k (s • l) =
      s • curryRule X U K L M n α t r d hd g k l :=
  applyHomSection_smul_right X (sheafHomComplex X L M) W (t + n) r d hd _ s l

/-- The section `α(k)(l)` is compatible with the restriction of `k` and `l`. -/
lemma curryRule_restrict {W W' : X.C} (g : W ⟶ U) (h : W' ⟶ W)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n α t r d hd (h ≫ g) ((K.X t).val.map h.op k)
        ((L.X r).val.map h.op l) =
      (M.X d).val.map h.op (curryRule X U K L M n α t r d hd g k l) := by
  have hinner :
      applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W' (h ≫ g) n t
          (t + n) rfl α ((K.X t).val.map h.op k) =
        ((sheafHomComplex X L M).obj.X (t + n)).val.map h.op
          (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t
            (t + n) rfl α k) :=
    (applyHomSectionOver_restrict_comp X (sheafHomComplex X K (sheafHomComplex X L M).obj)
        U W W' g h n t (t + n) rfl α ((K.X t).val.map h.op k)).trans
      ((applyHomSectionOver_map X (sheafHomComplex X K (sheafHomComplex X L M).obj) W W' h n t
            (t + n) rfl
            (((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.map g.op α) k).trans
        (congrArg (fun z ↦ ((sheafHomComplex X L M).obj.X (t + n)).val.map h.op z)
          (applyHomSectionOver_restrict X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g
            n t (t + n) rfl α k).symm))
  refine (congrArg (fun z ↦ applyHomSection X (sheafHomComplex X L M) W' (t + n) r d hd z
    ((L.X r).val.map h.op l)) hinner).trans ?_
  exact (applyHomSectionOver_restrict X (sheafHomComplex X L M) W W' h (t + n) r d hd
      (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t (t + n)
        rfl α k) ((L.X r).val.map h.op l)).symm.trans
    (applyHomSectionOver_map X (sheafHomComplex X L M) W W' h (t + n) r d hd
      (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t (t + n)
        rfl α k) l)

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism `(Kᵗ ⊗ Lʳ)|_U ⟶ Mᵈ|_U` from the presheaf tensor product with `k ⊗ l ↦ α(k)(l)`. -/
def curryTensorMap :
    overPresheaf X U ((K.X t).val ⊗ (L.X r).val) ⟶ ((M.X d).over U).val where
  app V := ModuleCat.MonoidalCategory.tensorLift
    (fun k l ↦ curryRule X U K L M n α t r d hd V.unop.hom k l)
    (fun k k' l ↦ curryRule_add_left α t r d hd V.unop.hom k k' l)
    (fun s k l ↦ curryRule_smul_left α t r d hd V.unop.hom s k l)
    (fun k l l' ↦ curryRule_add_right α t r d hd V.unop.hom k l l')
    (fun s k l ↦ curryRule_smul_right α t r d hd V.unop.hom s k l)
  naturality {V V'} f := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro k l
    have hw : V'.unop.hom = f.unop.left ≫ V.unop.hom := (Over.w f.unop).symm
    change curryRule X U K L M n α t r d hd V'.unop.hom
        ((K.X t).val.map f.unop.left.op k) ((L.X r).val.map f.unop.left.op l) =
      (M.X d).val.map f.unop.left.op (curryRule X U K L M n α t r d hd V.unop.hom k l)
    rw [hw]
    exact curryRule_restrict α t r d hd V.unop.hom f.unop.left k l

omit [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The morphism from the presheaf tensor product takes `k ⊗ l` to `α(k)(l)`. -/
lemma curryTensorMap_tmul (V : (Over U)ᵒᵖ)
    (k : (K.X t).val.obj (op V.unop.left)) (l : (L.X r).val.obj (op V.unop.left)) :
    (curryTensorMap α t r d hd).app V
        (k ⊗ₜ[(ringSheaf X.O).obj.obj (op V.unop.left)] l) =
      curryRule X U K L M n α t r d hd V.unop.hom k l := rfl

end Rule

section Cochain

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism `Tot(K ⊗ L)ᶜ|_U ⟶ Mᵈ|_U` with `k ⊗ l ↦ α(k)(l)`. -/
def curryComponent (c d : ℤ) (hcd : c + n = d) :
    (restrictComplex X (((tensorComplex X.O).obj K).obj L) U).X c ⟶
      (restrictComplex X M U).X d :=
  tensorComplexOverMk (fun t r htr ↦ curryTensorMap α t r d (by lia))

/-- The morphism `Tot(K ⊗ L)ᶜ|_U ⟶ Mᵈ|_U` takes `k ⊗ l` to `α(k)(l)`. -/
lemma curryComponent_section (c d : ℤ) (hcd : c + n = d) (t r : ℤ) (htr : t + r = c)
    {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    (curryComponent α c d hcd).val.app (op (Over.mk g))
        (tensorComplexOverSection t r c htr g k l) =
      curryRule X U K L M n α t r d (by lia) g k l :=
  (tensorComplexOverMk_section (fun t r htr ↦ curryTensorMap α t r d (by lia))
      t r htr g k l).trans
    (curryTensorMap_tmul α t r d (by lia) (op (Over.mk g)) k l)

/-- The curried cochain `Tot(K ⊗ L)|_U ⟶ M|_U` of `α`, of degree `n`, with `k ⊗ l ↦ α(k)(l)`. -/
def curryCochain :
    Cochain (restrictComplex X (((tensorComplex X.O).obj K).obj L) U)
      (restrictComplex X M U) n :=
  Cochain.mk fun c e hce ↦ curryComponent α c e hce

/-- The curried cochain of `α` takes `k ⊗ l` to `α(k)(l)`. -/
lemma curryCochain_v_section (c d : ℤ) (hcd : c + n = d) (t r : ℤ) (htr : t + r = c)
    {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    ((curryCochain α).v c d hcd).val.app (op (Over.mk g))
        (tensorComplexOverSection t r c htr g k l) =
      curryRule X U K L M n α t r d (by lia) g k l :=
  curryComponent_section α c d hcd t r htr g k l

end Cochain

end AlgebraicGeometry.RingedSite

end

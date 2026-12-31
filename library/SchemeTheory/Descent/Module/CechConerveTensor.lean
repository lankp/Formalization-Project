/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/CechConerveTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve

/-!
# The shift of the Čech conerve of an algebra map

The Čech conerve of `R → A` is the cosimplicial `R`-algebra `(A/R)_•` with the `(n + 1)`-fold tensor
power of `A` in degree `n`.

## Main definitions

* `DCAG.Descent.cechTensorObj`: the algebra `A ⊗[R] (A/R)_n`.
* `DCAG.Descent.cechShiftIso`: the isomorphism `(A/R)_{n+1} ≅ A ⊗[R] (A/R)_n`.

## Main results

* `DCAG.Descent.cechShiftFwd_naturality`: this isomorphism is natural for the structure maps that
  fix the first index.

## References

* [Stacks Project, Tag 023K](https://stacks.math.columbia.edu/tag/023K)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Arrow
open scoped TensorProduct

universe u v

namespace DCAG.Descent

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- The morphism `R ⟶ A` of commutative `R`-algebras. -/
noncomputable abbrev algebraArrow : Arrow (CommAlgCat.{u} R) :=
  Arrow.mk (CommAlgCat.ofHom (Algebra.ofId R A))

/-- Two morphisms from `R` to a commutative `R`-algebra are equal. -/
lemma algebraArrow_left_hom_ext {Z : CommAlgCat.{u} R} (g₁ g₂ : (algebraArrow R A).left ⟶ Z) :
    g₁ = g₂ :=
  CommAlgCat.hom_ext (Subsingleton.elim (α := (R →ₐ[R] Z)) _ _)

/-- The commutative `R`-algebra `A ⊗[R] (A/R)_n`. -/
noncomputable def cechTensorObj (n : SimplexCategory) : CommAlgCat.{u} R :=
  CommAlgCat.of R (A ⊗[R] ((algebraArrow R A).cechConerve.obj n : Type u))

/-- The morphism `A ⊗[R] g` for a structure map `g` of `(A/R)_•`. -/
noncomputable def cechTensorMap {n m : SimplexCategory} (g : n ⟶ m) :
    cechTensorObj R A n ⟶ cechTensorObj R A m :=
  ConcreteCategory.ofHom
    (Algebra.TensorProduct.map (AlgHom.id R A) ((algebraArrow R A).cechConerve.map g).hom)

/-- The morphism `(A/R)_{n+1} ⟶ A ⊗[R] (A/R)_n` that maps the first factor to `A`. -/
noncomputable def cechShiftFwd (n : ℕ) :
    (algebraArrow R A).cechConerve.obj (.mk (n + 1)) ⟶ cechTensorObj R A (.mk n) :=
  WidePushout.desc (arrows := cechLegs (algebraArrow R A) (.mk (n + 1)))
    (ConcreteCategory.ofHom (Algebra.ofId R _))
    (fun i ↦ i.cases (ConcreteCategory.ofHom Algebra.TensorProduct.includeLeft)
      (fun j ↦ cechι (f := algebraArrow R A) (.mk n) j ≫
        ConcreteCategory.ofHom Algebra.TensorProduct.includeRight))
    (fun _ ↦ algebraArrow_left_hom_ext R A _ _)

/-- The morphism `A ⊗[R] (A/R)_n ⟶ (A/R)_{n+1}`, inverse to `cechShiftFwd`. -/
noncomputable def cechShiftBwd (n : ℕ) :
    cechTensorObj R A (.mk n) ⟶ (algebraArrow R A).cechConerve.obj (.mk (n + 1)) :=
  ConcreteCategory.ofHom (Algebra.TensorProduct.lift
    (cechι (f := algebraArrow R A) (.mk (n + 1)) 0).hom
    ((algebraArrow R A).cechConerve.map (SimplexCategory.δ (0 : Fin (n + 2)))).hom
    (fun _ _ ↦ Commute.all _ _))

/-- The zeroth coface map is `Fin.succ`. -/
lemma delta_zero_toOrderHom (n : ℕ) (j : Fin (n + 1)) :
    (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom j = j.succ := by
  simp [SimplexCategory.δ]

/-- The morphism `cechShiftFwd` on the zeroth coprojection is the inclusion of `A`. -/
@[simp]
lemma cechι_zero_comp_cechShiftFwd (n : ℕ) :
    cechι (f := algebraArrow R A) (.mk (n + 1)) 0 ≫ cechShiftFwd R A n =
      ConcreteCategory.ofHom Algebra.TensorProduct.includeLeft :=
  WidePushout.ι_desc _ _ _ _ 0

/-- The morphism `cechShiftFwd` on the `(j + 1)`-st coprojection is the `j`-th coprojection of
`(A/R)_n`. -/
@[simp]
lemma cechι_succ_comp_cechShiftFwd (n : ℕ) (j : Fin (n + 1)) :
    cechι (f := algebraArrow R A) (.mk (n + 1)) j.succ ≫ cechShiftFwd R A n =
      cechι (f := algebraArrow R A) (.mk n) j ≫
        ConcreteCategory.ofHom Algebra.TensorProduct.includeRight :=
  WidePushout.ι_desc _ _ _ _ j.succ

/-- The morphism `cechShiftBwd` on `A` is the zeroth coprojection. -/
@[simp]
lemma includeLeft_comp_cechShiftBwd (n : ℕ) :
    (ConcreteCategory.ofHom Algebra.TensorProduct.includeLeft :
        CommAlgCat.of R A ⟶ cechTensorObj R A (.mk n)) ≫ cechShiftBwd R A n =
      cechι (f := algebraArrow R A) (.mk (n + 1)) 0 :=
  CommAlgCat.hom_ext
    (Algebra.TensorProduct.lift_comp_includeLeft _ _ (fun _ _ ↦ Commute.all _ _))

/-- The morphism `cechShiftBwd` on `(A/R)_n` is the zeroth coface map. -/
@[simp]
lemma includeRight_comp_cechShiftBwd (n : ℕ) :
    (ConcreteCategory.ofHom Algebra.TensorProduct.includeRight :
        (algebraArrow R A).cechConerve.obj (.mk n) ⟶ cechTensorObj R A (.mk n)) ≫
      cechShiftBwd R A n =
      (algebraArrow R A).cechConerve.map (SimplexCategory.δ (0 : Fin (n + 2))) :=
  CommAlgCat.hom_ext
    (Algebra.TensorProduct.lift_comp_includeRight _ _ (fun _ _ ↦ Commute.all _ _))

/-- The composite of `cechShiftFwd` and `cechShiftBwd` is the identity. -/
lemma cechShiftFwd_cechShiftBwd (n : ℕ) :
    cechShiftFwd R A n ≫ cechShiftBwd R A n = 𝟙 _ := by
  apply cech_hom_ext (f := algebraArrow R A)
  intro i
  rw [← Category.assoc]
  induction i using Fin.cases with
  | zero =>
    rw [cechι_zero_comp_cechShiftFwd, Category.comp_id, includeLeft_comp_cechShiftBwd]
  | succ j =>
    rw [cechι_succ_comp_cechShiftFwd, Category.assoc, includeRight_comp_cechShiftBwd,
      cechι_comp_map, Category.comp_id, delta_zero_toOrderHom]

/-- The zeroth coface map followed by `cechShiftFwd` is the inclusion of `(A/R)_n`. -/
lemma map_delta_zero_comp_cechShiftFwd (n : ℕ) :
    (algebraArrow R A).cechConerve.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
        cechShiftFwd R A n =
      ConcreteCategory.ofHom Algebra.TensorProduct.includeRight := by
  apply cech_hom_ext (f := algebraArrow R A)
  intro j
  rw [← Category.assoc, cechι_comp_map, delta_zero_toOrderHom, cechι_succ_comp_cechShiftFwd]

/-- Two morphisms from `A ⊗[R] (A/R)_n` are equal if they agree on both factors. -/
private theorem cechTensorObj_hom_ext {n : SimplexCategory} {X : CommAlgCat.{u} R}
    {f g : cechTensorObj R A n ⟶ X}
    (hl : (ConcreteCategory.ofHom Algebra.TensorProduct.includeLeft :
        CommAlgCat.of R A ⟶ cechTensorObj R A n) ≫ f = ConcreteCategory.ofHom
          Algebra.TensorProduct.includeLeft ≫ g)
    (hr : (ConcreteCategory.ofHom Algebra.TensorProduct.includeRight :
        (algebraArrow R A).cechConerve.obj n ⟶ cechTensorObj R A n) ≫ f =
      ConcreteCategory.ofHom Algebra.TensorProduct.includeRight ≫ g) :
    f = g :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext (congrArg CommAlgCat.Hom.hom hl)
    (AlgHom.ext fun x ↦ congr($hr x)))

/-- The composite of `cechShiftBwd` and `cechShiftFwd` is the identity. -/
lemma cechShiftBwd_cechShiftFwd (n : ℕ) :
    cechShiftBwd R A n ≫ cechShiftFwd R A n = 𝟙 _ := by
  apply cechTensorObj_hom_ext
  · rw [← Category.assoc, includeLeft_comp_cechShiftBwd, cechι_zero_comp_cechShiftFwd,
      Category.comp_id]
  · rw [← Category.assoc, includeRight_comp_cechShiftBwd, map_delta_zero_comp_cechShiftFwd,
      Category.comp_id]

/-- The isomorphism `(A/R)_{n+1} ≅ A ⊗[R] (A/R)_n`. -/
noncomputable def cechShiftIso (n : ℕ) :
    (algebraArrow R A).cechConerve.obj (.mk (n + 1)) ≅ cechTensorObj R A (.mk n) where
  hom := cechShiftFwd R A n
  inv := cechShiftBwd R A n
  hom_inv_id := cechShiftFwd_cechShiftBwd R A n
  inv_hom_id := cechShiftBwd_cechShiftFwd R A n

/-- The morphism `cechTensorMap` on `(A/R)_n` is the given structure map. -/
@[simp]
lemma includeRight_comp_cechTensorMap {n m : SimplexCategory} (g : n ⟶ m) :
    (ConcreteCategory.ofHom Algebra.TensorProduct.includeRight :
        (algebraArrow R A).cechConerve.obj n ⟶ cechTensorObj R A n) ≫ cechTensorMap R A g =
      (algebraArrow R A).cechConerve.map g ≫
        ConcreteCategory.ofHom Algebra.TensorProduct.includeRight :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight (AlgHom.id R A) _)

/-- The morphism `cechTensorMap` is the identity on `A`. -/
@[simp]
lemma includeLeft_comp_cechTensorMap {n m : SimplexCategory} (g : n ⟶ m) :
    (ConcreteCategory.ofHom Algebra.TensorProduct.includeLeft :
        CommAlgCat.of R A ⟶ cechTensorObj R A n) ≫ cechTensorMap R A g =
      ConcreteCategory.ofHom Algebra.TensorProduct.includeLeft :=
  CommAlgCat.hom_ext
    ((Algebra.TensorProduct.map_comp_includeLeft (AlgHom.id R A) _).trans (AlgHom.comp_id _))

/-- If `h` fixes `0` and is `g` on the other indices, then `cechShiftIso` carries the structure map
of `h` to `A ⊗[R] g`. -/
lemma cechShiftFwd_naturality {n m : ℕ} (g : SimplexCategory.mk n ⟶ .mk m)
    (h : SimplexCategory.mk (n + 1) ⟶ .mk (m + 1)) (h₀ : h.toOrderHom 0 = 0)
    (hs : ∀ j : Fin (n + 1), h.toOrderHom j.succ = (g.toOrderHom j).succ) :
    (algebraArrow R A).cechConerve.map h ≫ cechShiftFwd R A m =
      cechShiftFwd R A n ≫ cechTensorMap R A g := by
  apply cech_hom_ext (f := algebraArrow R A)
  intro i
  rw [← Category.assoc, ← Category.assoc, cechι_comp_map]
  induction i using Fin.cases with
  | zero =>
    rw [h₀, cechι_zero_comp_cechShiftFwd, cechι_zero_comp_cechShiftFwd,
      includeLeft_comp_cechTensorMap]
  | succ j =>
    rw [hs j, cechι_succ_comp_cechShiftFwd, cechι_succ_comp_cechShiftFwd, Category.assoc,
      includeRight_comp_cechTensorMap, ← Category.assoc, cechι_comp_map]

end DCAG.Descent

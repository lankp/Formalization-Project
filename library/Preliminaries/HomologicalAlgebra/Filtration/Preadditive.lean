/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Filtration/Preadditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.Filtration.Basic

/-!
# The additive category of filtered objects

## Main results

* `CategoryTheory.FilteredObject.preadditive`: the filtered objects of a preadditive category form
  a preadditive category.
* `CategoryTheory.FilteredObject.hasZeroObject`,
  `CategoryTheory.FilteredObject.hasFiniteBiproducts`: it has a zero object and finite direct sums
  if the category has.

## References

* [Stacks Project, Tag 0122](https://stacks.math.columbia.edu/tag/0122)
-/

@[expose] public section

namespace CategoryTheory.FilteredObject

open Limits ZeroObject

variable {C : Type*} [Category* C] {I : Type*} [Category* I] {A B : FilteredObject C I}

section ZeroMorphisms

variable [HasZeroMorphisms C]

/-- The zero morphism of filtered objects. -/
instance instZero : Zero (A ⟶ B) :=
  ⟨homMk 0 (fun _ ↦ 0) (fun _ ↦ by simp)⟩

/-- The zero morphism of filtered objects is, on the underlying objects, the zero morphism. -/
@[simp] lemma zero_hom : (0 : A ⟶ B).hom = 0 := rfl

/-- The zero morphism of filtered objects is, on each step, the zero morphism. -/
@[simp] lemma zero_natTrans_app (i : I) : (0 : A ⟶ B).natTrans.app i = 0 := rfl

/-- The category of filtered objects has zero morphisms. -/
instance hasZeroMorphisms : HasZeroMorphisms (FilteredObject C I) where
  comp_zero f Z := hom_ext (by simp)
  zero_comp X {Y Z} g := hom_ext (by simp)

end ZeroMorphisms

section Preadditive

variable [Preadditive C]

/-- The sum of morphisms of filtered objects. -/
noncomputable instance instAdd : Add (A ⟶ B) :=
  ⟨fun f g ↦ homMk (f.hom + g.hom) (fun i ↦ f.natTrans.app i + g.natTrans.app i)
    (fun i ↦ by simp [Preadditive.add_comp, Preadditive.comp_add])⟩

/-- The negative of a morphism of filtered objects. -/
noncomputable instance instNeg : Neg (A ⟶ B) :=
  ⟨fun f ↦ homMk (-f.hom) (fun i ↦ -f.natTrans.app i) (fun i ↦ by simp)⟩

/-- The additive group of morphisms between two filtered objects. -/
noncomputable instance instAddCommGroup : AddCommGroup (A ⟶ B) where
  sub f g := homMk (f.hom - g.hom) (fun i ↦ f.natTrans.app i - g.natTrans.app i)
    (fun i ↦ by simp)
  nsmul n f := homMk (n • f.hom) (fun i ↦ n • f.natTrans.app i)
    (fun i ↦ by simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul])
  zsmul n f := homMk (n • f.hom) (fun i ↦ n • f.natTrans.app i)
    (fun i ↦ by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul])
  add_assoc f g h := hom_ext (add_assoc f.hom g.hom h.hom)
  zero_add f := hom_ext (zero_add f.hom)
  add_zero f := hom_ext (add_zero f.hom)
  neg_add_cancel f := hom_ext (neg_add_cancel f.hom)
  add_comm f g := hom_ext (add_comm f.hom g.hom)
  nsmul_zero f := hom_ext (zero_nsmul f.hom)
  nsmul_succ n f := hom_ext (succ_nsmul f.hom n)
  sub_eq_add_neg f g := hom_ext (sub_eq_add_neg f.hom g.hom)
  zsmul_zero' f := hom_ext (zero_zsmul f.hom)
  zsmul_succ' n f := hom_ext (SubNegMonoid.zsmul_succ' n f.hom)
  zsmul_neg' n f := hom_ext (SubNegMonoid.zsmul_neg' n f.hom)

/-- The category of filtered objects of a preadditive category is preadditive. -/
@[stacks 0122 "(1) `Fil(𝒜)` is preadditive, for any preadditive `𝒜` and any index category",
  stacks 03TA "filtered additive"]
noncomputable instance preadditive : Preadditive (FilteredObject C I) where
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The sum of morphisms of filtered objects is, on the underlying objects, the sum. -/
@[simp] lemma add_hom (f g : A ⟶ B) : (f + g).hom = f.hom + g.hom := rfl

/-- The sum of morphisms of filtered objects is, on each step, the sum. -/
@[simp] lemma add_natTrans_app (f g : A ⟶ B) (i : I) :
    (f + g).natTrans.app i = f.natTrans.app i + g.natTrans.app i := rfl

/-- The negative of a morphism of filtered objects is, on the underlying objects, the negative. -/
@[simp] lemma neg_hom (f : A ⟶ B) : (-f).hom = -f.hom := rfl

/-- The negative of a morphism of filtered objects is, on each step, the negative. -/
@[simp] lemma neg_natTrans_app (f : A ⟶ B) (i : I) : (-f).natTrans.app i = -f.natTrans.app i :=
  rfl

/-- The difference of morphisms of filtered objects is, on the underlying objects, the difference.
-/
@[simp] lemma sub_hom (f g : A ⟶ B) : (f - g).hom = f.hom - g.hom := rfl

/-- The difference of morphisms of filtered objects is, on each step, the difference. -/
@[simp] lemma sub_natTrans_app (f g : A ⟶ B) (i : I) :
    (f - g).natTrans.app i = f.natTrans.app i - g.natTrans.app i := rfl

/-- The multiple by `n : ℕ` of a morphism of filtered objects is, on the underlying objects, the
multiple by `n : ℕ`. -/
@[simp] lemma nsmul_hom (n : ℕ) (f : A ⟶ B) : (n • f).hom = n • f.hom := rfl

/-- The multiple by `n : ℕ` of a morphism of filtered objects is, on each step, the multiple by
`n : ℕ`. -/
@[simp] lemma nsmul_natTrans_app (n : ℕ) (f : A ⟶ B) (i : I) :
    (n • f).natTrans.app i = n • f.natTrans.app i := rfl

/-- The multiple by `n : ℤ` of a morphism of filtered objects is, on the underlying objects, the
multiple by `n : ℤ`. -/
@[simp] lemma zsmul_hom (n : ℤ) (f : A ⟶ B) : (n • f).hom = n • f.hom := rfl

/-- The multiple by `n : ℤ` of a morphism of filtered objects is, on each step, the multiple by
`n : ℤ`. -/
@[simp] lemma zsmul_natTrans_app (n : ℤ) (f : A ⟶ B) (i : I) :
    (n • f).natTrans.app i = n • f.natTrans.app i := rfl

/-- The forgetful functor `Fil(𝒜) ⥤ 𝒜` is additive. -/
instance : (forget (C := C) (I := I)).Additive where
  map_add := rfl

end Preadditive

section Zero

variable [HasZeroObject C]

/-- The zero object with its filtration by zero objects. -/
noncomputable def zero : FilteredObject C I := ⟨0, ⟨(Functor.const I).obj ⊤⟩⟩

/-- The filtered object `zero` is a zero object. -/
lemma isZero_zero : IsZero (zero : FilteredObject C I) :=
  have h := Limits.isZero_zero C
  { unique_to Y := ⟨⟨⟨homMk (h.to_ Y.X) (fun _ ↦ h.to_ _) (fun _ ↦ h.eq_of_src _ _)⟩,
      fun _ ↦ hom_ext (h.eq_of_src _ _)⟩⟩
    unique_from Y := ⟨⟨⟨homMk (h.from_ Y.X) (fun _ ↦ h.from_ _) (fun _ ↦ h.eq_of_tgt _ _)⟩,
      fun _ ↦ hom_ext (h.eq_of_tgt _ _)⟩⟩ }

/-- The category of filtered objects has a zero object. -/
@[stacks 0122 "(2) the zero object, for any `𝒜` with a zero object and any index category"]
noncomputable instance hasZeroObject : HasZeroObject (FilteredObject C I) := ⟨⟨zero, isZero_zero⟩⟩

end Zero

section Biproducts

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The direct sum of filtered objects, with `F^i(A ⊕ B) = F^iA ⊕ F^iB`. -/
@[implicit_reducible]
noncomputable def biprodObj (A B : FilteredObject C I) : FilteredObject C I where
  X := A.X ⊞ B.X
  filtration :=
    ⟨{ obj i := ⟨Over.mk (biprod.map (A.filtration.ι.app i) (B.filtration.ι.app i)),
         inferInstanceAs (Mono (biprod.map _ _))⟩
       map {i j} f := MonoOver.homMk
         (biprod.map (A.filtration.diagram.map f) (B.filtration.diagram.map f))
         (by simp only [MonoOver.arrow, Over.mk_hom]; ext <;> simp)
       map_id _ := Subsingleton.elim _ _
       map_comp _ _ := Subsingleton.elim _ _ }⟩

/-- The object underlying the direct sum is the direct sum. -/
@[simp] lemma biprodObj_X (A B : FilteredObject C I) : (biprodObj A B).X = (A.X ⊞ B.X) := rfl

/-- The inclusion of a step of the direct sum is the direct sum of the inclusions. -/
@[simp] lemma biprodObj_ι_app (A B : FilteredObject C I) (i : I) :
    (biprodObj A B).filtration.ι.app i =
      biprod.map (A.filtration.ι.app i) (B.filtration.ι.app i) := rfl

/-- The bicone of the direct sum of two filtered objects. -/
@[implicit_reducible]
noncomputable def biprodBicone (A B : FilteredObject C I) : BinaryBicone A B where
  pt := biprodObj A B
  fst := homMk biprod.fst (fun _ ↦ biprod.fst) (fun _ ↦ (biprod.map_fst _ _).symm)
  snd := homMk biprod.snd (fun _ ↦ biprod.snd) (fun _ ↦ (biprod.map_snd _ _).symm)
  inl := homMk biprod.inl (fun _ ↦ biprod.inl) (fun _ ↦ biprod.inl_map _ _)
  inr := homMk biprod.inr (fun _ ↦ biprod.inr) (fun _ ↦ biprod.inr_map _ _)
  inl_fst := hom_ext biprod.inl_fst
  inl_snd := hom_ext biprod.inl_snd
  inr_fst := hom_ext biprod.inr_fst
  inr_snd := hom_ext biprod.inr_snd

/-- The object of the bicone is the direct sum. -/
@[simp] lemma biprodBicone_pt (A B : FilteredObject C I) : (biprodBicone A B).pt = biprodObj A B :=
  rfl

/-- The first projection of the bicone is that of the underlying objects. -/
@[simp] lemma biprodBicone_fst_hom (A B : FilteredObject C I) :
    (biprodBicone A B).fst.hom = biprod.fst := rfl

/-- The second projection of the bicone is that of the underlying objects. -/
@[simp] lemma biprodBicone_snd_hom (A B : FilteredObject C I) :
    (biprodBicone A B).snd.hom = biprod.snd := rfl

/-- The first inclusion of the bicone is that of the underlying objects. -/
@[simp] lemma biprodBicone_inl_hom (A B : FilteredObject C I) :
    (biprodBicone A B).inl.hom = biprod.inl := rfl

/-- The second inclusion of the bicone is that of the underlying objects. -/
@[simp] lemma biprodBicone_inr_hom (A B : FilteredObject C I) :
    (biprodBicone A B).inr.hom = biprod.inr := rfl

/-- The object `biprodObj A B` is a biproduct of `A` and `B`. -/
noncomputable def biprodBiconeIsBilimit (A B : FilteredObject C I) :
    (biprodBicone A B).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext biprod.total)

/-- The category of filtered objects has binary direct sums. -/
@[stacks 0122 "(1) direct sums `A ⊕ B` with `F^i(A ⊕ B) = F^iA ⊕ F^iB`, for any index category"]
noncomputable instance hasBinaryBiproducts : HasBinaryBiproducts (FilteredObject C I) :=
  ⟨fun A B ↦ HasBinaryBiproduct.mk ⟨_, biprodBiconeIsBilimit A B⟩⟩

/-- The forgetful functor `Fil(𝒜) ⥤ 𝒜` preserves binary biproducts. -/
instance : PreservesBinaryBiproducts (forget (C := C) (I := I)) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

/-- The category of filtered objects has finite direct sums. -/
@[stacks 0122 "(1) `Fil(𝒜)` is additive: preadditive with finite biproducts",
  stacks 03TA "filtered additive"]
noncomputable instance hasFiniteBiproducts [HasZeroObject C] :
    HasFiniteBiproducts (FilteredObject C I) :=
  have : HasFiniteProducts (FilteredObject C I) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

end Biproducts

end CategoryTheory.FilteredObject

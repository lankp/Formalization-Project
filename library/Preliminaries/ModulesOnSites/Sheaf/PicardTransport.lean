/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PicardTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# Transporting the Picard group along a functor with an object-level tensor comparison

Let `O₁` and `O₂` be sheaves of commutative rings on two sites and let

`F : Mod(O₁) ⥤ Mod(O₂)`

be a functor carrying the structure sheaf to the structure sheaf and the tensor product sheaf of
Tag 01CA to the tensor product sheaf, *on objects only*.  This file shows that such an `F` carries
invertible modules to invertible modules and induces a homomorphism of the Picard groups of
Tag 01CX, `DCAG.SheafOfModules.Picard.PicardGroup`, sending the class of an invertible module to
the class of its image; and that the homomorphism is an isomorphism of abelian groups when `F` is
an equivalence.

## What is and is not needed

The input is *two isomorphisms of objects*, `F(O₁) ≅ O₂` and `F(L ⊗ N) ≅ F L ⊗ F N`, with **no
naturality in `L` and `N` and no monoidal coherence** — no associativity constraint, no unitality,
no pentagon and no triangle.  That this suffices is not an accident of the construction: the
Picard group of Tag 01CX is a group of *isomorphism classes*, and
`DCAG.SheafOfModules.Picard.classOf_eq_classOf_iff` together with
`DCAG.SheafOfModules.Picard.classOf_tensor` pin its addition down completely in terms of the
tensor product sheaf on objects.  A coherence condition is a statement about morphisms between
tensor products, and every such statement is invisible after passing to isomorphism classes.

The contrast is with `DCAG.SheafPicardGroup.map`, which asks for a bundled
`CategoryTheory.Functor.Monoidal` structure — hence for `εIso`, `μIso`, the naturality of `μIso` in
both variables, associativity and both unitalities — and which is moreover stated for
`DCAG.SheafPicardGroup.PicardGroup`, a different carrier from the one Tag 040E
(`DCAG.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup`) produces.  Nothing below needs
a monoidal structure on either category of modules, so neither
`DCAG.SheafOfModules.Strict.monoidalCategory` nor any other choice of tensor product has to be
activated, and the two sites keep independent object and morphism universes.

## Main results

* `DCAG.SheafOfModules.Picard.isInvertible_map_obj`: **`F` carries an invertible module to an
  invertible module.**  Through Tag 0B8K,
  `DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit`, invertibility of `L` is the
  existence of an `N` with `L ⊗ N ≅ O`, and the two input isomorphisms carry such an `N` to `F N`.

## Implementation notes

The two input isomorphisms are explicit arguments rather than fields of a structure, so that a
consumer supplying them is visibly supplying *constructed data* and nothing is carried as an
unproved condition.  `F(O₁) ≅ O₂` is used only for `isInvertible_map_obj`; the additivity of `map`
needs the tensor comparison alone.

`((DCAG.SheafOfModules.Tensor.sheafTensor O).obj L).obj N` and
`(DCAG.SheafOfModules.tensorLeftFunctor O hO L).obj N` are the same sheaf of modules by `rfl`, as
recorded in the implementation notes of
`library/Preliminaries/SheavesOfModules/Ample/AmpleCriteria.lean`, so the statement of Tag 0B8K is
consumed
at the `sheafTensor` spelling with no comparison morphism.

`map` is built with `AddMonoidHom.mk'`, so only additivity has to be proved; the Picard group is a
group, and the zero class therefore needs no separate argument.  Injectivity of `map` for an
equivalence is likewise argued on classes rather than through the kernel: two invertible modules
with the same image class have isomorphic images, hence are isomorphic by full faithfulness, hence
have the same class.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 040C](https://stacks.math.columbia.edu/tag/040C)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory

universe v₁ u₁ v₂ u₂ w

namespace DCAG.SheafOfModules.Picard

open DCAG.SheafOfModules.TensorSheafification (structureRingPresheaf structureSheaf)

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  (O₁ : C₁ᵒᵖ ⥤ CommRingCat.{w}) (hO₁ : Presheaf.IsSheaf J₁ (structureRingPresheaf O₁))
  [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J₁ AddCommGrpCat.{w}]
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  (O₂ : C₂ᵒᵖ ⥤ CommRingCat.{w}) (hO₂ : Presheaf.IsSheaf J₂ (structureRingPresheaf O₂))
  [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J₂ AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (structureSheaf O₁ hO₁) ⥤ SheafOfModules.{w} (structureSheaf O₂ hO₂))

/-- The object-level unit comparison of a functor between categories of sheaves of modules: its
value at the structure sheaf is the structure sheaf. -/
abbrev UnitIso : Type _ :=
  F.obj (SheafOfModules.unit (structureSheaf O₁ hO₁)) ≅
    SheafOfModules.unit (structureSheaf O₂ hO₂)

/-- The object-level tensor comparison of a functor between categories of sheaves of modules: its
value at a tensor product sheaf of Tag 01CA is the tensor product sheaf of the values.  No
naturality in the two arguments is asked for. -/
abbrev TensorIso : Type _ :=
  ∀ L N : SheafOfModules.{w} (structureSheaf O₁ hO₁),
    F.obj (((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O₁, Presheaf.isSheaf_of_isSheaf_comp _ (O₁) (forget₂ CommRingCat RingCat) (hO₁)⟩).obj
      (L)).obj (N)))) ≅
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O₂, Presheaf.isSheaf_of_isSheaf_comp _ (O₂) (forget₂ CommRingCat RingCat) (hO₂)⟩).obj
        ((F.obj L))).obj ((F.obj N))))

/-- The object-level tensor comparison of a functor between categories of sheaves of modules,
asked for **only at the arguments satisfying `P`** — that is, only on the full subcategory of
`Mod(O₁)` that `P` cuts out.  `DCAG.SheafOfModules.Picard.TensorIso` is the case `P = ⊤`. -/
abbrev TensorIsoOn (P : SheafOfModules.{w} (structureSheaf O₁ hO₁) → Prop) : Type _ :=
  ∀ L N : SheafOfModules.{w} (structureSheaf O₁ hO₁), P L → P N →
    (F.obj (((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O₁, Presheaf.isSheaf_of_isSheaf_comp _ (O₁) (forget₂ CommRingCat RingCat) (hO₁)⟩).obj
      (L)).obj (N)))) ≅
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨O₂, Presheaf.isSheaf_of_isSheaf_comp _ (O₂) (forget₂ CommRingCat RingCat) (hO₂)⟩).obj
        ((F.obj L))).obj ((F.obj N)))))

/-! ### Invertibility transports -/

/-- **A functor whose object-level tensor comparison is available only on a full subcategory
containing the invertible modules still carries invertible sheaves of modules to invertible
sheaves of modules.**

Through Tag 0B8K, `DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit`, invertibility
of `L` says that some `N` has `L ⊗_{O₁} N ≅ O₁`; applying `F` and the two comparisons gives
`F L ⊗_{O₂} F N ≅ F(L ⊗_{O₁} N) ≅ F O₁ ≅ O₂`.  The comparison is needed at the single pair
`(L, N)`, and `N` is itself invertible — it is a tensor inverse of `L`, and the braiding of the
tensor product sheaf turns `L ⊗ N ≅ O₁` into `N ⊗ L ≅ O₁` — so `hP` puts both arguments inside
the subcategory.  No naturality and no coherence is used.

This is what a right adjoint supplies: restriction along a morphism of ringed sites is only
*laxly* compatible with the tensor product, and becomes compatible on the quasi-coherent modules,
where it is the inverse of an equivalence.  `P` is then quasi-coherence and `hP` is the statement
that an invertible module is quasi-coherent. -/
theorem isInvertible_map_obj_of_tensorIsoOn
    {P : SheafOfModules.{w} (structureSheaf O₁ hO₁) → Prop}
    (hP : ∀ M : SheafOfModules.{w} (structureSheaf O₁ hO₁), IsInvertible O₁ hO₁ M → P M)
    (hunit : UnitIso O₁ hO₁ O₂ hO₂ F) (hten : TensorIsoOn O₁ hO₁ O₂ hO₂ F P)
    (L : SheafOfModules.{w} (structureSheaf O₁ hO₁)) (hL : IsInvertible O₁ hO₁ L) :
    IsInvertible O₂ hO₂ (F.obj L) := by
  obtain ⟨N, ⟨e⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit L).1 hL
  have hN : IsInvertible O₁ hO₁ N :=
    (isInvertible_iff_exists_tensor_iso_unit N).2
      ⟨L, ⟨tensorSheafBraiding O₁ hO₁ N L ≪≫ e⟩⟩
  refine (isInvertible_iff_exists_tensor_iso_unit (F.obj L)).2 ⟨F.obj N, ⟨?_⟩⟩
  exact (hten L N (hP L hL) (hP N hN)).symm ≪≫ F.mapIso e ≪≫ hunit

/-- **A functor with an object-level tensor comparison and unit comparison carries invertible
sheaves of modules to invertible sheaves of modules.**

Through Tag 0B8K, `DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit`, invertibility
of `L` says that some `N` has `L ⊗_{O₁} N ≅ O₁`; applying `F` and the two comparisons gives
`F L ⊗_{O₂} F N ≅ F(L ⊗_{O₁} N) ≅ F O₁ ≅ O₂`.  No naturality and no coherence is used.

This is `DCAG.SheafOfModules.Picard.isInvertible_map_obj_of_tensorIsoOn` at `P = ⊤`. -/
theorem isInvertible_map_obj (hunit : UnitIso O₁ hO₁ O₂ hO₂ F) (hten : TensorIso O₁ hO₁ O₂ hO₂ F)
    (L : SheafOfModules.{w} (structureSheaf O₁ hO₁)) (hL : IsInvertible O₁ hO₁ L) :
    IsInvertible O₂ hO₂ (F.obj L) :=
  isInvertible_map_obj_of_tensorIsoOn O₁ hO₁ O₂ hO₂ F (P := fun _ => True)
    (fun _ _ => trivial) hunit (fun L N _ _ => hten L N) L hL

end DCAG.SheafOfModules.Picard

end

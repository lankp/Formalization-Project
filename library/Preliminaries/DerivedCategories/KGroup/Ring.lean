/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/KGroup/Ring.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Preliminaries.DerivedCategories.KGroup.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Grothendieck ring of a tensor triangulated category

Let `C` be a pretriangulated category carrying a tensor product `⊗ : C × C → C` which is exact
in each variable. The bilinear map on `K`-groups of [Stacks, Tag 0FCT] then makes `K₀(C)` a
ring, with `[K] · [L] = [K ⊗ L]`; it is commutative with unit `[𝟙_C]` as soon as the tensor
product is associative, commutative and unital. Likewise, an action `C × D → D` on a second
pretriangulated category `D`, exact in each variable, makes `K₀(D)` a module over `K₀(C)`.

## Main definitions

* `CategoryTheory.Pretriangulated.K0.liftBifunctor`: the restriction of a bifunctor to a full
  subcategory closed under it.

## Main results

* `CategoryTheory.Pretriangulated.K0.cls_eq_of_iso`: isomorphic objects have the same class.
* `CategoryTheory.Pretriangulated.K0.cls_eq_add_of_distinguished_of_prop`: classes in `K₀` of a
  triangulated subcategory add along a distinguished triangle of the ambient category whose
  three vertices lie in the subcategory.
* `CategoryTheory.Pretriangulated.K0.liftBifunctor_isTriangulatedRight`,
  `liftBifunctor_isTriangulatedLeft`: a bifunctor exact in one variable stays exact there after
  restriction to a triangulated subcategory.

## Implementation notes

Only *object-level* associativity, commutativity and unit isomorphisms are asked for: no
naturality and no coherence diagram. That is all `K₀` can see, since a class depends on its
object only up to isomorphism (`cls_eq_of_iso`), so requiring a monoidal structure instead
would be requiring strictly more than the conclusion needs. A monoidal category supplies the
data of a `TensorStructure` by taking its associator, braiding and left unitor componentwise,
and a tensor-closed triangulated subcategory of a monoidal pretriangulated category supplies
one by restriction.

The three ring axioms are proved by iterated `hom_ext` rather than by induction on formal sums:
associativity, for instance, is an equality of two homomorphisms `K₀(C) →+ K₀(C)` for each
fixed pair of arguments, and each of those arguments is in turn eliminated by `hom_ext`, so
that only the case of three classes of objects is argued, where the associativity isomorphism
applies. `evalHom` is what lets the outer two eliminations be phrased as equalities of
homomorphisms: it turns an element into a homomorphism out of the group of endomorphisms.

The additive group of the ring is the one `K₀(C)` already has, as `commRing_toAddCommGroup`
records; this is why the construction overrides the additive group of
`CommRing.ofMinimalAxioms` rather than accepting the one that lemma manufactures.

Exactness of the restricted bifunctor is not reproved: the restriction composed with the
inclusion of the subcategory is the inclusion composed with the original functor, and
`CategoryTheory.Functor.isTriangulated_iff_comp_right` transports exactness across that
identification, the inclusion of a triangulated subcategory being exact and conservative
enough to detect it. The shift-commutation data is transported the same way, by
`CategoryTheory.Functor.CommShift.ofComp`.

## Relation to the Grothendieck ring of a scheme

For a scheme `X`, [Stacks, Tag 0FDK] asserts that `K₀(X) = K₀(D_perf(O_X))` is a commutative
ring under the derived tensor product, and that `K'₀(X)` is a module over it. Those two
conclusions are `TensorStructure.commRing` and `TensorAction.module` here, with the input the
source actually appeals to — Tag 0FCT together with the isomorphisms `K ⊗ L ≅ L ⊗ K` and
`(K ⊗ L) ⊗ M ≅ K ⊗ (L ⊗ M)` — made explicit, and `TensorStructure.restrict` is the passage
from the ambient derived category to its perfect objects.

No declaration below carries the `0FDK` tag. Discharging the hypotheses of
`TensorStructure.restrict` for the perfect objects of `D(O_X)` needs the derived tensor
product of two perfect objects to be perfect, and that is available only over a ring
(`DCAG.Perfect.isPerfect_derivedTensorProduct`, Tag 0GM0), not for sheaves of modules
on a ringed space. Until it is, the statements below are about an arbitrary tensor
triangulated category and say nothing about `D_perf(O_X)` in particular, so tagging them
would overstate what is proved.

## References

* [Stacks, Tag 0FCT](https://stacks.math.columbia.edu/tag/0FCT)
* [Stacks, Tag 0FDK](https://stacks.math.columbia.edu/tag/0FDK)
-/

section

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.Pretriangulated.K0

universe v u v' u'

/-! ### Classes of isomorphic objects -/

section Classes

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The relation imposed by a distinguished triangle, in additive form: for a distinguished
triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` one has `[Y] = [X] + [Z]` in `K₀(C)`. -/
@[sga "6 0 3.1" "partial"]
theorem cls_eq_add_of_distinguished {T : Triangle C} (hT : T ∈ distTriang C) :
    cls T.obj₂ = cls T.obj₁ + cls T.obj₃ := by
  have h := cls_rel T hT
  rwa [sub_sub, sub_eq_zero] at h

/-- A zero object has class zero in `K₀(C)`, by the contractible triangle on it. -/
@[simp] theorem cls_zero : cls (0 : C) = 0 :=
  left_eq_add.mp (cls_eq_add_of_distinguished (contractible_distinguished (0 : C)))

/-- Isomorphic objects have the same class in `K₀(C)`: an isomorphism `e : Y ≅ Z` extends to a
distinguished triangle `Y ⟶ Z ⟶ 0`, which imposes `[Z] = [Y] + [0]`. -/
theorem cls_eq_of_iso {Y Z : C} (e : Y ≅ Z) : cls Y = cls Z := by
  have h := cls_eq_add_of_distinguished (T := Triangle.mk e.hom (0 : Z ⟶ 0) 0)
    ((Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance))
  simpa using h.symm

end Classes

/-! ### Tensor structures on a triangulated subcategory -/

section Subcategory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The restriction of a bifunctor `C ⥤ C ⥤ C` to a full subcategory closed under it. -/
noncomputable def liftBifunctor (P : ObjectProperty C) (F : C ⥤ C ⥤ C)
    (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z)) :
    P.FullSubcategory ⥤ P.FullSubcategory ⥤ P.FullSubcategory where
  obj Y := P.lift (P.ι ⋙ F.obj Y.obj) fun Z => hF Y.obj Z.obj Y.property Z.property
  map f :=
    { app := fun Z => P.homMk ((F.map f.hom).app Z.obj)
      naturality := fun Z W g => P.ι.map_injective (by simp) }
  map_id Y := by ext Z; simp
  map_comp f g := by ext Z; simp

/-- Restricting a bifunctor commutes with the inclusion of the subcategory, in the left
variable. -/
noncomputable def liftBifunctorFlipObjCompιIso (P : ObjectProperty C) (F : C ⥤ C ⥤ C)
    (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z)) (Z : P.FullSubcategory) :
    (liftBifunctor P F hF).flip.obj Z ⋙ P.ι ≅ P.ι ⋙ F.flip.obj Z.obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp [liftBifunctor]

/-- A functor `G` on a triangulated subcategory is exact for the shift-commutation transported
along an isomorphism `G ⋙ ι ≅ ι ⋙ F'` with an exact functor `F'`. -/
private theorem isTriangulated_ofComp_ι (P : ObjectProperty C) [P.IsTriangulated]
    (G : P.FullSubcategory ⥤ P.FullSubcategory) (F' : C ⥤ C) [F'.CommShift ℤ]
    [F'.IsTriangulated] (e : G ⋙ P.ι ≅ P.ι ⋙ F') :
    letI := Functor.CommShift.ofComp e ℤ
    G.IsTriangulated := by
  let := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact (Functor.isTriangulated_iff_comp_right e).2 inferInstance

variable (P : ObjectProperty C) [P.IsTriangulated] (F : C ⥤ C ⥤ C)
  (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z))

/-- Fixing a left argument, the restricted bifunctor commutes with the shift. -/
@[instance_reducible]
noncomputable def liftBifunctorCommShiftLeft (csL : ∀ Z : C, (F.flip.obj Z).CommShift ℤ)
    (Z : P.FullSubcategory) : ((liftBifunctor P F hF).flip.obj Z).CommShift ℤ :=
  letI := csL Z.obj
  Functor.CommShift.ofComp (liftBifunctorFlipObjCompιIso P F hF Z) ℤ

/-- Fixing a left argument, the restricted bifunctor is exact. -/
theorem liftBifunctor_isTriangulatedLeft (csL : ∀ Z : C, (F.flip.obj Z).CommShift ℤ)
    (hL : ∀ Z : C, letI := csL Z; (F.flip.obj Z).IsTriangulated) (Z : P.FullSubcategory) :
    letI := liftBifunctorCommShiftLeft P F hF csL Z
    ((liftBifunctor P F hF).flip.obj Z).IsTriangulated := by
  let := csL Z.obj
  let := hL Z.obj
  exact isTriangulated_ofComp_ι P _ _ (liftBifunctorFlipObjCompιIso P F hF Z)

/-- **Classes in `K₀` of a triangulated subcategory add along a distinguished triangle of the
ambient category.** A distinguished triangle of `C` all three of whose vertices lie in `P` is
the image of a triangle of `P.FullSubcategory`, the maps being taken back along the fully
faithful inclusion and the connecting map composed with its shift-commutation isomorphism;
that triangle is distinguished by definition of the pretriangulated structure of a
triangulated subcategory, so the relation of [Stacks, Tag 0FCT] applies to it there. -/
@[sga "6 0 3.1" "partial"]
theorem cls_eq_add_of_distinguished_of_prop (P : ObjectProperty C) [P.IsTriangulated]
    {Y₁ Y₂ Y₃ : C} (h₁ : P Y₁) (h₂ : P Y₂) (h₃ : P Y₃) (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃)
    (δ : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧) (hT : Triangle.mk f g δ ∈ distTriang C) :
    cls (⟨Y₂, h₂⟩ : P.FullSubcategory) =
      cls (⟨Y₁, h₁⟩ : P.FullSubcategory) + cls (⟨Y₃, h₃⟩ : P.FullSubcategory) := by
  let Z₁ : P.FullSubcategory := ⟨Y₁, h₁⟩
  let Z₂ : P.FullSubcategory := ⟨Y₂, h₂⟩
  let Z₃ : P.FullSubcategory := ⟨Y₃, h₃⟩
  let e := (P.ι.commShiftIso (1 : ℤ)).app Z₁
  let T : Triangle P.FullSubcategory := Triangle.mk
    (P.fullyFaithfulι.preimage (X := Z₁) (Y := Z₂) f)
    (P.fullyFaithfulι.preimage (X := Z₂) (Y := Z₃) g)
    (P.fullyFaithfulι.preimage (X := Z₃) (Y := Z₁⟦(1 : ℤ)⟧) (δ ≫ e.inv))
  have hT' : T ∈ distTriang P.FullSubcategory := by
    change P.ι.mapTriangle.obj T ∈ distTriang C
    simpa [T, e, Z₁, Z₂, Z₃] using hT
  exact cls_eq_add_of_distinguished hT'

end Subcategory

end CategoryTheory.Pretriangulated.K0

end

end

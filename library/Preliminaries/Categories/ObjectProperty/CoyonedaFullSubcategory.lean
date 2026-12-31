/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/ObjectProperty/CoyonedaFullSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Compactness of an object of a full subcategory

If a full subcategory of a preadditive category is closed under coproducts, its objects that are
compact in the ambient category are compact in the subcategory. -/

@[expose] public section

universe w v u

namespace CategoryTheory.ObjectProperty

open Category Limits Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C] (P : ObjectProperty C)

/-- The additive functor corepresented by an object `K` of `P.FullSubcategory` is the restriction
along `P.ι` of the one corepresented by `K.obj`. -/
noncomputable def preadditiveCoyonedaObjιIso (K : P.FullSubcategory) :
    preadditiveCoyoneda.obj (op K) ≅ P.ι ⋙ preadditiveCoyoneda.obj (op K.obj) :=
  NatIso.ofComponents
    (fun M ↦ (AddEquiv.ofBijective (P.ι.mapAddHom (X := K) (Y := M))
      ⟨P.ι.map_injective, P.ι.map_surjective⟩).toAddCommGrpIso)
    (fun f ↦ by ext g; exact P.ι.map_comp g f)

/-- Let `P` be closed under the coproducts of shape `Discrete α` of `C`. If the functor
corepresented by `K.obj` preserves these coproducts, so does the functor that `K` corepresents on
`P.FullSubcategory`. -/
lemma preservesColimitsOfShape_discrete_preadditiveCoyoneda_op (K : P.FullSubcategory)
    (α : Type w) [HasColimitsOfShape (Discrete α) C]
    [P.IsClosedUnderColimitsOfShape (Discrete α)]
    [PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op K.obj))] :
    PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op K)) :=
  have : PreservesColimitsOfShape (Discrete α) P.ι := inferInstance
  preservesColimitsOfShape_of_natIso (P.preadditiveCoyonedaObjιIso K).symm

end CategoryTheory.ObjectProperty

end

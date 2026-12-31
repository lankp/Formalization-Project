/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategoryTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Natural transformations of functors on homotopy categories

## Main results

* `CategoryTheory.mapHomotopyCategoryCompIso_hom_app`: the isomorphism for a composite of additive
  functors on homotopy categories is induced by the one for complexes.
* `CategoryTheory.isIso_natTrans_mapHomotopyCategory`: an isomorphism of additive functors induces
  one of the functors on homotopy categories.
-/

@[expose] public section

namespace CategoryTheory

variable {ι : Type*} {Vt : Type*} [Category* Vt] [Preadditive Vt]
  {Vl : Type*} [Category* Vl] [Preadditive Vl]
  {Vm : Type*} [Category* Vm] [Preadditive Vm]
  {Vn : Type*} [Category* Vn] [Preadditive Vn]

/-- At a complex `Y`, the isomorphism on homotopy categories induced by `e : F ⋙ G ≅ K` is the class
of the map of complexes induced by `e`. -/
theorem mapHomotopyCategoryCompIso_hom_app {F : Vl ⥤ Vm} {G : Vm ⥤ Vn} {K : Vl ⥤ Vn}
    (e : F ⋙ G ≅ K) [F.Additive] [G.Additive] [K.Additive] (c : ComplexShape ι)
    (Y : HomotopyCategory Vl c) :
    (Functor.mapHomotopyCategoryCompIso e c).hom.app Y =
      (HomotopyCategory.quotient Vn c).map
        ((NatTrans.mapHomologicalComplex e.hom c).app Y.as) :=
  rfl

/-- An isomorphism of additive functors induces an isomorphism of the functors on homotopy
categories. -/
instance isIso_natTrans_mapHomotopyCategory (c : ComplexShape ι) {P Q : Vt ⥤ Vl}
    [P.Additive] [Q.Additive] (t : P ⟶ Q) [IsIso t] :
    IsIso (NatTrans.mapHomotopyCategory t c) := by
  refine ⟨NatTrans.mapHomotopyCategory (inv t) c, ?_, ?_⟩
  · rw [← NatTrans.mapHomotopyCategory_comp, IsIso.hom_inv_id,
      NatTrans.mapHomotopyCategory_id]
  · rw [← NatTrans.mapHomotopyCategory_comp, IsIso.inv_hom_id,
      NatTrans.mapHomotopyCategory_id]

end CategoryTheory

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategoryTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Transitions of homotopy categories induced by a degreewise transition

Let `P : V ⥤ V'` and `Q : V ⥤ V''` be additive functors and `U : V' ⥤ V''` an additive functor.
A natural transformation `P ⋙ U ⟶ Q` induces one between the corresponding functors of homotopy
categories of complexes, and a cocycle condition for three such transformations — one for each
of two composable additive functors and one for their composite — is inherited by the induced
transformations.

## Main results

* `CategoryTheory.mapHomotopyCategoryCompIso_hom_app` and
  `CategoryTheory.mapHomotopyCategoryTransition_app`: both are the localization of the
  corresponding transformation of complexes at the representing complex of an object.

## Implementation notes

`(P ⋙ U).mapHomotopyCategory c` and `P.mapHomotopyCategory c ⋙ U.mapHomotopyCategory c` are not
definitionally equal — the first is one quotient lift and the second a composite of two — so the
transformation induced by a map out of `P ⋙ U` has to be composed with the comparison
`CategoryTheory.Functor.mapHomotopyCategoryCompIso` of the identity. That comparison is the
localization of an identity, hence an identity, which is what
`mapHomotopyCategoryTransition_app` records.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory

variable {ι : Type*} {Vt : Type*} [Category* Vt] [Preadditive Vt]
  {Vl : Type*} [Category* Vl] [Preadditive Vl]
  {Vm : Type*} [Category* Vm] [Preadditive Vm]
  {Vn : Type*} [Category* Vn] [Preadditive Vn]

/-- The comparison of homotopy categories attached to an isomorphism `F ⋙ G ≅ K` of additive
functors is, at an object, the localization of the corresponding map of complexes. -/
theorem mapHomotopyCategoryCompIso_hom_app {F : Vl ⥤ Vm} {G : Vm ⥤ Vn} {K : Vl ⥤ Vn}
    (e : F ⋙ G ≅ K) [F.Additive] [G.Additive] [K.Additive] (c : ComplexShape ι)
    (Y : HomotopyCategory Vl c) :
    (Functor.mapHomotopyCategoryCompIso e c).hom.app Y =
      (HomotopyCategory.quotient Vn c).map
        ((NatTrans.mapHomologicalComplex e.hom c).app Y.as) :=
  rfl

/-- An invertible transformation of additive functors induces an invertible transformation of
the induced functors on homotopy categories. -/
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

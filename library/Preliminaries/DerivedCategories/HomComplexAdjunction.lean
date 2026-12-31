/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomComplexAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Adjunction.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Hom complexes and adjunctions

Let `F ⊣ G` be an adjunction of additive functors.

## Main definitions

* `CategoryTheory.Adjunction.homComplexIso`: the isomorphism `Hom(F(K), L) ≅ Hom(K, G(L))` of Hom
  complexes.
* `CategoryTheory.Adjunction.cochainEquiv`: the isomorphism on cochains of degree `n`.

## References

* [SGA 4, Exposé XVII, 1.1.12]
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex

namespace CategoryTheory.Adjunction

universe v u u'

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v} W] [Preadditive W]
  {F : V ⥤ W} {G : W ⥤ V} [F.Additive] [G.Additive]

/-- The isomorphism of the groups of cochains of degree `n` from `F(K)` to `L` and from `K` to
`G(L)`, given by the adjunction on components. -/
def cochainEquiv (adj : F ⊣ G) (K : CochainComplex V ℤ) (L : CochainComplex W ℤ) (n : ℤ) :
    Cochain ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L n ≃+
      Cochain K ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n where
  toFun z := Cochain.mk fun p q hpq ↦ adj.homEquiv _ _ (z.v p q hpq)
  invFun z := Cochain.mk fun p q hpq ↦ (adj.homEquiv _ _).symm (z.v p q hpq)
  left_inv z := by ext p q hpq; simp
  right_inv z := by ext p q hpq; simp
  map_add' z z' := by ext p q hpq; simp [Adjunction.homEquiv_apply]

/-- On components the map `cochainEquiv` is the bijection of the adjunction. -/
@[simp]
theorem cochainEquiv_v (adj : F ⊣ G) (K : CochainComplex V ℤ) (L : CochainComplex W ℤ) (n : ℤ)
    (z : Cochain ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L n)
    (p q : ℤ) (hpq : p + n = q) :
    (cochainEquiv adj K L n z).v p q hpq = adj.homEquiv _ _ (z.v p q hpq) := rfl

/-- On components the inverse of `cochainEquiv` is the inverse bijection of the adjunction. -/
@[simp]
theorem cochainEquiv_symm_v (adj : F ⊣ G) (K : CochainComplex V ℤ) (L : CochainComplex W ℤ)
    (n : ℤ) (z : Cochain K ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n)
    (p q : ℤ) (hpq : p + n = q) :
    ((cochainEquiv adj K L n).symm z).v p q hpq = (adj.homEquiv _ _).symm (z.v p q hpq) := rfl

/-- The isomorphism `Hom(F(K), L) ≅ Hom(K, G(L))` of Hom complexes for an adjunction `F ⊣ G` of
additive functors. -/
@[sga "4 XVII 1.1.12" "special case"]
def homComplexIso (adj : F ⊣ G) (K : CochainComplex V ℤ) (L : CochainComplex W ℤ) :
    CochainComplex.HomComplex ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L ≅
      CochainComplex.HomComplex K ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (cochainEquiv adj K L n).toAddCommGrpIso) ?_
  intro n m hnm
  ext z
  change δ n m (cochainEquiv adj K L n z) = cochainEquiv adj K L m (δ n m z)
  change n + 1 = m at hnm
  ext p q hpq
  rw [δ_v n m hnm _ p q hpq (q - 1) (p + 1) rfl rfl]
  simp only [cochainEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Cochain.mk_v,
    Functor.mapHomologicalComplex_obj_d]
  rw [δ_v n m hnm z p q hpq (q - 1) (p + 1) rfl rfl]
  simp [Adjunction.homEquiv_apply]

/-- On components the isomorphism `homComplexIso` is the bijection of the adjunction. -/
@[simp]
theorem homComplexIso_hom_apply (adj : F ⊣ G) (K : CochainComplex V ℤ) (L : CochainComplex W ℤ)
    (n : ℤ) (z : Cochain ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L n)
    (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom ((homComplexIso adj K L).hom.f n) z).v p q hpq =
      adj.homEquiv _ _ (z.v p q hpq) := rfl

/-- On components the inverse of `homComplexIso` is the inverse bijection of the adjunction. -/
@[simp]
theorem homComplexIso_inv_apply (adj : F ⊣ G) (K : CochainComplex V ℤ) (L : CochainComplex W ℤ)
    (n : ℤ) (z : Cochain K ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n)
    (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom ((homComplexIso adj K L).inv.f n) z).v p q hpq =
      (adj.homEquiv _ _).symm (z.v p q hpq) := rfl

end CategoryTheory.Adjunction

end

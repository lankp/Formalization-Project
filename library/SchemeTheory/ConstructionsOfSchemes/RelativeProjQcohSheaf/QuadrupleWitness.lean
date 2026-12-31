/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleWitness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique

/-!
# The isomorphism between two strictly equivalent quadruples

Let `𝒜` be a graded algebra on a scheme `S` and `d` an integer. Two quadruples `(d, f, L, ψ)` and
`(d, f, L', ψ')` over a scheme `T` are strictly equivalent if there is an isomorphism `β : L ≅ L'`
that carries `ψ` to `ψ'`. This `β` is unique. Here it is given a name, and it is shown to be
compatible with composition.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witness`: the isomorphism `β : L ≅ L'`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.laurentWitness`: the isomorphism of the
  algebras `⨁ L^{⊗ n}` and `⨁ L'^{⊗ n}` given by `β`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witness_eq`: every isomorphism that
  carries `ψ` to `ψ'` is `witness`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witness_refl`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witness_trans`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witness_symm`: the identity, composites
  and inverses.

## References

* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {P Q R : Quadruple f A d}

/-- The isomorphism `L ≅ L'` of the invertible modules of two strictly equivalent quadruples. -/
def witness (h : StrictlyEquivalent P Q) : P.L ≅ Q.L := h.choose

/-- The isomorphism of the graded algebras `⨁ L^{⊗ n}` and `⨁ L'^{⊗ n}` of two strictly equivalent
quadruples. -/
def laurentWitness (h : StrictlyEquivalent P Q) : laurent P.L ≅ laurent Q.L :=
  h.choose_spec.choose

/-- In degree one, `laurentWitness` is `witness`. -/
theorem laurentWitness_app_one (h : StrictlyEquivalent P Q) :
    (laurentWitness h).hom.app 1 = (pieceOneIso (witness h)).hom :=
  h.choose_spec.choose_spec.1

/-- The isomorphism `laurentWitness` carries `ψ` to `ψ'` in every degree. -/
theorem twisting_app_comp_laurentWitness (h : StrictlyEquivalent P Q) (n : ℤ) :
    P.twisting.app n ≫ (laurentWitness h).hom.app n = Q.twisting.app n :=
  h.choose_spec.choose_spec.2 n

/-- Every isomorphism `L ≅ L'` that carries `ψ` to `ψ'` is `witness`. -/
theorem witness_eq (h : StrictlyEquivalent P Q) {β : P.L ≅ Q.L}
    {γ : laurent P.L ≅ laurent Q.L} (h1 : γ.hom.app 1 = (pieceOneIso β).hom)
    (hψ : ∀ n : ℤ, P.twisting.app n ≫ γ.hom.app n = Q.twisting.app n) : witness h = β :=
  (strictlyEquivalent_witness_unique (laurentWitness_app_one h)
    (twisting_app_comp_laurentWitness h) h1 hψ).1

/-- The isomorphism of a quadruple with itself is the identity. -/
@[simp] theorem witness_refl (h : StrictlyEquivalent P P) : witness h = Iso.refl P.L :=
  witness_eq h (γ := Iso.refl (laurent P.L)) (by simp) (by simp)

/-- The isomorphisms of strictly equivalent quadruples compose. -/
theorem witness_trans (h : StrictlyEquivalent P Q) (h' : StrictlyEquivalent Q R)
    (h'' : StrictlyEquivalent P R) : witness h ≪≫ witness h' = witness h'' :=
  eq_trans_of_witness (laurentWitness_app_one h) (twisting_app_comp_laurentWitness h)
    (laurentWitness_app_one h') (twisting_app_comp_laurentWitness h')
    (laurentWitness_app_one h'') (twisting_app_comp_laurentWitness h'')

/-- The isomorphism for `Q` and `P` is the inverse of the isomorphism for `P` and `Q`. -/
theorem witness_symm (h : StrictlyEquivalent P Q) (h' : StrictlyEquivalent Q P) :
    witness h' = (witness h).symm := by
  have hid : witness h ≪≫ witness h' = Iso.refl P.L :=
    (witness_trans h h' (strictlyEquivalent_equivalence.refl P)).trans (witness_refl _)
  refine Iso.ext ?_
  rw [← Category.id_comp (witness h').hom, ← (witness h).inv_hom_id, Category.assoc]
  exact congrArg _ (congrArg Iso.hom hid)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple

end

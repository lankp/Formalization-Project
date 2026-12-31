/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/HomShift/CochainShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.Localization.IndexCategory
public import Preliminaries.DerivedCategories.Localization.Resolutions
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso

/-!
# The shift of the target of a Hom complex

Let `M` and `K` be cochain complexes in a linear category.  The complex `Hom(M, K)⟦a⟧` is isomorphic
to `Hom(M, K⟦a⟧)`, naturally in `M`.  A cochain of degree `n` with values in `K⟦a⟧` is one of degree
`n + a` with values in `K`; both differentials carry the sign `(-1)ᵃ`.

## Main definitions

* `DCAG.DerivedHom.HomShift.homComplexTargetShiftIso`: the isomorphism.
* `DCAG.DerivedHom.HomShift.homComplexInto`: the Hom complex into a fixed complex, as a functor.
* `DCAG.DerivedHom.HomShift.homComplexIntoShiftIso`: the isomorphism of functors.

## References

* [Stacks Project, Tag 0FNN](https://stacks.math.columbia.edu/tag/0FNN)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

namespace DCAG.DerivedHom.HomShift

universe u

section Cochain

variable (R : Type*) [Ring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]

/-- The isomorphism of `Hom(M, K)⟦a⟧` with `Hom(M, K⟦a⟧)`, which in degree `n` is
`CochainComplex.HomComplex.Cochain.rightShift`. -/
def homComplexTargetShiftIso (M K : CochainComplex C ℤ) (a : ℤ) :
    (HomComplexR R M K)⟦a⟧ ≅ HomComplexR R M (K⟦a⟧) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.rightShiftLinearEquiv R M K (n + a) a n rfl).toModuleIso) (by
      intro i j hij
      obtain rfl : j = i + 1 := by simpa using hij.symm
      ext z
      change Cochain M K (i + a) at z
      change δ i (i + 1) (z.rightShift a i rfl) =
        (a.negOnePow • δ (i + a) (i + 1 + a) z).rightShift a (i + 1) rfl
      rw [Cochain.rightShift_units_smul,
        Cochain.δ_rightShift z a i (i + 1) rfl (i + 1 + a) rfl])

end Cochain

section Functorial

variable (R : Type u) [CommRing R]

/-- The Hom complex into `I`, as a contravariant functor. It is an abbreviation, since it is
`DCAG.DerivedHom.Model.homComplexFunctor` with the second variable fixed. -/
abbrev homComplexInto (I : Model.Complex R) : (Model.Complex R)ᵒᵖ ⥤ Model.Complex R :=
  (Functor.curry.obj (Model.homComplexFunctor R)).flip.obj I

/-- The isomorphism `homComplexTargetShiftIso` commutes with the composition with a map of complexes
`M' ⟶ M`. -/
theorem homComplexTargetShiftIso_naturality {M M' : Model.Complex R} (f : M' ⟶ M)
    (K : Model.Complex R) (a : ℤ) :
    (DCAG.HomComplex.TensorHomMap.precomp R M' M K f)⟦a⟧' ≫ (homComplexTargetShiftIso R M' K
      a).hom =
      (homComplexTargetShiftIso R M K a).hom ≫ DCAG.HomComplex.TensorHomMap.precomp R M' M (K⟦a⟧)
        f := by
  ext n z
  change Cochain M K (n + a) at z
  change (((Cochain.ofHom f).comp z (zero_add (n + a))).rightShift a n rfl) =
    (Cochain.ofHom f).comp (z.rightShift a n rfl) (zero_add n)
  ext p q hpq
  rw [Cochain.rightShift_v _ a n rfl p q hpq (p + (n + a)) rfl,
    Cochain.zero_cochain_comp_v, Cochain.zero_cochain_comp_v,
    Cochain.rightShift_v z a n rfl p q hpq (p + (n + a)) rfl, Category.assoc]

/-- The isomorphism of `Hom(M, K)⟦a⟧` with `Hom(M, K⟦a⟧)`, as an isomorphism of functors of `M`. -/
def homComplexIntoShiftIso (K : Model.Complex R) (a : ℤ) :
    homComplexInto R K ⋙ CategoryTheory.shiftFunctor (Model.Complex R) a ≅
      homComplexInto R (K⟦a⟧) :=
  NatIso.ofComponents (fun M ↦ homComplexTargetShiftIso R M.unop K a) (by
    intro M M' f
    dsimp [homComplexInto, Model.homComplexFunctor]
    simp only [DCAG.HomComplex.TensorHomMap.postcomp_id, Category.comp_id]
    exact homComplexTargetShiftIso_naturality R f.unop K a)

end Functorial

end DCAG.DerivedHom.HomShift

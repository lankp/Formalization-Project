/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/HomComplexFromSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf

/-!
# The Hom complex out of an object in degree zero

For an object `X` and a cochain complex `L` in an additive category, the Hom complex from `X[0]` to
`L` is the complex of abelian groups `Hom(X, L ⁿ)`.

## Main definitions

* `CochainComplex.HomComplex.coyonedaComplex`: the complex with terms `Hom(X, L ⁿ)`.
* `CochainComplex.HomComplex.homComplexSingleIsoCoyonedaComplex`: the isomorphism with the Hom
  complex.

## Main results

* `CochainComplex.HomComplex.homComplexSingleIsoCoyonedaComplex_naturality`: the isomorphism is
  natural in `L`.
-/

@[expose] public section

open CategoryTheory Category Limits Preadditive Opposite

universe v u

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The complex of abelian groups `Hom(X, L ⁿ)`. An abbreviation, so that the lemmas on
`mapHomologicalComplex` apply. -/
noncomputable abbrev coyonedaComplex (X : C) (L : CochainComplex C ℤ) :
    CochainComplex AddCommGrpCat.{v} ℤ :=
  ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L

/-- A cochain `X[0] ⟶ L` of degree `n` is a morphism `X ⟶ L ⁿ`. -/
noncomputable def fromSingleIsoApp (X : C) (L : CochainComplex C ℤ) (n : ℤ) :
    (HomComplex ((singleFunctor C 0).obj X) L).X n ≅ (coyonedaComplex X L).X n :=
  (Cochain.fromSingleEquiv (X := X) (K := L) (p := 0) (q := n) (n := n)
    (zero_add n)).toAddCommGrpIso

/-- The Hom complex from `X[0]` to `L` is the complex with terms `Hom(X, L ⁿ)`. -/
noncomputable def homComplexSingleIsoCoyonedaComplex (X : C) (L : CochainComplex C ℤ) :
    HomComplex ((singleFunctor C 0).obj X) L ≅ coyonedaComplex X L :=
  HomologicalComplex.Hom.isoOfComponents (fromSingleIsoApp X L) (by
    intro i j _
    ext z
    obtain ⟨f, rfl⟩ : ∃ f, z = Cochain.fromSingleMk (X := X) (K := L) f (zero_add i) :=
      ⟨Cochain.fromSingleEquiv (zero_add i) z,
        ((Cochain.fromSingleEquiv (zero_add i)).symm_apply_apply z).symm⟩
    change Cochain.fromSingleEquiv (zero_add i) (Cochain.fromSingleMk f (zero_add i)) ≫ L.d i j =
      Cochain.fromSingleEquiv (zero_add j) (δ i j (Cochain.fromSingleMk f (zero_add i)))
    rw [Cochain.δ_fromSingleMk f (zero_add i) j j (zero_add j)]
    simp)

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- If the cochain `z : X[0] ⟶ L` of degree `n` is the morphism `h : X ⟶ L ⁿ`, then its composite
with a morphism of complexes `g` is `h ≫ g ⁿ`. -/
theorem fromSingleEquiv_comp_ofHom {X : A} {L L' : CochainComplex A ℤ} (g : L ⟶ L') (n : ℤ)
    (z : Cochain ((singleFunctor A 0).obj X) L n) :
    Cochain.fromSingleEquiv (zero_add n) (z.comp (Cochain.ofHom g) (add_zero n)) =
      Cochain.fromSingleEquiv (zero_add n) z ≫ g.f n := by
  dsimp only [Cochain.fromSingleEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [Cochain.comp_v z (Cochain.ofHom g) (add_zero n) 0 n n (zero_add n) (add_zero n),
    Cochain.ofHom_v, assoc]

/-- The isomorphism between the Hom complex from `X[0]` to `L` and the complex with terms
`Hom(X, L ⁿ)` is natural in `L`. -/
theorem homComplexSingleIsoCoyonedaComplex_naturality (X : A) {L L' : CochainComplex A ℤ}
    (g : L ⟶ L') :
    (homComplexSingleIsoCoyonedaComplex X L).hom ≫
        ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map g =
      homComplexPostcomp ((singleFunctor A 0).obj X) g ≫
        (homComplexSingleIsoCoyonedaComplex X L').hom := by
  ext n z
  exact (fromSingleEquiv_comp_ofHom g n z).symm

/-- If composition with `g : L ⟶ L'` induces an isomorphism in cohomology of degree `n` on the Hom
complexes from `X[0]`, then also on the complexes with terms `Hom(X, L ⁿ)`. -/
theorem isIso_homologyMap_coyonedaComplexMap (X : A) {L L' : CochainComplex A ℤ}
    (g : L ⟶ L') (n : ℤ)
    [IsIso (HomologicalComplex.homologyMap
      (homComplexPostcomp ((singleFunctor A 0).obj X) g) n)] :
    IsIso (HomologicalComplex.homologyMap
      (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map g) n) := by
  have hi (M : CochainComplex A ℤ) : IsIso (HomologicalComplex.homologyMap
      (homComplexSingleIsoCoyonedaComplex X M).hom n) :=
    inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v}
      (ComplexShape.up ℤ) n).map (homComplexSingleIsoCoyonedaComplex X M).hom))
  have h := congrArg (HomologicalComplex.homologyMap · n)
    (homComplexSingleIsoCoyonedaComplex_naturality X g)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact IsIso.of_isIso_fac_left h

end Abelian

end CochainComplex.HomComplex

end

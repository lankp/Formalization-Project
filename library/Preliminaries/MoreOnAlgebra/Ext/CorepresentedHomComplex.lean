/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Ext/CorepresentedHomComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf

/-!
# The cohomology of a corepresentable functor on a complex

Let `A` be an abelian category and `T` an additive functor from `A` to abelian groups that is
corepresented by `Z`. For a complex `L`, the complex `T(L)` is the Hom complex from `Z` in degree
zero to `L`, and `Hⁿ(T(L))` is the group of morphisms `Z[0] ⟶ L⟦n⟧` in the homotopy category. Both
isomorphisms are natural in `L`.

## Main definitions

* `DCAG.Cohomology.Corepresented.corepresentedHomComplexIso`: the isomorphism of complexes.
* `DCAG.Cohomology.Corepresented.corepresentedHomologyHomotopyIso`: the isomorphism of cohomology.

## Main results

* `DCAG.Cohomology.Corepresented.homComplexHomologyAddEquiv_postcomp`: the cohomology of a Hom
  complex, as morphisms in the homotopy category, is natural in the target.
* `DCAG.Cohomology.Corepresented.corepresentedHomComplexIso_hom_naturality` and
  `DCAG.Cohomology.Corepresented.corepresentedHomologyHomotopyIso_hom_naturality`: the two
  isomorphisms are natural.

## References

* [Stacks Project, Tag 0A5X](https://stacks.math.columbia.edu/tag/0A5X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.Corepresented

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The isomorphism of `Hⁿ` of the Hom complex from `K` to `L` with the morphisms `K ⟶ L⟦n⟧` in the
homotopy category is natural in `L`. -/
theorem homComplexHomologyAddEquiv_postcomp (K : CochainComplex A ℤ)
    {L L' : CochainComplex A ℤ} (g : L ⟶ L') (n : ℤ)
    (x : (K.HomComplex L).homology n) :
    homComplexHomologyAddEquiv K L' n
        (HomologicalComplex.homologyMap (homComplexPostcomp K g) n x) =
      homComplexHomologyAddEquiv K L n x ≫
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (g⟦n⟧') := by
  simp only [homComplexHomologyAddEquiv, AddEquiv.trans_apply,
    CochainComplex.HomComplex.CohomologyClass.homAddEquiv_apply]
  rw [← homologyAddEquiv_postcomp K g n x]
  exact toHom_cohomologyClassPostcomp g n _

variable (T : A ⥤ AddCommGrpCat.{v}) [T.Additive] (Z : A)
  (e : preadditiveCoyoneda.obj (op Z) ≅ T)

/-- Let `Z` corepresent `T`. The Hom complex from `Z` in degree zero to `L` is `T(L)`. -/
noncomputable def corepresentedHomComplexIso (L : CochainComplex A ℤ) :
    ((CochainComplex.singleFunctor A 0).obj Z).HomComplex L ≅
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
  DCAG.Cohomology.Locality.homComplexSingleIsoCoyoneda Z L ≪≫
    (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app L

/-- The isomorphism `corepresentedHomComplexIso` is natural in the complex. -/
theorem corepresentedHomComplexIso_hom_naturality {L L' : CochainComplex A ℤ} (g : L ⟶ L') :
    homComplexPostcomp ((CochainComplex.singleFunctor A 0).obj Z) g ≫
        (corepresentedHomComplexIso T Z e L').hom =
      (corepresentedHomComplexIso T Z e L).hom ≫
        (T.mapHomologicalComplex (ComplexShape.up ℤ)).map g := by
  dsimp only [corepresentedHomComplexIso, Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc, DCAG.Cohomology.homComplexSingleIsoCoyoneda_naturality Z g,
    Category.assoc, (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.naturality g,
    ← Category.assoc]

/-- Let `Z` corepresent `T`. Then `Hⁿ(T(L))` is the group of morphisms `Z[0] ⟶ L⟦n⟧` in the homotopy
category. -/
noncomputable def corepresentedHomologyHomotopyIso (L : CochainComplex A ℤ) (n : ℤ) :
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homology n ≅
      (preadditiveCoyoneda.obj (op ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor A 0).obj Z)))).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (L⟦n⟧)) :=
  HomologicalComplex.homologyMapIso (corepresentedHomComplexIso T Z e L).symm n ≪≫
    (homComplexHomologyAddEquiv ((CochainComplex.singleFunctor A 0).obj Z) L n).toAddCommGrpIso

/-- The isomorphism `corepresentedHomologyHomotopyIso` is natural in the complex. -/
theorem corepresentedHomologyHomotopyIso_hom_naturality
    {L L' : CochainComplex A ℤ} (g : L ⟶ L') (n : ℤ) :
    HomologicalComplex.homologyMap ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map g) n ≫
        (corepresentedHomologyHomotopyIso T Z e L' n).hom =
      (corepresentedHomologyHomotopyIso T Z e L n).hom ≫
        (preadditiveCoyoneda.obj (op ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor A 0).obj Z)))).map
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (g⟦n⟧')) := by
  have hinv : (T.mapHomologicalComplex (ComplexShape.up ℤ)).map g ≫
      (corepresentedHomComplexIso T Z e L').inv =
    (corepresentedHomComplexIso T Z e L).inv ≫
      homComplexPostcomp ((CochainComplex.singleFunctor A 0).obj Z) g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← corepresentedHomComplexIso_hom_naturality T Z e g,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have key : HomologicalComplex.homologyMap
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map g) n ≫
      HomologicalComplex.homologyMap (corepresentedHomComplexIso T Z e L').inv n =
    HomologicalComplex.homologyMap (corepresentedHomComplexIso T Z e L).inv n ≫
      HomologicalComplex.homologyMap
        (homComplexPostcomp ((CochainComplex.singleFunctor A 0).obj Z) g) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hinv]
  rw [corepresentedHomologyHomotopyIso, corepresentedHomologyHomotopyIso, Iso.trans_hom,
    Iso.trans_hom, HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom,
    Iso.symm_hom, Iso.symm_hom, ← Category.assoc, key, Category.assoc, Category.assoc]
  congr 1
  ext x
  exact homComplexHomologyAddEquiv_postcomp ((CochainComplex.singleFunctor A 0).obj Z) g n x

end DCAG.Cohomology.Corepresented

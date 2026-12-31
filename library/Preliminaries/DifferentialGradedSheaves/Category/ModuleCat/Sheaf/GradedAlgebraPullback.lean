/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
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
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraExtendScalars
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraInverseImage

/-!
# Pullback of a sheaf of graded algebras along a morphism of ringed topoi

Let `(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi and let `B` be a sheaf of
graded `O_D`-algebras. The pullbacks `f^* Bⁿ` form a sheaf of graded `O_C`-algebras: the inverse
image of `B` followed by extension of scalars along `f♯`. Its multiplication is
`(a ⊗ x) · (c ⊗ y) = ac ⊗ xy`.

## Main definitions

* `DCAG.Sheaves.GradedAlgebraPullback.toposPullbackGradedAlgebra`: the sheaf of graded algebras
  `f^* B`
* `DCAG.Sheaves.GradedAlgebraPullback.toposPullbackGradedAlgebraFunctor`: the functor `B ↦ f^* B`
* `DCAG.Sheaves.GradedAlgebraPullback.IsInducedPullbackMultiplication`,
  `DCAG.Sheaves.GradedAlgebraPullback.IsInducedPullbackUnit`: the conditions that the multiplication
  and the unit are those of `B`
* `DCAG.Sheaves.GradedAlgebraPullback.gradedAlgebraPullbackSpecification`: the functor `B ↦ f^* B`
  with these properties

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry TensorProduct DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraExtendScalars
open DCAG.Sheaves.GradedAlgebraInverseImage

namespace DCAG.Sheaves.GradedAlgebraPullback

universe w v u

variable {X Y : RingedTopos.{v, u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The pullback of a sheaf of graded algebras along a morphism of ringed topoi. Its pieces are the
pullbacks of the pieces. -/
public noncomputable def toposPullbackGradedAlgebra
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  extendScalarsGradedAlgebra (fSharpCommRing f) X.J
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
    (inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B)

/-- The pullback of sheaves of graded algebras along a morphism of ringed topoi, as a functor. -/
public noncomputable def toposPullbackGradedAlgebraFunctor :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  inverseImageGradedAlgebraFunctor f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⋙
    extendScalarsGradedAlgebraFunctor (fSharpCommRing f) X.J
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property

/-! ### The characterisation of a pullback of sheaves of graded algebras -/

/-- The inverse image of a homogeneous piece. -/
public noncomputable abbrev inverseImagePiece
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (n : ℤ) :
    SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj (B.piece n)

/-- The section of `f^* Bⁿ` given by a section of the presheaf tensor product of `O_C` with the
inverse image of `Bⁿ`. -/
public noncomputable def pullbackGeneratorSection
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (h : ∀ n, A.piece n = (f.pullbackModules).obj (B.piece n)) (n : ℤ) (U : X.Cᵒᵖ)
    (t : cofObj (fSharpCommRing f) (inverseImagePiece f B n).val U) :
    (A.piece n).val.obj U :=
  (eqToHom (h n).symm).val.app U
    (PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
        ((changeOfRings (fSharpCommRing f)).obj (inverseImagePiece f B n).val)) U t)

/-- The multiplication of `A` is that of the pullback of `B`: `(a ⊗ x) · (c ⊗ y) = ac ⊗ xy`. -/
public def IsInducedPullbackMultiplication
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (h : ∀ n, A.piece n = (f.pullbackModules).obj (B.piece n)) : Prop :=
  ∀ (i j : ℤ) (U : X.Cᵒᵖ),
    letI := ((fSharpCommRing f).app U).hom.toAlgebra
    ∀ (a c : X.O.obj.obj U) (x : (inverseImagePiece f B i).val.obj U)
      (y : (inverseImagePiece f B j).val.obj U),
      (A.mul i j).app U
          (pullbackGeneratorSection f A B h i U
            (a ⊗ₜ[(inverseImageStructureCommRing f).obj U] x))
          (pullbackGeneratorSection f A B h j U
            (c ⊗ₜ[(inverseImageStructureCommRing f).obj U] y)) =
        pullbackGeneratorSection f A B h (i + j) U
          ((a * c) ⊗ₜ[(inverseImageStructureCommRing f).obj U]
            ((inverseImageGradedAlgebra f.toToposHom
              (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B).mul i j).app U
              x y)

/-- The unit of `A` is that of the pullback of `B`: it is `1 ⊗ 1`. -/
public def IsInducedPullbackUnit
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (B : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (h : ∀ n, A.piece n = (f.pullbackModules).obj (B.piece n)) : Prop :=
  ∀ U : X.Cᵒᵖ,
    letI := ((fSharpCommRing f).app U).hom.toAlgebra
    A.one.eval U = pullbackGeneratorSection f A B h 0 U
      ((1 : X.O.obj.obj U) ⊗ₜ[(inverseImageStructureCommRing f).obj U]
        (inverseImageGradedAlgebra f.toToposHom
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B).one.eval U)

/-- The functors `F` from sheaves of graded `O_D`-algebras to sheaves of graded `O_C`-algebras such
that the pieces of `F B` are the pullbacks of the pieces of `B`, with the multiplication and the
unit of the pullback. -/
public abbrev GradedAlgebraPullbackSpecification : Type _ :=
  { F : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) //
    ∃ h : ∀ B n, (F.obj B).piece n = (f.pullbackModules).obj (B.piece n),
      (∀ ⦃B C⦄ (g : B ⟶ C) n,
        HEq ((F.map g).app n) ((f.pullbackModules).map (g.app n))) ∧
      (∀ B, IsInducedPullbackMultiplication f (F.obj B) B (h B)) ∧
      (∀ B, IsInducedPullbackUnit f (F.obj B) B (h B)) }

/-- The pullbacks of the pieces of a sheaf of graded algebras form a sheaf of graded algebras with
the multiplication and the unit of the pullback. -/
@[stacks 0FQX "graded_algebra_pullback"]
public noncomputable def gradedAlgebraPullbackSpecification :
    GradedAlgebraPullbackSpecification f :=
  ⟨toposPullbackGradedAlgebraFunctor f, fun _ _ ↦ rfl, fun _ _ _ _ ↦ HEq.rfl,
    fun B i j U ↦ extendScalarsGradedAlgebra_mul_unit (fSharpCommRing f) X.J
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
      (inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B) i j U,
    fun B U ↦ extendScalarsGradedAlgebra_one_eval (fSharpCommRing f) X.J
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
      (inverseImageGradedAlgebra f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) B) U⟩

end DCAG.Sheaves.GradedAlgebraPullback

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruples.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union

/-!
# Quadruples over the scheme points of an algebraic space

Let `𝒜` be a graded algebra on an algebraic space `X`.  For a scheme `T`, the set `F(T)` of Stacks
084A consists of the quadruples `(d, f, ℒ, ψ)`: an integer `d ≥ 1`, a point `f : T ⟶ X`, an
invertible module `ℒ` on `T` and a homomorphism of graded algebras `ψ` from `f^*𝒜^{(d)}` to the
tensor powers of `ℒ` that is surjective in degree one.  The quadruples are taken up to the
equivalence of Stacks 01NW.

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraPoints`: a graded algebra on each scheme point of `X`.
* `AlgebraicGeometry.Space.GradedAlgebraPoints.F`: the set `F(T)`.
* `AlgebraicGeometry.Space.GradedAlgebraPoints.F.fibre`: the elements of `F(T)` over a point of `X`.
* `AlgebraicGeometry.Space.GradedAlgebraPoints.ofQuasicoherentFamily`: the family that belongs to
  quasi-coherent graded algebras.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A graded algebra on the scheme `T` for each point `f : T ⟶ X`, such as the restrictions `f^*𝒜`
of a graded algebra on `X`. -/
structure GradedAlgebraPoints (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The restriction of the graded algebra to a scheme point of `X`. -/
  algebra (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    SheafOfModules.GradedAlgebra.{u, u}
      (structureRingSheaf ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace)

namespace GradedAlgebraPoints

variable {B S hS} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (r : GradedAlgebraPoints B S hS X)

/-- The pairs `(ℒ, ψ)` of degree `d` over `f : T ⟶ X`: an invertible module `ℒ` on `T` and a
homomorphism of graded algebras `ψ : f^*𝒜^{(d)} ⟶ ⨁ ℒ^{⊗ n}` that is surjective in degree one. -/
abbrev Quadruples (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) (d : ℤ) :=
  Quadruple (𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (r.algebra T f) d

/-- **Stacks 084A.**  The set `F(T)`: the quadruples `(d, f, ℒ, ψ)` on `T` with `d ≥ 1`, up to
equivalence. -/
@[stacks 084A "the values on schemes"]
def F (T : BigFppfOver B S hS) : Type (u + 1) :=
  Σ f : yoneda.obj T ⟶ X,
    Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))

/-- The point of `X` that belongs to an element of `F(T)`. -/
def F.point {T : BigFppfOver B S hS} (ξ : r.F T) : yoneda.obj T ⟶ X := ξ.1

/-- The elements of `F(T)` over a point `f : T ⟶ X`. -/
def F.fibre (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) : Type (u + 1) :=
  Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))

/-- The transport of an element of `F(T)` along an equality of points of `X` is the same element. -/
theorem F.mk_cast (T : BigFppfOver B S hS)
    {f f' : yoneda.obj T ⟶ X} (h : f = f') (q : F.fibre r T f) :
    (⟨f', cast (congrArg (F.fibre r T) h) q⟩ : r.F T) = ⟨f, q⟩ := by
  cases h
  rfl

/-- The family of graded algebras that underlies a family of quasi-coherent graded algebras on the
scheme points of `X`. -/
def ofQuasicoherentFamily
    (alg : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
      SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T)) :
    GradedAlgebraPoints B S hS X where
  algebra T f := situationAlgebra (alg T f)

/-- The graded algebra of `ofQuasicoherentFamily alg` at `f` is the one of `alg T f`. -/
@[simp] theorem ofQuasicoherentFamily_algebra
    (alg : ∀ T : BigFppfOver B S hS, (yoneda.obj T ⟶ X) →
      SheafGradedAlgebra ((BigFppfOver.toScheme B S hS).obj T))
    (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X) :
    (ofQuasicoherentFamily alg).algebra T f = situationAlgebra (alg T f) :=
  rfl

end GradedAlgebraPoints

end AlgebraicGeometry.Space

end

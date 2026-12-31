/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/SystemDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction

/-!
# Derived Hom is exact in its first variable

Let `A` be a commutative ring and let `E` be an object of `D(A)`.  The functor `RHom(-, E)` maps a
distinguished triangle `X ⟶ Y ⟶ Z ⟶ X[1]` to a distinguished triangle
`RHom(Z, E) ⟶ RHom(Y, E) ⟶ RHom(X, E) ⟶ RHom(Z, E)[1]`.

`Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction` proves this for modules in the universe
of the ring.  Here the universe of the modules is independent.

## Main definitions

* `DCAG.DerivedHom.homFunctorOverRing`: the functor `RHom(-, E)`.

## Main results

* `DCAG.DerivedHom.exists_distinguished_derivedHom_overRing`: the statement on triangles.

## References

* [Stacks Project, Tag 0A64](https://stacks.math.columbia.edu/tag/0A64)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated

universe u v w

namespace DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{max u v} A)]
  (E : DerivedCategory (ModuleCat.{max u v} A))

/-- The functor `RHom(-, E)` on `D(A)`.  An abbreviation, so that the lemmas on
`DCAG.DerivedHom.derivedHomAdjunctionOverRing` apply. -/
abbrev homFunctorOverRing :=
  (CategoryTheory.Functor.curry.obj (derivedHomAdjunctionOverRing A).hom).flip.obj E

/-- `RHom(-, E)` on a map, by the functor `RHom(-, E)` for modules in the universe of the lifted
ring. -/
private lemma homFunctorOverRing_map {X Y : (DerivedCategory (ModuleCat.{max u v} A))ᵒᵖ}
    (g : X ⟶ Y) :
    (homFunctorOverRing A E).map g = (derivedScalarEquivalence.{u, v, w} A).functor.map
      ((derivedHomFunctor (derivedHomAdjunctionULift.{u, v} (R := A))
        ((derivedScalarEquivalence A).inverse.obj E)).map
          ((derivedScalarEquivalence A).inverse.map g.unop).op) :=
  congrArg (fun t ↦ (derivedScalarEquivalence.{u, v, w} A).functor.map
    ((derivedHomAdjunctionULift.{u, v} (R := A)).hom.map (Prod.mkHom _ t)))
      ((derivedScalarEquivalence A).inverse.map_id E)

/-- If `X ⟶ Y ⟶ Z ⟶ X[1]` is distinguished, then `RHom(Z, E) ⟶ RHom(Y, E) ⟶ RHom(X, E)` is the start
of a distinguished triangle. -/
lemma exists_distinguished_derivedHom_overRing
    (T : Triangle (DerivedCategory (ModuleCat.{max u v} A))) (hT : T ∈ distTriang _) :
    ∃ δ, Triangle.mk ((homFunctorOverRing A E).map T.mor₂.op)
      ((homFunctorOverRing A E).map T.mor₁.op) δ ∈ distTriang _ := by
  let : (derivedScalarEquivalence A).inverse.CommShift ℤ :=
    inferInstanceAs ((uliftModuleEquivalence A).inverse.mapDerivedCategory.CommShift ℤ)
  let : (derivedScalarEquivalence A).functor.CommShift ℤ :=
    inferInstanceAs ((uliftModuleEquivalence A).functor.mapDerivedCategory.CommShift ℤ)
  have : (derivedScalarEquivalence A).inverse.IsTriangulated :=
    inferInstanceAs (uliftModuleEquivalence A).inverse.mapDerivedCategory.IsTriangulated
  have : (derivedScalarEquivalence A).functor.IsTriangulated :=
    inferInstanceAs (uliftModuleEquivalence A).functor.mapDerivedCategory.IsTriangulated
  let e := derivedScalarEquivalence.{u, v, w} A
  obtain ⟨δ, hδ⟩ := exists_distinguished_derivedHom (derivedHomAdjunctionULift (R := A))
    (e.inverse.obj E) (e.inverse.mapTriangle.obj T) (e.inverse.map_distinguished T hT)
  refine ⟨e.functor.map δ ≫ (e.functor.commShiftIso (1 : ℤ)).hom.app _, ?_⟩
  rw [homFunctorOverRing_map, homFunctorOverRing_map]
  exact e.functor.map_distinguished _ hδ

end DCAG.DerivedHom

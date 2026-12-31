/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/ProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.InDegree

/-!
# Naturality of the derived tensor product on K-flat complexes

For complexes `K` and `N` of `R`-modules with `N` K-flat, the derived tensor product of `K` and `N`
is the total tensor product. This isomorphism is natural in `K` and `N`.

## Main results

* `Dualizing.ProjectionFormula.derivedTensor_comparison_naturality`: the statement above.

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace Dualizing.ProjectionFormula

open CochainComplex CochainComplex.DerivedTensor CochainComplex.KFlat.ScalarBaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

attribute [local instance] HasDerivedCategory.standard

/-- The isomorphism of the derived tensor product with the total tensor product, for a K-flat second
factor, is natural in both factors. -/
lemma derivedTensor_comparison_naturality (R : Type u) [CommRing R]
    {K K' : CochainComplex (ModuleCat.{max u v} R) ℤ} (f : K ⟶ K')
    {N N' : CochainComplex (ModuleCat.{max u v} R) ℤ} (g : N ⟶ N')
    (hN : IsKFlat.{u, v} N) (hN' : IsKFlat.{u, v} N') :
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, v, max u v + 1} R).tensor.map
          (X := (DerivedCategory.Q.obj K, DerivedCategory.Q.obj N))
          (Y := (DerivedCategory.Q.obj K', DerivedCategory.Q.obj N'))
          (DerivedCategory.Q.map f, DerivedCategory.Q.map g) ≫
        (derivedTensorComparison.{u, v} R K' N' hN').hom =
      (derivedTensorComparison.{u, v} R K N hN).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap f g
          (Tor.moduleTensorBifunctor.{u, v} R) (ComplexShape.up ℤ)) := by
  let T := (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, v, max u v + 1} R).tensor
  let E := (DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} R).functor
  let U := (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} R).inverse.mapHomologicalComplex
    (.up ℤ)
  let D := DCAG.DerivedHom.derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)
  let t := (DCAG.DerivedHom.derivedTensorULiftIso.{u, v, max u v + 1} R).hom
  let s (X) := (scalarEquivalenceQObjIso.{u, v} R X).inv
  let c (X Y) := (scalarEquivalenceTensorComplexIso.{u, v} R X Y).hom
  let Q := DerivedCategory.Q (C := ModuleCat.{max u v} (ULift.{v} R))
  have hU {X} (hX : IsKFlat.{u, v} X) : CochainComplex.KFlat (U.obj X) :=
    isKFlat_restrictScalars_of_ringEquiv (ULift.ringEquiv.{u, v} (R := R)) X hX
  have h₁ : CommSq (T.map (X := (_, _)) (Y := (_, _)) (s K, s N))
      (T.map (X := (_, _)) (Y := (_, _)) (DerivedCategory.Q.map f, DerivedCategory.Q.map g))
      (T.map (X := (_, _)) (Y := (_, _)) (E.map (Q.map (U.map f)), E.map (Q.map (U.map g))))
      (T.map (X := (_, _)) (Y := (_, _)) (s K', s N')) := by
    refine ⟨?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg T.map (Prod.ext (scalarEquivalenceQObjIso_inv_naturality.{u, v} R f).symm
      (scalarEquivalenceQObjIso_inv_naturality.{u, v} R g).symm)
  have h₂ : CommSq (t.app (Q.obj (U.obj K), Q.obj (U.obj N))) _ _
      (t.app (Q.obj (U.obj K'), Q.obj (U.obj N'))) :=
    ⟨(t.naturality (X := (_, _)) (Y := (_, _)) (Q.map (U.map f), Q.map (U.map g))).symm⟩
  have h₃ := (CommSq.mk (D.tensorIso_naturality (U.map f) (U.map g) (hU hN) (hU hN')).symm).map E
  have h₄ : CommSq (c K N) _ _ (c K' N') :=
    ⟨(scalarEquivalenceTensorComplexIso_naturality.{u, v} R f g).symm⟩
  exact (h₁.horiz_comp ((h₂.horiz_comp h₃).horiz_comp h₄)).w.symm

end Dualizing.ProjectionFormula

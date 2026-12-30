/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/ProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Homology.SpectralSequence.Tor

/-!
# The projection formula for a ring homomorphism, in the derived category

Let `φ : A →+* B` be a homomorphism of commutative rings, write `i_*` for derived restriction of
scalars `D(B) ⥤ D(A)` and `- ⊗_A^L B` for derived extension of scalars.  For `N` in `D(A)` and
`F` in `D(B)` there is a canonical isomorphism

`i_*(F ⊗_B^L (N ⊗_A^L B)) ≅ i_*F ⊗_A^L N`,

natural in `F` **and** in `N`.  This file proves it, for the derived tensor products of the
canonical tensor--Hom adjunction `DCAG.DerivedHom.derivedHomAdjunctionOverRing` of
[Stacks, Tag 0A63] and for an arbitrary total left derived model of extension of scalars.

## Implementation notes: naturality in `N`

Naturality in `N` is what makes [Stacks, Tag 0E9L] functorial, and it cannot be read off a
resolution chosen separately for each `N`.  Both chain-level halves are available: the
comparison `CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_iso` is natural in the
complex of `A`-modules and `chainProjNatIso` is natural in the complex of `B`-modules.  The
derived tensor comparison is made natural in both representatives by
`derivedTensor_comparison_naturality`, which upgrades the former `..._naturality_left`; the
five legs are then pasted into `derivedProjKFlatChain_naturality`, naturality of the projection
formula at K-flat representatives in the `A`-complex.  The descent to all of `D(A)` is
`ModuleSystemRlimTensor.natIsoOfResolutions`, applied with the K-flat complexes as resolving
class and the functor category `D(B) ⥤ D(A)` as target: a family of isomorphisms on the
resolving class, natural in chain maps between its members, determines an isomorphism of
functors on `D(A)`, so nothing is chosen object by object.

## Implementation notes

The chain-level comparison is
`CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_iso`, which the library already proves
natural in the complex of `A`-modules; the missing half, naturality in the complex of
`B`-modules, is `Dualizing.ProjectionFormula.baseChange_tensor_isoX_naturality_left`, checked on
each antidiagonal summand of the total complex against
`CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso_natural_left`.

Passing to the derived category needs the K-flat comparison of
`CochainComplex.DerivedTensor.derivedTensor_comparison` to be natural in its first
representative; that is `derivedTensor_comparison_naturality_left`, obtained by pasting the
naturality of the scalar transport, of the transported tensor comparison over the lifted ring,
and of the tensor comparison of `DCAG.DerivedHom.DerivedHomData` itself.

The descent from complexes to `D(B)` is `Localization.liftNatIso`: all five comparisons making
up the projection formula are natural in the complex of `B`-modules with no K-flatness
hypothesis on it, so the composite is an isomorphism of functors on cochain complexes and
descends. Only `N` has to be resolved, and
`TotalDerivedExtensionScalars.comparison_isIso_of_kFlat` computes its derived base change on
that resolution.

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace Dualizing.ProjectionFormula

open CochainComplex CochainComplex.DerivedTensor CochainComplex.KFlat.ScalarBaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

attribute [local instance] HasDerivedCategory.standard

/-- Degreewise restriction of scalars along `ULift.ringEquiv.symm`, on cochain complexes. -/
noncomputable abbrev uliftComplexes (R : Type u) [CommRing R] :
    CochainComplex (ModuleCat.{max u v} R) ℤ ⥤
      CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ :=
  (DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} R).inverse.mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- **Naturality in both representatives of the K-flat comparison** for the derived tensor
product of the canonical tensor--Hom adjunction.  Both K-flat factors may move: this is what
makes the projection formula descend to `D(A)` without choosing a resolution. -/
lemma derivedTensor_comparison_naturality (R : Type u) [CommRing R]
    {K K' : CochainComplex (ModuleCat.{max u v} R) ℤ} (f : K ⟶ K')
    {N N' : CochainComplex (ModuleCat.{max u v} R) ℤ} (g : N ⟶ N')
    (hN : IsKFlat.{u, v} N) (hN' : IsKFlat.{u, v} N') :
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, v, max u v + 1} R).tensor.map
          (X := (DerivedCategory.Q.obj K, DerivedCategory.Q.obj N))
          (Y := (DerivedCategory.Q.obj K', DerivedCategory.Q.obj N'))
          (DerivedCategory.Q.map f, DerivedCategory.Q.map g) ≫
        (derivedTensor_comparison.{u, v} R K' N' hN').hom =
      (derivedTensor_comparison.{u, v} R K N hN).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap f g
          (Tor.moduleTensorBifunctor.{u, v} R) (ComplexShape.up ℤ)) := by
  let D := DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, v, max u v + 1} R
  let EF := (DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} R).functor
  let DU := DCAG.DerivedHom.derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)
  let UI := DCAG.DerivedHom.derivedTensorULiftIso.{u, v, max u v + 1} R
  let EC := uliftComplexes.{u, v} R
  let K₀ := EC.obj K
  let K₀' := EC.obj K'
  let N₀ := EC.obj N
  let N₀' := EC.obj N'
  let f₀ : DerivedCategory.Q.obj K₀ ⟶ DerivedCategory.Q.obj K₀' :=
    DerivedCategory.Q.map (EC.map f)
  let g₀ : DerivedCategory.Q.obj N₀ ⟶ DerivedCategory.Q.obj N₀' :=
    DerivedCategory.Q.map (EC.map g)
  have hN₀ : CochainComplex.KFlat N₀ :=
    isKFlat_restrictScalars_of_ringEquiv (ULift.ringEquiv.{u, v} (R := R)) N hN
  have hN₀' : CochainComplex.KFlat N₀' :=
    isKFlat_restrictScalars_of_ringEquiv (ULift.ringEquiv.{u, v} (R := R)) N' hN'
  -- The three legs of the comparison: the scalar transport of the two representatives, the
  -- transported tensor comparison over the lifted ring, and the scalar transport of the total
  -- tensor product.
  have hdef : ∀ (X Y : CochainComplex (ModuleCat.{max u v} R) ℤ) (hY : IsKFlat.{u, v} Y)
      (hY₀ : CochainComplex.KFlat (EC.obj Y)),
      (derivedTensor_comparison.{u, v} R X Y hY).hom =
        D.tensor.map ((scalarEquivalenceQObjIso.{u, v} R X).inv,
            (scalarEquivalenceQObjIso.{u, v} R Y).inv) ≫
          ((UI.hom.app (DerivedCategory.Q.obj (EC.obj X), DerivedCategory.Q.obj (EC.obj Y)) ≫
              EF.map (DU.tensorIso (EC.obj X) (EC.obj Y) hY₀).hom) ≫
            (scalarEquivalenceTensorComplexIso.{u, v} R X Y).hom) := fun _ _ _ _ => rfl
  have hS1 : D.tensor.map
          (X := (DerivedCategory.Q.obj K, DerivedCategory.Q.obj N))
          (Y := (DerivedCategory.Q.obj K', DerivedCategory.Q.obj N'))
          (DerivedCategory.Q.map f, DerivedCategory.Q.map g) ≫
        D.tensor.map ((scalarEquivalenceQObjIso.{u, v} R K').inv,
          (scalarEquivalenceQObjIso.{u, v} R N').inv) =
      D.tensor.map ((scalarEquivalenceQObjIso.{u, v} R K).inv,
          (scalarEquivalenceQObjIso.{u, v} R N).inv) ≫
        D.tensor.map
          (X := (EF.obj (DerivedCategory.Q.obj K₀), EF.obj (DerivedCategory.Q.obj N₀)))
          (Y := (EF.obj (DerivedCategory.Q.obj K₀'), EF.obj (DerivedCategory.Q.obj N₀')))
          (EF.map f₀, EF.map g₀) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg D.tensor.map (Prod.ext ?_ ?_)
    · exact scalarEquivalenceQObjIso_inv_naturality.{u, v} R f
    · exact scalarEquivalenceQObjIso_inv_naturality.{u, v} R g
  have hS2 : D.tensor.map
          (X := (EF.obj (DerivedCategory.Q.obj K₀), EF.obj (DerivedCategory.Q.obj N₀)))
          (Y := (EF.obj (DerivedCategory.Q.obj K₀'), EF.obj (DerivedCategory.Q.obj N₀')))
          (EF.map f₀, EF.map g₀) ≫
        UI.hom.app (DerivedCategory.Q.obj K₀', DerivedCategory.Q.obj N₀') =
      UI.hom.app (DerivedCategory.Q.obj K₀, DerivedCategory.Q.obj N₀) ≫
        EF.map (DU.tensor.map
          (X := (DerivedCategory.Q.obj K₀, DerivedCategory.Q.obj N₀))
          (Y := (DerivedCategory.Q.obj K₀', DerivedCategory.Q.obj N₀'))
          (f₀, g₀)) := by
    have h := UI.hom.naturality
      (show (DerivedCategory.Q.obj K₀, DerivedCategory.Q.obj N₀) ⟶
          (DerivedCategory.Q.obj K₀', DerivedCategory.Q.obj N₀') from (f₀, g₀))
    simpa using h
  have hS3 : EF.map (DU.tensor.map
            (X := (DerivedCategory.Q.obj K₀, DerivedCategory.Q.obj N₀))
            (Y := (DerivedCategory.Q.obj K₀', DerivedCategory.Q.obj N₀'))
            (f₀, g₀)) ≫
        EF.map (DU.tensorIso K₀' N₀' hN₀').hom =
      EF.map (DU.tensorIso K₀ N₀ hN₀).hom ≫
        EF.map (DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap (EC.map f)
          (EC.map g) (Tor.moduleTensorBifunctor.{max u v, 0} (ULift.{v} R)) (ComplexShape.up ℤ))) :=
              by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg EF.map (DU.tensorIso_naturality (EC.map f) (EC.map g) hN₀ hN₀')
  have hS4 : EF.map (DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap (EC.map f)
            (EC.map g) (Tor.moduleTensorBifunctor.{max u v, 0} (ULift.{v} R)) (ComplexShape.up ℤ)))
                ≫
        (scalarEquivalenceTensorComplexIso.{u, v} R K' N').hom =
      (scalarEquivalenceTensorComplexIso.{u, v} R K N).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMap f g
          (Tor.moduleTensorBifunctor.{u, v} R) (ComplexShape.up ℤ)) :=
    scalarEquivalenceTensorComplexIso_naturality.{u, v} R f g
  rw [hdef K N hN hN₀, hdef K' N' hN' hN₀']
  exact (Category.assoc _ _ _).symm.trans
    ((CategoryTheory.eq_whisker hS1 _).trans
      ((Category.assoc _ _ _).trans
        ((CategoryTheory.whisker_eq _
            ((Category.assoc _ _ _).symm.trans
              ((CategoryTheory.eq_whisker (Category.assoc _ _ _).symm _).trans
                ((CategoryTheory.eq_whisker (CategoryTheory.eq_whisker hS2 _) _).trans
                  ((CategoryTheory.eq_whisker (Category.assoc _ _ _) _).trans
                    ((CategoryTheory.eq_whisker (CategoryTheory.whisker_eq _ hS3) _).trans
                      ((CategoryTheory.eq_whisker (Category.assoc _ _ _).symm _).trans
                        ((Category.assoc _ _ _).trans
                          ((CategoryTheory.whisker_eq _ hS4).trans
                            (Category.assoc _ _ _).symm))))))))).trans
          (Category.assoc _ _ _).symm)))

end Dualizing.ProjectionFormula

end

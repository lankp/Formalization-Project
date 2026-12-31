/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/CohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, texts, proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# The two presentations of the cohomology of the structure sheaf over a field

For a scheme $X$ over a field $k$, `AlgebraicGeometry.structureSheafCohomology` is the right derived
functor of the global sections of the pushforward to $\operatorname{Spec} k$, and
`AlgebraicGeometry.cohomologyOverField` is the right derived functor of the global sections on $X$,
with scalars restricted to $k$.

## Main definitions

* `AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverField`: the isomorphism of the two for
  the structure sheaf.

## References

* [Stacks Project, Tag 0BY7](https://stacks.math.columbia.edu/tag/0BY7)
* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If `T` preserves homology, then `Rⁿ(G ⋙ T)` is `Rⁿ G` followed by `T`. -/
private def rightDerivedCompObjIso {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
    (G : C ⥤ D) [G.Additive] (T : D ⥤ E) [T.Additive] [T.PreservesHomology]
    (A : C) (n : ℕ) :
    ((G ⋙ T).rightDerived n).obj A ≅ T.obj ((G.rightDerived n).obj A) :=
  let I := injectiveResolution A
  I.isoRightDerivedObj (G ⋙ T) n ≪≫
    (HomologicalComplex.homologyFunctor E _ n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ T)) _).app I.cocomplex).symm ≪≫
    (((G.mapHomologicalComplex _).obj I.cocomplex).sc n).mapHomologyIso T ≪≫
    T.mapIso (I.isoRightDerivedObj G n).symm

/-- The map from `k` to the global functions on `X`, written with `Scheme.Hom.appTop` and with
`Scheme.Hom.appLE`. -/
private theorem comp_appTop_hom_eq_comp_appLE_hom (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom :=
  congrArg (fun g ↦ ((Scheme.ΓSpecIso (.of k)).inv ≫ g).hom) f.app_eq_appLE

/-- `Hⁿ(X, 𝒪_X)` is the right derived functor of the global sections on `X`, with scalars restricted
to `k`. -/
private def structureSheafCohomologyIsoRestrictScalarsRightDerived (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (n : ℕ) :
    structureSheafCohomology f n ≅
      (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).obj
        (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).obj
          (SheafOfModules.unit X.ringCatSheaf)) :=
  let G : X.Modules ⥤ ModuleCat Γ(X, ⊤) := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  have : G.Additive := evaluationAdditive X
  rightDerivedCompObjIso G
    (ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
    (SheafOfModules.unit X.ringCatSheaf) n

/-- **The two presentations of the cohomology of the structure sheaf of a scheme over a field are
isomorphic.** -/
public def structureSheafCohomologyIsoCohomologyOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (n : ℕ) :
    structureSheafCohomology f n ≅
      cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n :=
  structureSheafCohomologyIsoRestrictScalarsRightDerived k f n ≪≫
    (ModuleCat.restrictScalarsCongr (comp_appTop_hom_eq_comp_appLE_hom k f)).app _

end AlgebraicGeometry

end

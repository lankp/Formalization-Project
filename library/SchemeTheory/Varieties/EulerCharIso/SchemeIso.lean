/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EulerCharIso/SchemeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.AffineSections
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Cohomology on a scheme over a field is invariant under isomorphisms of schemes

Let `f : X ⟶ Y` be an isomorphism of schemes, `Y` a scheme over a field `k` and `M` a sheaf of
modules on `X`. Then `Hⁿ(X, M)` and `Hⁿ(Y, f_* M)` are isomorphic `k`-vector spaces.

## Main definitions

* `DCAG.RightDerivedTransport.rightDerivedRestrictScalarsObjIso`: right derived functors commute
  with restriction of scalars.
* `DCAG.RightDerivedTransport.rightDerivedPrecomposeEquivObjIso`: right derived functors commute
  with precomposition by an equivalence.
* `AlgebraicGeometry.rightDerivedEvaluationTopPushforwardIso`: the isomorphism
  `Hⁿ(X, M) ≅ Hⁿ(Y, f_* M)` over the global functions on `Y`.
* `AlgebraicGeometry.cohomologyOverFieldPushforwardIso`: the isomorphism
  `Hⁿ(X, M) ≅ Hⁿ(Y, f_* M)` over `k`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isEquivalence_pushforward_of_isIso`: the direct image along an
  isomorphism of schemes is an equivalence.
* `DCAG.RightDerivedTransport.isZero_rightDerived_succ_of_preservesHomology`: a functor preserving
  homology has no higher right derived functors.

## References

* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v u w

namespace DCAG.RightDerivedTransport

/-- The right derived functors in positive degrees of an additive functor preserving homology
vanish. -/
theorem isZero_rightDerived_succ_of_preservesHomology {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [HasInjectiveResolutions C] [Abelian D]
    (G : C ⥤ D) [G.Additive] [G.PreservesHomology] (n : ℕ) (A : C) :
    IsZero ((G.rightDerived (n + 1)).obj A) := by
  have hex : (injectiveResolution A).cocomplex.ExactAt (n + 1) := by
    rw [← quasiIsoAt_iff_exactAt (injectiveResolution A).ι (n + 1)
      (CochainComplex.exactAt_succ_single_obj _ _)]
    infer_instance
  refine IsZero.of_iso ?_ ((injectiveResolution A).isoRightDerivedObj G (n + 1))
  refine IsZero.of_iso ?_
    ((G.mapHomologicalComplexHomologyIso (ComplexShape.up ℕ) (n + 1)).app
      (injectiveResolution A).cocomplex)
  exact G.map_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hex)

/-- The isomorphism of `RⁿF(M)`, with scalars restricted along a ring homomorphism, with the value
at `M` of the `n`-th right derived functor of `F` followed by restriction of scalars. -/
def rightDerivedRestrictScalarsObjIso {A : Type w} [Category* A] [Abelian A]
    [HasInjectiveResolutions A] {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
    (F : A ⥤ ModuleCat.{v} S) [hF : F.Additive] (M : A) (n : ℕ) :
    (ModuleCat.restrictScalars φ).obj ((F.rightDerived n).obj M) ≅
      ((F ⋙ ModuleCat.restrictScalars φ).rightDerived n).obj M :=
  ((F.rightDerivedCompIso (ModuleCat.restrictScalars φ) n).app M).symm

/-- For an equivalence `G`, the isomorphism of the value at `A` of the `n`-th right derived functor
of `G ⋙ T` with the value at `G(A)` of that of `T`. -/
def rightDerivedPrecomposeEquivObjIso {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Abelian C] [Abelian D] [Abelian E]
    [HasInjectiveResolutions C] [HasInjectiveResolutions D]
    (G : C ⥤ D) [G.Additive] [G.IsEquivalence] (T : D ⥤ E) [hT : T.Additive] (A : C) (n : ℕ) :
    ((G ⋙ T).rightDerived n).obj A ≅ (T.rightDerived n).obj (G.obj A) :=
  DCAG.RightDerivedComp.objIso G (injectiveResolution A)
    (fun m hm ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
      exact isZero_rightDerived_succ_of_preservesHomology _ _ _) T n

end DCAG.RightDerivedTransport

namespace AlgebraicGeometry

/-- The map on global sections of a composite of morphisms of schemes is the composite of the maps
on global sections. -/
theorem Scheme.Hom.appLE_comp_top {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : (⊤ : X.Opens) ≤ (f ≫ g) ⁻¹ᵁ ⊤) (h' : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ ⊤) :
    (f ≫ g).appLE ⊤ ⊤ h = g.appLE ⊤ ⊤ h' ≫ f.app ⊤ :=
  ((f ≫ g).appLE_eq_app.trans (Scheme.Hom.comp_app f g ⊤)).trans
    (congrArg (· ≫ f.app ⊤) g.appLE_eq_app.symm)

namespace Scheme.Modules

/-- The direct image of modules along an isomorphism of schemes is an equivalence of categories. -/
instance isEquivalence_pushforward_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pushforward f).IsEquivalence :=
  (pushforwardEquivOfIso (asIso f)).isEquivalence_functor

end Scheme.Modules

/-- For a morphism `f : X ⟶ Y` of schemes, the isomorphism of `Hⁿ(X, M)`, with scalars restricted
to the global functions on `Y`, with the value at `M` of the `n`-th right derived functor of the
global sections with scalars restricted in this way. -/
def restrictScalarsRightDerivedEvaluationTopIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (n : ℕ) :=
  DCAG.RightDerivedTransport.rightDerivedRestrictScalarsObjIso
    (A := SheafOfModules X.ringCatSheaf) (S := X.ringCatSheaf.obj.obj (op ⊤))
    (f.app (⊤ : Y.Opens)).hom (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)))
    (hF := evaluationAdditive X) M n

/-- For an isomorphism `f : X ⟶ Y` of schemes, the isomorphism `Hⁿ(X, M) ≅ Hⁿ(Y, f_* M)` of modules
over the global functions on `Y`. -/
def rightDerivedEvaluationTopPushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M : X.Modules) (n : ℕ) :
    (ModuleCat.restrictScalars (f.app (⊤ : Y.Opens)).hom).obj
        (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived n).obj M) ≅
      ((SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens))).rightDerived n).obj
        ((Scheme.Modules.pushforward f).obj M) :=
  restrictScalarsRightDerivedEvaluationTopIso f M n ≪≫
    DCAG.RightDerivedTransport.rightDerivedPrecomposeEquivObjIso (Scheme.Modules.pushforward f)
      (SheafOfModules.evaluation Y.ringCatSheaf (op (⊤ : Y.Opens)))
      (hT := evaluationAdditive Y) M n

/-- **Cohomology is invariant under isomorphisms of schemes over a field**: the isomorphism
`Hⁿ(X, M) ≅ Hⁿ(Y, f_* M)` of `k`-vector spaces for an isomorphism `f : X ⟶ Y` and a structure
morphism `g : Y ⟶ Spec k`. -/
def cohomologyOverFieldPushforwardIso (k : Type u) [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso f] (g : Y ⟶ Spec (.of k)) (M : X.Modules) (n : ℕ) :
    cohomologyOverField k (f ≫ g) M n ≅
      cohomologyOverField k g ((Scheme.Modules.pushforward f).obj M) n :=
  ModuleCat.restrictScalarsComp'App
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom
      (f.app (⊤ : Y.Opens)).hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appLE ⊤ ⊤ (by simp)).hom
      (by
        rw [← CommRingCat.hom_comp, Category.assoc]
        exact congrArg (fun φ ↦ ((Scheme.ΓSpecIso (.of k)).inv ≫ φ).hom)
          (Scheme.Hom.appLE_comp_top f g (by simp) (by simp))) _ ≪≫
    (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ ⊤ (by simp)).hom).mapIso
      (rightDerivedEvaluationTopPushforwardIso f M n)

end AlgebraicGeometry

end

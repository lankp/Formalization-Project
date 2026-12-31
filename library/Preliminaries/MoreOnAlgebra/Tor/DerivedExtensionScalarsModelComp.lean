/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsModelComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Composites of models of derived extension of scalars

Let `f : R →+* A` and `g : A →+* B` be homomorphisms of commutative rings in independent universes.
A model of derived extension of scalars along `f` is a left derived functor of degreewise extension
of scalars. The composite of a model along `f` and a model along `g` is a model along `g ∘ f`, so
the two composites around a commutative square of rings are isomorphic.

## Main definitions

* `DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq`: the comparison of the composite.
* `DCAG.DerivedExtensionScalarsModelComp.compModelIso`: the isomorphism with derived extension of
  scalars along `g ∘ f`.
* `DCAG.DerivedExtensionScalarsModelComp.modelSquareIso`: the isomorphism of the two composites
  around a square.

## Main results

* `DCAG.DerivedExtensionScalarsModelComp.isIso_comparison_app_of_kFlat`: a comparison is an
  isomorphism at K-flat complexes.
* `DCAG.DerivedExtensionScalarsModelComp.isLeftDerivedFunctor_comp`: the composite is a model.
* `DCAG.DerivedExtensionScalarsModelComp.comp_hom_ext`: morphisms into the composite are determined
  by the comparison.

## Implementation notes

The equality `g ∘ f = h` enters only through one `eqToHom` in `compComparisonOfEq`.

## References

* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

namespace DCAG.DerivedExtensionScalarsModelComp

universe u₁ u₂ u₃ v w₁ w₂ w₃

section Model

variable {R : Type u₁} {A : Type u₂} [CommRing R] [CommRing A]
  [HasDerivedCategory.{w₁} (ModuleCat.{max v u₁ u₂} R)]
  [HasDerivedCategory.{w₂} (ModuleCat.{max v u₁ u₂} A)]

/-- The comparison of every model of derived extension of scalars is an isomorphism at a K-flat
complex. -/
theorem isIso_comparison_app_of_kFlat (f : R →+* A)
    (F : DerivedCategory (ModuleCat.{max v u₁ u₂} R) ⥤
      DerivedCategory (ModuleCat.{max v u₁ u₂} A))
    (α : DerivedCategory.Q ⋙ F ⟶ extensionOfScalarsComplexGeneral.{u₁, v, u₂, w₂} f)
    [F.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂} R) (ComplexShape.up ℤ))]
    (P : CochainComplex (ModuleCat.{max v u₁ u₂} R) ℤ)
    (hP : CochainComplex.KFlat.{u₁, max v u₂} P) :
    IsIso (α.app P) := by
  let T := totalDerivedExtensionScalars.{u₁, u₂, v, w₁, w₂} f
  let W := HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂} R) (ComplexShape.up ℤ)
  have hT : IsIso (T.comparison.app P) := T.comparison_isIso_of_kFlat P hP
  have hτ : IsIso (T.functor.leftDerivedLift T.comparison W F α) :=
    (T.functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift T.comparison W F α).1 inferInstance
  rw [← T.functor.leftDerived_fac_app T.comparison W F α P]
  infer_instance

end Model

section Resolution

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{max v u₁} R)]

/-- A natural transformation out of `D(R)` is an isomorphism if it is one at every K-flat complex,
since every object has a K-flat resolution. -/
theorem isIso_of_isIso_app_kFlat {D : Type*} [Category* D]
    {F G : DerivedCategory (ModuleCat.{max v u₁} R) ⥤ D} (t : F ⟶ G)
    (ht : ∀ M : CochainComplex (ModuleCat.{max v u₁} R) ℤ, CochainComplex.KFlat.{u₁, v} M →
      IsIso (t.app (DerivedCategory.Q.obj M))) :
    IsIso t := by
  have key (X : DerivedCategory (ModuleCat.{max v u₁} R)) : IsIso (t.app X) := by
    obtain ⟨P, p, hP, -, hp, -⟩ :=
      CochainComplex.KFlat.exists_kFlat_resolution.{u₁, v} (DerivedCategory.Q.objPreimage X)
    let e : DerivedCategory.Q.obj P ≅ X :=
      asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X
    have := ht P hP
    have h : IsIso (t.app (DerivedCategory.Q.obj P) ≫ G.map e.hom) := inferInstance
    rw [← t.naturality e.hom] at h
    exact (isIso_comp_left_iff _ _).mp h
  exact NatIso.isIso_of_isIso_app _

end Resolution

section Comp

variable {R : Type u₁} {A : Type u₂} {B : Type u₃} [CommRing R] [CommRing A] [CommRing B]

variable [HasDerivedCategory.{w₃} (ModuleCat.{max v u₁ u₂ u₃} B)]

/-- Degreewise extension of scalars along `f` and then along `g`, followed by localization, is
degreewise extension of scalars along `g ∘ f`. -/
def extensionOfScalarsComplexCompIso (f : R →+* A) (g : A →+* B) :
    (ModuleCat.extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        extensionOfScalarsComplexGeneral.{u₂, max v u₁, u₃, w₃} g ≅
      extensionOfScalarsComplexGeneral.{u₁, max v u₂, u₃, w₃} (g.comp f) :=
  isoWhiskerRight
    (Functor.mapHomologicalComplexCompIso
      (ModuleCat.extendScalarsCompLarge.{u₁, u₂, u₃, v} f g).symm (ComplexShape.up ℤ))
    DerivedCategory.Q

variable [HasDerivedCategory.{w₁} (ModuleCat.{max v u₁ u₂ u₃} R)]
  [HasDerivedCategory.{w₂} (ModuleCat.{max v u₁ u₂ u₃} A)]

variable (f : R →+* A) (g : A →+* B)
  (F : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} R) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extensionOfScalarsComplexGeneral.{u₁, max v u₂ u₃, u₂, w₂} f)
  (G : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} B))
  (β : DerivedCategory.Q ⋙ G ⟶ extensionOfScalarsComplexGeneral.{u₂, max v u₁, u₃, w₃} g)

/-- The comparison of the composite `F ⋙ G` with degreewise extension of scalars along `g ∘ f`. -/
def compComparison :
    DerivedCategory.Q ⋙ (F ⋙ G) ⟶
      extensionOfScalarsComplexGeneral.{u₁, max v u₂, u₃, w₃} (g.comp f) :=
  whiskerRight α G ≫
    whiskerLeft ((ModuleCat.extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).mapHomologicalComplex
      (ComplexShape.up ℤ)) β ≫
    (extensionOfScalarsComplexCompIso.{u₁, u₂, u₃, v, w₃} f g).hom

/-- The comparison `compComparison` at a complex. -/
theorem compComparison_app (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ) :
    (compComparison f g F α G β).app P =
      G.map (α.app P) ≫
        β.app (((ModuleCat.extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
        (extensionOfScalarsComplexCompIso.{u₁, u₂, u₃, v, w₃} f g).hom.app P :=
  rfl

variable [hFld : F.IsLeftDerivedFunctor α
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ))]
  [hGld : G.IsLeftDerivedFunctor β
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} A) (ComplexShape.up ℤ))]

/-- The comparison `compComparison` is an isomorphism at a K-flat complex, since extension of
scalars preserves K-flatness. -/
theorem isIso_compComparison_app_of_kFlat
    (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ)
    (hP : CochainComplex.KFlat.{u₁, max v u₂ u₃} P) :
    IsIso ((compComparison f g F α G β).app P) := by
  have h1 : IsIso (α.app P) :=
    @isIso_comparison_app_of_kFlat.{u₁, u₂, max v u₃, w₁, w₂} R A _ _ _ _ f F α hFld P hP
  have h2 : IsIso (β.app (((ModuleCat.extendScalars.{u₁, u₂, max v u₁ u₂ u₃}
      f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :=
    @isIso_comparison_app_of_kFlat.{u₂, u₃, max v u₁, w₂, w₃} A B _ _ _ _ g G β hGld _
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u₁, u₂, max v u₃} f P hP)
  rw [compComparison_app]
  exact IsIso.comp_isIso' (G.mapIso (asIso (α.app P))).isIso_hom
    (IsIso.comp_isIso' h2 inferInstance)

/-- The comparison `compComparison` for a ring homomorphism `h` equal to `g ∘ f`. -/
def compComparisonOfEq (h : R →+* B) (hfg : g.comp f = h) :
    DerivedCategory.Q ⋙ (F ⋙ G) ⟶
      extensionOfScalarsComplexGeneral.{u₁, max v u₂, u₃, w₃} h :=
  compComparison f g F α G β ≫
    eqToHom (congrArg (fun φ ↦ extensionOfScalarsComplexGeneral.{u₁, max v u₂, u₃, w₃} φ) hfg)

/-- The comparison `compComparisonOfEq` is an isomorphism at a K-flat complex. -/
theorem isIso_compComparisonOfEq_app_of_kFlat (h : R →+* B) (hfg : g.comp f = h)
    (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ)
    (hP : CochainComplex.KFlat.{u₁, max v u₂ u₃} P) :
    IsIso ((compComparisonOfEq f g F α G β h hfg).app P) := by
  subst hfg
  simpa [compComparisonOfEq] using isIso_compComparison_app_of_kFlat f g F α G β P hP

/-- The morphism from `F ⋙ G` to derived extension of scalars along `h = g ∘ f` given by the
universal property. -/
def compHom (h : R →+* B) (hfg : g.comp f = h) :
    F ⋙ G ⟶ (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).functor :=
  (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).functor.leftDerivedLift
    (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ)) _
    (compComparisonOfEq f g F α G β h hfg)

omit hFld hGld in
/-- The morphism `compHom` is compatible with the comparisons. -/
theorem compHom_app_comp_comparison (h : R →+* B) (hfg : g.comp f = h)
    (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ) :
    (compHom f g F α G β h hfg).app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison.app P =
      (compComparisonOfEq f g F α G β h hfg).app P :=
  (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).functor.leftDerived_fac_app
    (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ)) _
    (compComparisonOfEq f g F α G β h hfg) P

/-- The morphism `compHom` is an isomorphism, since it is one at K-flat complexes. -/
instance isIso_compHom (h : R →+* B) (hfg : g.comp f = h) :
    IsIso (compHom f g F α G β h hfg) := by
  refine isIso_of_isIso_app_kFlat.{u₁, max v u₂ u₃, w₁} _ fun P hP ↦ ?_
  have hT : IsIso ((totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison.app P) :=
    (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison_isIso_of_kFlat P hP
  have hcomp : IsIso ((compHom f g F α G β h hfg).app (DerivedCategory.Q.obj P) ≫
      (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison.app P) := by
    rw [compHom_app_comp_comparison]
    exact isIso_compComparisonOfEq_app_of_kFlat f g F α G β h hfg P hP
  exact IsIso.of_isIso_comp_right _
    ((totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison.app P)

/-- The composite of models along `f` and `g` is derived extension of scalars along `h = g ∘ f`. -/
def compModelIso (h : R →+* B) (hfg : g.comp f = h) :
    F ⋙ G ≅ (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).functor :=
  asIso (compHom f g F α G β h hfg)

/-- The isomorphism `compModelIso` is compatible with the comparisons. -/
theorem compModelIso_hom_app_comp_comparison (h : R →+* B) (hfg : g.comp f = h)
    (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ) :
    (compModelIso f g F α G β h hfg).hom.app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison.app P =
      (compComparisonOfEq f g F α G β h hfg).app P :=
  compHom_app_comp_comparison f g F α G β h hfg P

/-- The composite of models along `f` and `g`, with the comparison `compComparisonOfEq`, is a model
along `h = g ∘ f`. -/
theorem isLeftDerivedFunctor_comp (h : R →+* B) (hfg : g.comp f = h) :
    (F ⋙ G).IsLeftDerivedFunctor (compComparisonOfEq f g F α G β h hfg)
      (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ)) :=
  (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).functor
    (totalDerivedExtensionScalars.{u₁, u₃, max v u₂, w₁, w₃} h).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ))
    (F ⋙ G) (compComparisonOfEq f g F α G β h hfg)).2
    (isIso_compHom f g F α G β h hfg)

/-- Two morphisms into the composite of two models are equal if they agree after the comparison
`compComparisonOfEq` at every complex. -/
theorem comp_hom_ext (h : R →+* B) (hfg : g.comp f = h)
    (H : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} R) ⥤
      DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} B))
    (γ₁ γ₂ : H ⟶ F ⋙ G)
    (hγ : ∀ P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ,
      γ₁.app (DerivedCategory.Q.obj P) ≫ (compComparisonOfEq f g F α G β h hfg).app P =
        γ₂.app (DerivedCategory.Q.obj P) ≫ (compComparisonOfEq f g F α G β h hfg).app P) :
    γ₁ = γ₂ := by
  have := isLeftDerivedFunctor_comp f g F α G β h hfg
  refine Functor.leftDerived_ext (F ⋙ G) (compComparisonOfEq f g F α G β h hfg)
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ))
    H γ₁ γ₂ ?_
  ext P
  exact hγ P

end Comp

section Square

variable {R : Type u₁} {A : Type u₂} {A' : Type u₃} {B : Type max u₂ u₃}
  [CommRing R] [CommRing A] [CommRing A'] [CommRing B]
  [HasDerivedCategory.{w₁} (ModuleCat.{max v u₁ u₂ u₃} R)]
  [HasDerivedCategory.{w₂} (ModuleCat.{max v u₁ u₂ u₃} A)]
  [HasDerivedCategory.{w₃} (ModuleCat.{max v u₁ u₂ u₃} A')]
  [HasDerivedCategory.{w₁} (ModuleCat.{max v u₁ u₂ u₃} B)]

variable (f : R →+* A) (g : A →+* B) (f' : R →+* A') (g' : A' →+* B)
  (h : R →+* B) (hfg : g.comp f = h) (hfg' : g'.comp f' = h)
  (F : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} R) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extensionOfScalarsComplexGeneral.{u₁, max v u₂ u₃, u₂, w₂} f)
  (G : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} B))
  (β : DerivedCategory.Q ⋙ G ⟶
    extensionOfScalarsComplexGeneral.{u₂, max v u₁ u₃, max u₂ u₃, w₁} g)
  (F' : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} R) ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A'))
  (α' : DerivedCategory.Q ⋙ F' ⟶ extensionOfScalarsComplexGeneral.{u₁, max v u₂ u₃, u₃, w₃} f')
  (G' : DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} A') ⥤
    DerivedCategory (ModuleCat.{max v u₁ u₂ u₃} B))
  (β' : DerivedCategory.Q ⋙ G' ⟶
    extensionOfScalarsComplexGeneral.{u₃, max v u₁ u₂, max u₂ u₃, w₁} g')

variable [hF : F.IsLeftDerivedFunctor α
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ))]
  [hG : G.IsLeftDerivedFunctor β
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} A) (ComplexShape.up ℤ))]
  [hF' : F'.IsLeftDerivedFunctor α'
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} R) (ComplexShape.up ℤ))]
  [hG' : G'.IsLeftDerivedFunctor β'
    (HomologicalComplex.quasiIso (ModuleCat.{max v u₁ u₂ u₃} A') (ComplexShape.up ℤ))]

include hfg hfg' hF hG hF' hG' in
/-- For a commutative square of ring homomorphisms, `g ∘ f = h = g' ∘ f'`, the two composites of
models are isomorphic. -/
def modelSquareIso : F ⋙ G ≅ F' ⋙ G' :=
  compModelIso.{u₁, u₂, max u₂ u₃, max v u₃, w₁, w₂, w₁} f g F α G β h hfg ≪≫
    (compModelIso.{u₁, u₃, max u₂ u₃, max v u₂, w₁, w₃, w₁} f' g' F' α' G' β' h hfg').symm

include hfg hfg' hF hG hF' hG' in
/-- The isomorphism `modelSquareIso` is compatible with the comparisons of the two composites. -/
theorem modelSquareIso_hom_app_comp_comparison
    (P : CochainComplex (ModuleCat.{max v u₁ u₂ u₃} R) ℤ) :
    (modelSquareIso f g f' g' h hfg hfg' F α G β F' α' G' β').hom.app
          (DerivedCategory.Q.obj P) ≫
        (compComparisonOfEq.{u₁, u₃, max u₂ u₃, max v u₂, w₁, w₃, w₁}
          f' g' F' α' G' β' h hfg').app P =
      (compComparisonOfEq.{u₁, u₂, max u₂ u₃, max v u₃, w₁, w₂, w₁}
        f g F α G β h hfg).app P := by
  rw [← compModelIso_hom_app_comp_comparison.{u₁, u₃, max u₂ u₃, max v u₂, w₁, w₃, w₁}
      f' g' F' α' G' β' h hfg' P,
    ← compModelIso_hom_app_comp_comparison.{u₁, u₂, max u₂ u₃, max v u₃, w₁, w₂, w₁}
      f g F α G β h hfg P]
  dsimp only [modelSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [Category.assoc, ← Category.assoc
    ((compModelIso.{u₁, u₃, max u₂ u₃, max v u₂, w₁, w₃, w₁}
      f' g' F' α' G' β' h hfg').inv.app _), ← NatTrans.comp_app,
    Iso.inv_hom_id, NatTrans.id_app, Category.id_comp]

end Square

end DCAG.DerivedExtensionScalarsModelComp

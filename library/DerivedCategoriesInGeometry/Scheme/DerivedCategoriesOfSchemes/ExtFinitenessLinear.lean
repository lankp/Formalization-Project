/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/ExtFinitenessLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sites.Cohomology.Localization.DerivedDirectImageAndRestriction
public import Preliminaries.MoreOnAlgebra.DerivedCategory.KInjectiveProducts
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Pushforward
public import SchemeTheory.FunctorsAndMorphisms.CoherentModuleFunctors.EquivalenceOverBase
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# Linearity of the derived internal Hom and of derived global sections

Let `X` be a scheme over `Spec A`. The functors `R𝓗om(K, -)` and `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` carry
multiplication by an element of `A` to multiplication by that element.

## Main results

* `AlgebraicGeometry.derivedSheafHomFunctor_map_smul_id`: the case of `R𝓗om(K, -)`.
* `AlgebraicGeometry.globalSectionsOver_linear`: `Γ(X, -)` is `A`-linear.
* `AlgebraicGeometry.derivedGlobalSectionsOver_map_smul_id`: the case of `RΓ(X, -)`.

## References

* [Stacks Project, Tag 0D0D](https://stacks.math.columbia.edu/tag/0D0D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Two scalar actions agreeing on a derived category -/

/-- Two scalars with the same central endomorphism of a category act in the same way on every
morphism. -/
private theorem smul_eq_of_toCatCenter_eq_of_cat {R S : Type*} [Ring R] [Ring S]
    {C : Type*} [Category C] [Preadditive C] [Linear R C] [Linear S C] {a : R} {b : S}
    (h : Linear.toCatCenter R C a = Linear.toCatCenter S C b) {Y Z : C} (g : Y ⟶ Z) :
    a • g = b • g := by
  rw [← Category.id_comp g, ← Linear.smul_comp, ← Linear.smul_comp,
    Linear.smul_id_eq_toCatCenter_app, Linear.smul_id_eq_toCatCenter_app, h]

/-- Two scalars with the same central endomorphism of an abelian category act in the same way on
every morphism of its derived category. -/
theorem smul_eq_of_toCatCenter_eq {R S : Type*} [Ring R] [Ring S]
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] [Linear R C] [Linear S C]
    (a : R) (b : S) (h : Linear.toCatCenter R C a = Linear.toCatCenter S C b)
    {Y Z : DerivedCategory C} (g : Y ⟶ Z) : a • g = b • g := by
  have hcenter : Linear.toCatCenter R (DerivedCategory C) a =
      Linear.toCatCenter S (DerivedCategory C) b := by
    apply CatCenter.ext_of_localization DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    intro L
    change a • 𝟙 (DerivedCategory.Q.obj L) = b • 𝟙 (DerivedCategory.Q.obj L)
    calc a • 𝟙 (DerivedCategory.Q.obj L)
        = DerivedCategory.Q.map (a • 𝟙 L) := by
          rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
      _ = DerivedCategory.Q.map (b • 𝟙 L) :=
          congrArg DerivedCategory.Q.map
            (HomologicalComplex.hom_ext _ _ fun _ ↦ smul_eq_of_toCatCenter_eq_of_cat h _)
      _ = b • 𝟙 (DerivedCategory.Q.obj L) := by
          rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  exact smul_eq_of_toCatCenter_eq_of_cat hcenter g

/-! ### The base scalar as a global section of the structure sheaf -/

variable {A : Type u} [CommRing A] (X : Over (Spec (CommRingCat.of A)))

/-- The images of an element of `A` in the sections of `𝒪_X`, as a compatible family. -/
def baseSectionFamily (a : A) : (X.left.ringCatSheaf.obj ⋙ forget RingCat).sections where
  val U := baseRingToSections A X U a
  property {U V} i := by
    have h : X.left.ringCatSheaf.obj.map U.unop.leTop.op ≫
        X.left.ringCatSheaf.obj.map i = X.left.ringCatSheaf.obj.map V.unop.leTop.op :=
      (X.left.ringCatSheaf.obj.map_comp _ _).symm
    exact congrArg (fun r ↦ (RingCat.Hom.hom r)
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ X.hom.appTop).hom a)) h

/-- The central endomorphism of the category of `𝒪_X`-modules given by an element of `A`. -/
abbrev baseCatCenter (a : A) : CatCenter X.left.Modules :=
  DCAG.SheafOfModules.globalSectionToEnd X.left.ringCatSheaf (baseSectionFamily X a)

/-- The modules on a scheme form a linear category over its centre. -/
@[instance_reducible]
def Scheme.Modules.linearCatCenter (Y : Scheme.{u}) : Linear (CatCenter Y.Modules) Y.Modules :=
  Linear.ofRingMorphism (RingHom.id _)

/-- An element of `A` acts on `𝒪_X`-modules by multiplication by its images in the sections of
`𝒪_X`. -/
theorem toCatCenter_eq_globalSectionToEnd (a : A) :
    letI : Linear A X.left.Modules := modulesLinear A X
    letI := Scheme.Modules.linearCatCenter X.left
    Linear.toCatCenter A X.left.Modules a =
      Linear.toCatCenter (CatCenter X.left.Modules) X.left.Modules (baseCatCenter X a) := by
  let : Linear A X.left.Modules := modulesLinear A X
  let := Scheme.Modules.linearCatCenter X.left
  refine CatCenter.ext _ _ fun M ↦ ?_
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext x
  rfl

/-! ### The derived internal Hom is linear over the base ring -/

/-- The functor `R𝓗om(K, -)` on `D(𝒪_X)`. -/
def derivedSheafHomFunctor (K : DerivedCategory X.left.Modules) :
    DerivedCategory X.left.Modules ⥤ DerivedCategory X.left.Modules :=
  (DCAG.SheafOfModules.derivedSheafHom X.left.sheaf).obj (op K)

/-- The functor `R𝓗om(K, -)` carries multiplication by `a ∈ A` to multiplication by `a`. -/
theorem derivedSheafHomFunctor_map_smul_id (K M : DerivedCategory X.left.Modules) (a : A) :
    letI : Linear A X.left.Modules := modulesLinear A X
    (derivedSheafHomFunctor X K).map (a • 𝟙 M) =
      a • 𝟙 ((derivedSheafHomFunctor X K).obj M) := by
  let : Linear A X.left.Modules := modulesLinear A X
  let := Scheme.Modules.linearCatCenter X.left
  have hD : ∀ {Y Z : DerivedCategory X.left.Modules} (g : Y ⟶ Z),
      a • g = baseCatCenter X a • g := fun {_ _} g ↦
    smul_eq_of_toCatCenter_eq a (baseCatCenter X a) (toCatCenter_eq_globalSectionToEnd X a) g
  calc (derivedSheafHomFunctor X K).map (a • 𝟙 M)
      = (derivedSheafHomFunctor X K).map (baseCatCenter X a • 𝟙 M) := congrArg _ (hD (𝟙 M))
    _ = baseCatCenter X a • 𝟙 ((derivedSheafHomFunctor X K).obj M) :=
        AlgebraicGeometry.RingedSite.derivedSheafHom_map_globalSectionToEnd
          (DCAG.SheafOfModules.ringedSite X.left.sheaf) (baseSectionFamily X a) K M
    _ = a • 𝟙 ((derivedSheafHomFunctor X K).obj M) := (hD (𝟙 _)).symm

/-! ### Global sections over the base ring are linear -/

/-- The functor of global sections of `𝒪_X`-modules, with values in `A`-modules, is `A`-linear. -/
theorem globalSectionsOver_linear :
    letI : Linear A X.left.Modules := modulesLinear A X
    (globalSectionsOver X.hom).Linear A := by
  let : Linear A X.left.Modules := modulesLinear A X
  constructor
  intro M N g a
  apply ModuleCat.hom_ext
  ext x
  change (g.val.app (op ⊤)).hom
      (baseRingToSections A X (op ⊤) a • (show M.val.obj (op ⊤) from x)) = _
  exact (map_smul _ _ _).trans (congrArg (· • g.val.app (op ⊤) x)
    (AlgebraicGeometry.CoherentModuleFunctors.baseRingToSections_top ..))

/-- The functor `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` carries multiplication by `a ∈ A` to multiplication by
`a`. -/
theorem derivedGlobalSectionsOver_map_smul_id (a : A) (E : DerivedCategory X.left.Modules) :
    letI : Linear A X.left.Modules := modulesLinear A X
    (derivedGlobalSectionsOver X.hom).map (a • 𝟙 E) =
      a • 𝟙 ((derivedGlobalSectionsOver X.hom).obj E) := by
  let : Linear A X.left.Modules := modulesLinear A X
  let := globalSectionsOver_linear X
  have hunder : ∀ N : X.left.Modules, (globalSectionsOver X.hom).map (a • 𝟙 N) =
      a • 𝟙 ((globalSectionsOver X.hom).obj N) := fun N ↦ by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  exact DCAG.SemilinearFunctor.map_smul_id_rightDerived (R := A) (S := A)
    (H₁ := HomotopyCategory X.left.Modules (ComplexShape.up ℤ))
    (D₁ := DerivedCategory X.left.Modules) (D₂ := DerivedCategory (ModuleCat.{u} A))
    (G := homotopyGlobalSectionsOver X.hom) (L := DerivedCategory.Qh)
    (derivedGlobalSectionsOver X.hom) (derivedGlobalSectionsOverUnit X.hom)
    (HomotopyCategory.quasiIso X.left.Modules (ComplexShape.up ℤ)) a a
    (fun M ↦ DCAG.SemilinearFunctor.map_smul_id_comp (R := A) (S := A)
      ((globalSectionsOver X.hom).mapHomotopyCategory (ComplexShape.up ℤ))
      DerivedCategory.Qh a a
      (fun N ↦ DCAG.SemilinearFunctor.map_smul_id_mapHomotopyCategory (R := A) (S := A)
        (globalSectionsOver X.hom) a a hunder (ComplexShape.up ℤ) N) M) E

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/RestrictionOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveLocalization
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of modules to a localized site: K-injectives and the derived adjunction

Let `(C, J)` be a site, `R` a sheaf of rings on it and `U` an object of `C`. Restriction along
`Over.forget U` sends a sheaf of `R`-modules to a sheaf of `R.over U`-modules on the localized
site `C/U`; it is Mathlib's `SheafOfModules.overFunctor R U`, and its left adjoint is extension
by zero `j_{U!} = SheafOfModules.pullback (𝟙 (R.over U))`, whose exactness is Stacks 03DJ.

Two consequences of that adjunction are proved here.

The first is that restriction carries K-injective complexes to K-injective complexes: the
adjoint criterion for K-injectivity (Stacks 08BJ) applies with `v = j_{U!}` the exact left
adjoint and `u` the restriction, because exactness of `j_{U!}` makes it carry acyclic complexes
to acyclic complexes.

The second is the derived form of the adjunction itself. On a ringed site both `j_{U!}` and
restriction are exact, so each descends to the unbounded derived category, and the degreewise
adjunction between the induced functors on cochain complexes localizes to an adjunction
`Rj_{U!} ⊣ Rrestriction`. The unit and counit are therefore the images of the underived ones
under the localization comparisons, which is what makes this *the* canonical derived
adjunction rather than one of several.

Exactness of restriction is the one point needing an argument. Left exactness is
`SheafOfModules.preservesFiniteLimits_pushforward`, which holds for the direct image along any
continuous functor. Right exactness is proved on sections: an epimorphism of sheaves of modules
is locally surjective, local surjectivity is preserved by whiskering along `(Over.forget U).op`,
and a locally surjective morphism of sheaves is an epimorphism; a left exact additive functor
between abelian categories preserving epimorphisms preserves homology and so is right exact.

## Main results

* `DCAG.Cohomology.Localization.isKInjective_over`: restriction to the slice site over `U`
  preserves K-injective cochain complexes of sheaves of modules.
* `DCAG.Cohomology.Localization.restriction_exact`: restriction to the slice site over an
  object of a ringed site is exact.

## Implementation notes

K-injectivity of the restriction is stated for an arbitrary sheaf of rings, with no
commutativity and no sheafification hypotheses: the exact left adjoint argument needs none of
them. The derived adjunction is stated for a ringed site with its structure sheaf, module
sections and site all in one universe, because exactness of restriction is proved through local
surjectivity of `AddCommGrpCat`-valued sheaves, and sheafification there is available only once
the sections are large enough to contain the site.

No new functor is introduced. `j_{U!}` is `SheafOfModules.pullback` for `Over.forget U` with the
identity map of the restricted sheaf of rings, and restriction is `SheafOfModules.overFunctor`,
exactly as in Stacks 03DI.

`sectionsRestrictionIso` is the underived comparison of sections that Stacks 0D6F derives; the
derived statement itself is not here, because it needs functorial K-injective resolutions in a
Grothendieck abelian category (Stacks 079P), which this branch does not have.

## References

* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 08FJ](https://stacks.math.columbia.edu/tag/08FJ)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

namespace DCAG.Cohomology.Localization

universe u v u₁ u₂ v₁ v₂

/-- Restriction of sheaves of modules to a slice site is additive. Stated here because
`SheafOfModules.overFunctor` is a `def`, which instance search does not unfold, so neither
`DCAG.AlgebraicGeometry.RestrictionExact.additive_pushforward` nor
`SheafOfModules.instAdditiveOverFunctor` applies to it as stated. -/
instance additive_overFunctor {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (U : C) :
    (SheafOfModules.overFunctor.{v} R U).Additive :=
  inferInstanceAs (SheafOfModules.pushforward.{v}
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).Additive

/-- **Stacks 08FI.** Restriction to the slice site over an object preserves K-injective
complexes of sheaves of modules. Extension by zero is an exact left adjoint of the restriction,
so the adjoint criterion for K-injectivity applies. -/
@[stacks 08FI, instance]
theorem isKInjective_over {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (U : C)
    (I : CochainComplex (SheafOfModules.{u} R) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((SheafOfModules.overFunctor.{u} R U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  let F := SheafOfModules.overFunctor.{u} R U
  let G := SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  have hG := (exactFunctor_iff G).mp
    (DCAG.Sites.ExtensionByZero.extensionByZero_exact J R U)
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : PreservesFiniteLimits G := hG.1
  have : PreservesFiniteColimits G := hG.2
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact F G
    (SheafOfModules.pullbackPushforwardAdjunction (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) I

/-- A functor on the homotopy category of a Grothendieck abelian category has
an unbounded right derived functor, computed on functorial K-injective resolutions. -/
@[sga "4 XVII 4.1.2" "partial"]
noncomputable instance hasRightDerivedFunctorOfGrothendieck
    (A : Type u₁) [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian A]
    {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v₁, v₂,
      0, u₁, u₂, 0}
      F (fun K => ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion A).app K,
        inferInstance, inferInstance⟩)).1
  infer_instance

section RingedSite

/-- Extension by zero of modules on a ringed site is additive, being a left adjoint between
additive categories. -/
noncomputable instance additive_extensionByZero (X : RingedSite.{u, u, u}) (U : X.C) :
    (SheafOfModules.pullback.{u} (F := Over.forget U)
      (𝟙 (((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).over U))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Extension by zero of modules on a ringed site preserves finite colimits, being the right
exact half of Stacks 03DJ. -/
noncomputable instance preservesFiniteColimits_extensionByZero
    (X : RingedSite.{u, u, u}) (U : X.C) :
    PreservesFiniteColimits (SheafOfModules.pullback.{u} (F := Over.forget U)
      (𝟙 (((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).over U))) :=
  ((exactFunctor_iff _).mp
    (DCAG.Sites.ExtensionByZero.extensionByZero_exact X.J
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U)).2

/-- Restriction to the slice site over `U` is exact, for sheaves of modules whose sections are
large enough to contain the site. Left exactness is the direct image part of Stacks 04BD (2);
right exactness is local surjectivity of an epimorphism, transported by whiskering along
`(Over.forget U).op`. -/
private theorem restriction_exact_of_univLE [UnivLE.{max u v, v}]
    (X : RingedSite.{u, u, u}) (U : X.C) :
    exactFunctor _ _
      (SheafOfModules.overFunctor.{v} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) := by
  let R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  have hSheafify : ∀ {D : Type u} [Category.{u} D] (K : GrothendieckTopology D),
      HasSheafify K AddCommGrpCat.{v} ∧ K.WEqualsLocallyBijective AddCommGrpCat.{v} := fun K =>
    ⟨GrothendieckTopology.hasSheafify_addCommGrpCat.{v, u, u} K,
      SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{v, u, u} K⟩
  obtain ⟨_, _⟩ := hSheafify X.J
  obtain ⟨_, _⟩ := hSheafify (X.J.over U)
  let F := SheafOfModules.overFunctor.{v} R U
  have hLim : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.pushforward.{v}
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))))
  have hCol : PreservesFiniteColimits F := by
    have : Functor.PreservesEpimorphisms F := ⟨fun {A B} f hf => by
      have : Epi f := hf
      have hlocal : Presheaf.IsLocallySurjective X.J
          ((SheafOfModules.toSheaf R).map f).hom := by
        have : Epi ((SheafOfModules.toSheaf R).map f) :=
          preserves_epi_of_preservesColimit (SheafOfModules.toSheaf R) f
        exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat
          ((SheafOfModules.toSheaf R).map f)).mpr inferInstance
      have hOver : Presheaf.IsLocallySurjective (X.J.over U)
          ((SheafOfModules.toSheaf (R.over U)).map (F.map f)).hom :=
        Presheaf.isLocallySurjective_whisker
          (J := X.J.over U) (K := X.J) (H := Over.forget U)
          ((SheafOfModules.toSheaf R).map f).hom
      let T := SheafOfModules.toSheaf (R.over U)
      exact T.epi_of_epi_map
        ((Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat (T.map (F.map f))).mp hOver)⟩
    have : F.PreservesHomology :=
      Functor.preservesHomology_of_preservesEpis_and_kernels F
    have : ∀ {A B : SheafOfModules R} (f : A ⟶ B),
        PreservesColimit (parallelPair f 0) F := fun f =>
          Functor.PreservesHomology.preservesCokernel F f
    exact Functor.preservesFiniteColimits_of_preservesCokernels F
  exact (exactFunctor_iff F).2 ⟨hLim, hCol⟩

/-- Restriction to the slice site over an object of a ringed site is exact. -/
theorem restriction_exact (X : RingedSite.{u, u, u}) (U : X.C) :
    exactFunctor _ _
      (SheafOfModules.overFunctor.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  restriction_exact_of_univLE X U

/-- Restriction to the slice site over an object of a ringed site preserves finite limits. -/
noncomputable instance preservesFiniteLimits_restriction
    (X : RingedSite.{u, u, u}) (U : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  ((exactFunctor_iff _).mp (restriction_exact X U)).1

/-- Restriction to the slice site over an object of a ringed site preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_restriction
    (X : RingedSite.{u, u, u}) (U : X.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  ((exactFunctor_iff _).mp (restriction_exact X U)).2

/-- Sections of a sheaf of modules over an object of a ringed site, with the module structure
forgotten. -/
noncomputable abbrev sectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (Opposite.op U) ⋙
    forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (Opposite.op U)))
      AddCommGrpCat.{u}

/-- Taking sections over an object is an additive functor. -/
instance additive_sectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C) :
    (sectionsOverObject X U).Additive where
  map_add := rfl

/-- The sections functor on complexes, followed by localization. -/
noncomputable abbrev homotopySectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C)
    [HasDerivedCategory AddCommGrpCat.{u}] :
    HomotopyCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ) ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (sectionsOverObject X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- Unbounded derived sections over `U`. -/
noncomputable abbrev derivedSectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C)
    [HasDerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    [HasDerivedCategory AddCommGrpCat.{u}] :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (homotopySectionsOverObject X U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

end RingedSite

end DCAG.Cohomology.Localization

end

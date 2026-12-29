/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicSheaves
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
import Preliminaries.Tags.StacksAttribute

/-!
# A totally acyclic sheaf of modules is acyclic for global sections

Let `(C, J)` be a small site and `O` a sheaf of rings on it. A sheaf of `O`-modules whose
underlying abelian sheaf is totally acyclic in the sense of Stacks 072Y — its cohomology over
every sheaf of sets vanishes in positive degrees — is right acyclic for the global sections
functor `Γ(C, -)` of Stacks 071H. This is part (3) of Stacks 0731.

The proof is the one the source gives: part (3) is the special case of total acyclicity at
`K = e`, the final object of the topos. Concretely, global sections of abelian sheaves are
corepresented by the constant sheaf on `ℤ` (`ModuleSheafCohomology.globalSectionsRepresentation`),
and that constant sheaf is the free abelian sheaf on the final presheaf of sets, so total
acyclicity gives vanishing of `Ext^{n+1}` out of it; `Ext` out of a fixed object is the right
derived functor of the corepresented functor, so the higher derived functors of
`Γ(C, -)` on the underlying abelian sheaf vanish. Stacks 03FD transports that vanishing from
the underlying abelian sheaf to the sheaf of modules, and
`globalSectionsUnderlyingIso` identifies the module-valued global sections of 071H with the
abelian-group-valued ones, so the vanishing is vanishing of `R^{n+1} Γ` in modules. Finally
right acyclicity of a left exact functor is exactly vanishing of its higher right derived
functors (Stacks 015C).

## Main results

* `DCAG.Cohomology.rightAcyclic_iff_isZero_rightDerived`: right acyclicity of an object for a
  left exact functor is vanishing of all its higher `ℕ`-indexed right derived functors there.
* `DCAG.Cohomology.rightDerived_comp_iso_of_preservesHomology`: postcomposing with a
  homology-preserving functor commutes with right derived functors, object by object.

## Implementation notes

Global sections of a sheaf of modules are a limit over the site, computed sectionwise; that is
the content of `moduleSectionsConeIsLimit`, and it is what makes
`globalSectionsUnderlyingIso` an isomorphism and the global sections functor left exact.

The universe of the `Ext`-groups witnessing total acyclicity is independent of the universe of
the sheaves, as it is in `DCAG.Cohomology.IsTotallyAcyclic`; it is changed to the sheaf
universe with `Abelian.Ext.chgUniv` where the derived-functor comparison needs it.

Stating `Functor.rightAcyclic` requires a `HasRightDerivedFunctor` instance, and that is proved
here rather than assumed: `SheafOfModules.{u} R` on a small site is Grothendieck abelian, hence
has enough injectives, and the cheap instance that `EnoughInjectives` supplies is given
precedence over the default route, which would try to prove termwise injectivity of an unknown
complex. The only hypothesis on the module is therefore the total acyclicity the source assumes.

Only part (3) of Stacks 0731 is proved here, and only its clause carries the tag. Parts (1),
(2) and (4) — sections over an object of the site, sections against a presheaf of sets, and
direct image along a morphism of ringed topoi — are proved elsewhere and by a different route:
not through the comparison of `Ext` out of a sheafified free module with the derived functors
of sections against an abelian presheaf that the source's argument suggests, but through the
adapted-class criterion of Stacks 05T8. See
`library/Preliminaries/CohomologyOnSites/Acyclicity/TotallyAcyclicDirectImage.lean` for
part (4) and
`StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicSections.lean` for
parts (1) and (2).

## References

* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

universe x u

namespace DCAG.Cohomology

/-! ### Right acyclicity in terms of the `ℕ`-indexed derived functors -/

/-- For a left exact functor, right acyclicity of an object is vanishing of all its higher
right derived functors there. This is Stacks 015C read through the comparison of the two
indexings of the right derived functors. -/
@[sga "4 V 0.4"]
lemma rightAcyclic_iff_isZero_rightDerived
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso A)] (M : A) :
    F.rightAcyclic M ↔ ∀ p : ℕ, 0 < p → IsZero ((F.rightDerived p).obj M) := by
  rw [(F.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus M).2 inferInstance]
  refine ⟨fun h p hp => ?_, fun h i hi => ?_⟩
  · exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff F p M).2
      (h (p : ℤ) (by exact_mod_cast hp))
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff F p M).1
      (h p (by exact_mod_cast hi))

/-- Postcomposing with a homology-preserving functor commutes with right derived functors,
object by object. -/
theorem rightDerived_comp_iso_of_preservesHomology
    {A B E : Type*} [Category A] [Category B] [Category E]
    [Abelian A] [Abelian B] [Abelian E] [HasInjectiveResolutions A]
    (F : A ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive] [G.PreservesHomology]
    [(F ⋙ G).Additive] (i : ℕ) (Z : A) :
    Nonempty (G.obj ((F.rightDerived i).obj Z) ≅ ((F ⋙ G).rightDerived i).obj Z) := by
  let c := ComplexShape.up ℕ
  let I := injectiveResolution Z
  let K := (F.mapHomologicalComplex c).obj I.cocomplex
  have hpres : G.obj ((HomologicalComplex.homologyFunctor B c i).obj K) ≅
      (HomologicalComplex.homologyFunctor E c i).obj ((G.mapHomologicalComplex c).obj K) :=
    (G.mapIso ((HomologicalComplex.homologyFunctorIso _ _ i).app K)) ≪≫
      ((K.sc i).mapHomologyIso G).symm ≪≫
      ((HomologicalComplex.homologyFunctorIso _ _ i).app
        ((G.mapHomologicalComplex c).obj K)).symm
  exact ⟨G.mapIso (I.isoRightDerivedObj F i) ≪≫ hpres ≪≫
    (I.isoRightDerivedObj (F ⋙ G) i).symm⟩

/-! ### Part (3) of Stacks 0731 -/

-- As in `TotallyAcyclicDirectImage.lean`: `CategoryTheory.Functor.rightAcyclic` mentions
-- `HasRightDerivedFunctor`, and the cheap instance coming from `EnoughInjectives` is given
-- precedence over the route that would try to prove termwise injectivity of an unknown complex.
end DCAG.Cohomology

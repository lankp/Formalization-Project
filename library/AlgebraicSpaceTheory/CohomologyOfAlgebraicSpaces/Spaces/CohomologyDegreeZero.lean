/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Degree-zero cohomology of modules on a ringed site is global sections

For a sheaf of rings `O` on a site `(C, J)`, the cohomology of `O`-modules of
[Stacks, Tag 071H] is the right derived functor of the global-sections functor
`DCAG.Cohomology.SiteModules.globalSectionsFunctor`.  Since that functor is left exact, its
zeroth right derived functor is itself; the content of this file is that left exactness, and
the resulting identification of `H⁰` with `Γ`.

Left exactness is not formal: `DCAG.Cohomology.SiteModules.globalSectionsFunctor` is
defined by hand, as compatible families of sections, rather than as a limit or as a right
adjoint.  The proof identifies it, after forgetting the module structure, with Mathlib's
global-sections functor `CategoryTheory.Sheaf.Γ` on sheaves of abelian groups, which is a
right adjoint and therefore preserves all limits.  Both are limits of the same diagram — the
sections of the underlying presheaf over all objects of the site — so the comparison is the
uniqueness of a limit cone.

Everything is proved for the four independent universes of
`DCAG.Cohomology.SiteModules.globalModuleCohomology`, which is what makes it applicable to
the small étale ringed site of an algebraic space; the last section draws that conclusion for
`AlgebraicGeometry.Space.cohomologyOverBase`.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsForgetCone` and
  `DCAG.Cohomology.SiteModules.isLimitGlobalSectionsForgetCone`: the compatible global
  sections of a sheaf of modules, with the module structure forgotten, as a limit cone over
  the diagram of its sections on the objects of the site.
* `DCAG.Cohomology.SiteModules.globalSectionsForgetAddCommGrpIso`: the comparison of
  `DCAG.Cohomology.SiteModules.globalSectionsFunctor` with `CategoryTheory.Sheaf.Γ`.

## Implementation notes

The module universe of `DCAG.Cohomology.SiteModules.globalSectionsFunctor` enters the
statements only through the constraint that it contain the universe of the objects of the
site: `globalSectionsFunctor` lands in `ModuleCat.{max u w'}` for a module universe `w'`, and
the comparison with `CategoryTheory.Sheaf.Γ` compares it with a functor valued in
`AddCommGrpCat.{w'}`.  The statements below are therefore written at module universe
`max u w`, which is the general solution of `max u w' = w'`, and the cohomological consequences
specialise it at `w := max v r w` to reach the universe `max u v r w` of
`DCAG.Cohomology.SiteModules.globalModuleCohomology`.  `unitULift` is the exception: its
module universe is `max r w`, since lifting the structure sheaf constrains only the universe
of the structure rings, and it is likewise specialised at `w := max u v r w`.

`globalSectionsForgetAddCommGrpIso` and `preservesFiniteLimits_globalSectionsFunctor` carry
`CategoryTheory.HasWeakSheafify` and `CategoryTheory.HasGlobalSectionsFunctor` as instance
hypotheses, since they are what give `CategoryTheory.Sheaf.Γ` a meaning, and a user may have
them from a terminal object of the site rather than from sheafification.  At the module
universe of cohomology both are automatic — sheafification of abelian presheaves is
`DCAG.Cohomology.SiteModules.site_hasSheafify_addCommGrp`, which holds for every site, and
the global-sections functor then exists because `AddCommGrpCat` has limits of the required
size — so `globalModuleCohomologyZeroIso` is unconditional.  The `have` is mandatory there:
`site_hasSheafify_addCommGrp` is a theorem, not an instance.

**What this generalises, and the deduplication it owes.**  Four of the declarations below
already exist in the library with all four universes equal, which is exactly why they could
not be reused here; none of those modules is editable from this one, so the merge is a
follow-up rather than part of this file.

* `DCAG.Cohomology.moduleSectionsCone` and `DCAG.Cohomology.moduleSectionsConeIsLimit` of
  `DCAG.Ch21.Sec14.TotallyAcyclicGlobalSections` are `globalSectionsForgetCone` and
  `isLimitGlobalSectionsForgetCone` for a `CategoryTheory.SmallCategory` site at module
  universe equal to the site's.  The cone point here is phrased as the value of
  `globalSectionsFunctor` composed with the forgetful functor, rather than as
  `AddCommGrpCat.of M.sections`, so that the comparison isomorphism typechecks on the nose;
  the two are the same cone.
* `DCAG.Cohomology.globalSectionsUnderlyingIso` of that same module is
  `globalSectionsForgetAddCommGrpIso` reversed, again at a single universe.  It is proved
  through `CategoryTheory.Sheaf.ΓNatIsoLim` and so needs `CategoryTheory.Limits.HasLimitsOfShape
  Cᵒᵖ`; the proof here goes through `CategoryTheory.Sheaf.isLimitConeΓ` and needs only
  `CategoryTheory.HasGlobalSectionsFunctor`.
* `DCAG.Cohomology.SiteModules.globalSectionsFunctor_preservesFiniteLimits` of
  `DCAG.Ch21.Sec5.FirstCohomologyAndExtensions` is
  `preservesFiniteLimits_globalSectionsFunctor` at a single universe, proved instead from
  corepresentability by the structure sheaf.  That route needs no sheafification hypothesis,
  but it does need the structure sheaf to be a module in the ambient universe, which is
  precisely what fails here; the general form proved below subsumes it, with both instance
  hypotheses automatic on a small site.

`unitULift` exists for the same reason: `CategoryTheory.SheafOfModules.unit` puts the module
sections in the universe `r` of the structure rings, whereas cohomology of modules on the
small étale site of an algebraic space over a `Scheme.{u}` lives at module universe
`max (u + 1) w`, and no `w` makes those equal.  It is not a new construction — it is
`DCAG.SheafOfModules.moduleULift` applied to `CategoryTheory.SheafOfModules.unit`, and
`DCAG.SheafOfModules.moduleULiftFullyFaithful` therefore applies to it.  It is deliberately
*not* built from `DCAG.SheafOfModules.FlatResolution.uliftUnit`, which is a presheaf of modules
carrying no sheaf condition and whose underlying presheaf is not syntactically a composite with
`AddCommGrpCat.uliftFunctor`, so `CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf` does not apply
to it; `DCAG.SheafOfModules.moduleULift` already packages that proof.

There is no `A`-linear form of `cohomologyZeroUnitLinearEquiv` over an algebraic space:
`DCAG.Cohomology.SiteModules.GlobalSectionRing` of the small étale ringed site lies in
`Type (u + 1)` while `AlgebraicGeometry.Space.cohomologyOverBase` is valued in
`ModuleCat.{max (u + 1) w}`, so the two sides are not objects of one category for free `w`.
Compose `cohomologyOverBaseZeroIso` with `unitULiftSectionsEquiv` to get the bijection.

No `@[stacks]` attribute is carried.  [Stacks, Tag 071H] is registered in
`DCAG.Ch21.Sec2.CohomologyOfModulesOnASite` on the construction of cohomology itself;
the left exactness of global sections and the resulting degree-zero identification are not an
enumerated part of that tag, and the algebraic-space statement is not a part of
[Stacks, Tag 08AS], which has a single conclusion about finiteness.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 08AS](https://stacks.math.columbia.edu/tag/08AS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The compatible global sections of a sheaf of `R`-modules, with the module structure
forgotten, as a cone over the diagram of the sections of its underlying sheaf of abelian
groups on the objects of the site.  The leg at `U` is evaluation of a compatible family at
`U`, and the cone condition is the compatibility of the family. -/
def globalSectionsForgetCone (R : Sheaf J RingCat.{r}) (M : SheafOfModules.{max u w} R) :
    Cone ((SheafOfModules.toSheaf.{max u w} R).obj M).obj where
  pt := (forget₂ (ModuleCat.{max u w} (RingCat.sectionsSubring R.obj))
      AddCommGrpCat.{max u w}).obj ((globalSectionsFunctor.{u, v, r, max u w} R).obj M)
  π :=
    { app U := AddCommGrpCat.ofHom
        { toFun s := s.eval U
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality := by
        intro U V f
        ext s
        exact (M.val.sections_property s f).symm }

/-- The leg of `DCAG.Cohomology.SiteModules.globalSectionsForgetCone` at `U` is evaluation
of a compatible family of global sections at `U`. -/
@[simp]
lemma globalSectionsForgetCone_π_app_apply (R : Sheaf J RingCat.{r})
    (M : SheafOfModules.{max u w} R) (U : Cᵒᵖ) (s : M.sections) :
    (globalSectionsForgetCone.{u, v, r, w} R M).π.app U s = s.eval U := rfl

/-- `DCAG.Cohomology.SiteModules.globalSectionsForgetCone` is a limit cone: a compatible
family of sections is exactly a point of the limit of the sections over the site.  The lift of
a cone assembles the components into a compatible family, which is possible because the cone
condition is the compatibility condition. -/
def isLimitGlobalSectionsForgetCone (R : Sheaf J RingCat.{r})
    (M : SheafOfModules.{max u w} R) : IsLimit (globalSectionsForgetCone.{u, v, r, w} R M) where
  lift c := AddCommGrpCat.ofHom
    { toFun x := M.val.sectionsMk (fun U => c.π.app U x)
        (fun _ _ f => ConcreteCategory.congr_hom (c.w f) x)
      map_zero' := PresheafOfModules.sections_ext _ _ fun U => (c.π.app U).hom.map_zero
      map_add' _ _ := PresheafOfModules.sections_ext _ _ fun U => (c.π.app U).hom.map_add _ _ }
  fac _ _ := rfl
  uniq _ _ hm := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    PresheafOfModules.sections_ext _ _ fun U => ConcreteCategory.congr_hom (hm U) x

/-- Global sections of sheaves of modules, read in abelian groups, is Mathlib's global
sections functor `CategoryTheory.Sheaf.Γ` on the underlying sheaves of abelian groups.

Both sides are limits of the diagram of sections over the objects of the site —
`DCAG.Cohomology.SiteModules.isLimitGlobalSectionsForgetCone` on the left and
`CategoryTheory.Sheaf.isLimitConeΓ` on the right — so the components are the uniqueness
isomorphism of a limit cone, and naturality is checked leg by leg against
`CategoryTheory.Sheaf.ΓRes_naturality`. -/
def globalSectionsForgetAddCommGrpIso (R : Sheaf J RingCat.{r})
    [HasWeakSheafify J AddCommGrpCat.{max u w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u w}] :
    globalSectionsFunctor.{u, v, r, max u w} R ⋙
        forget₂ (ModuleCat.{max u w} (RingCat.sectionsSubring R.obj))
          AddCommGrpCat.{max u w} ≅
      SheafOfModules.toSheaf.{max u w} R ⋙ Sheaf.Γ J AddCommGrpCat.{max u w} := by
  refine NatIso.ofComponents (fun M =>
    (isLimitGlobalSectionsForgetCone.{u, v, r, w} R M).conePointUniqueUpToIso
      (Sheaf.isLimitConeΓ ((SheafOfModules.toSheaf.{max u w} R).obj M))) ?_
  intro M N f
  let cM := globalSectionsForgetCone.{u, v, r, w} R M
  let cN := globalSectionsForgetCone.{u, v, r, w} R N
  let hM := isLimitGlobalSectionsForgetCone.{u, v, r, w} R M
  let hN := isLimitGlobalSectionsForgetCone.{u, v, r, w} R N
  let qM := Sheaf.isLimitConeΓ ((SheafOfModules.toSheaf.{max u w} R).obj M)
  let qN := Sheaf.isLimitConeΓ ((SheafOfModules.toSheaf.{max u w} R).obj N)
  let F := globalSectionsFunctor.{u, v, r, max u w} R
  let V := forget₂ (ModuleCat.{max u w} (RingCat.sectionsSubring R.obj))
    AddCommGrpCat.{max u w}
  let eM := hM.conePointUniqueUpToIso qM
  let eN := hN.conePointUniqueUpToIso qN
  apply qN.hom_ext
  intro U
  have h1 : ((F ⋙ V).map f ≫ eN.hom) ≫
      (Sheaf.coneΓ ((SheafOfModules.toSheaf.{max u w} R).obj N)).π.app U =
        (F ⋙ V).map f ≫ cN.π.app U :=
    (Category.assoc _ _ _).trans (congrArg (fun g => (F ⋙ V).map f ≫ g)
      (IsLimit.conePointUniqueUpToIso_hom_comp hN qN U))
  have h2 : (F ⋙ V).map f ≫ cN.π.app U =
      cM.π.app U ≫ ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U := by
    ext s
    rfl
  have h3 : cM.π.app U ≫ ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U =
      (eM.hom ≫ (Sheaf.coneΓ ((SheafOfModules.toSheaf.{max u w} R).obj M)).π.app U) ≫
        ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U :=
    congrArg (fun g => g ≫ ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U)
      (IsLimit.conePointUniqueUpToIso_hom_comp hM qM U).symm
  have hnat : (Sheaf.coneΓ ((SheafOfModules.toSheaf.{max u w} R).obj M)).π.app U ≫
        ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U =
      (SheafOfModules.toSheaf.{max u w} R ⋙ Sheaf.Γ J AddCommGrpCat.{max u w}).map f ≫
        (Sheaf.coneΓ ((SheafOfModules.toSheaf.{max u w} R).obj N)).π.app U :=
    (Sheaf.ΓRes_naturality ((SheafOfModules.toSheaf.{max u w} R).map f) U).symm
  have h4 : (eM.hom ≫
        (Sheaf.coneΓ ((SheafOfModules.toSheaf.{max u w} R).obj M)).π.app U) ≫
      ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U =
      (eM.hom ≫ (SheafOfModules.toSheaf.{max u w} R ⋙
        Sheaf.Γ J AddCommGrpCat.{max u w}).map f) ≫
        (Sheaf.coneΓ ((SheafOfModules.toSheaf.{max u w} R).obj N)).π.app U :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun g => eM.hom ≫ g) hnat).trans (Category.assoc _ _ _).symm)
  exact h1.trans (h2.trans (h3.trans h4))

end DCAG.Cohomology.SiteModules

end

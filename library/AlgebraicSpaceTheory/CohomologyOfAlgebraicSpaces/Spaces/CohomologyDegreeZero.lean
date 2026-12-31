/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections
public import SchemeTheory.CohomologyOfSchemes.Algebraization

/-!
# Global sections of a sheaf of modules and of its underlying abelian sheaf

For a sheaf of rings `R` on a site and an `R`-module `M`, the group of global sections of `M` is the
limit of the groups of its sections. So it is the group of global sections of the underlying abelian
sheaf.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsForgetCone`: the group of global sections of a module,
  as a cone over the groups of its sections.
* `DCAG.Cohomology.SiteModules.isLimitGlobalSectionsForgetCone`: this cone is a limit cone.
* `DCAG.Cohomology.SiteModules.globalSectionsForgetAddCommGrpIso`: the global sections of modules,
  as abelian groups, are the global sections of the underlying abelian sheaves.

## Main results

* `CategoryTheory.Limits.IsLimit.comp_conePointUniqueUpToIso_hom_eq`: the isomorphisms between two
  limits of a diagram are natural in the diagram.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The group of global sections of a sheaf of modules `M`, as a cone over the groups of its
sections. -/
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

/-- The projection of `globalSectionsForgetCone` at `U` is the value at `U`. -/
lemma globalSectionsForgetCone_π_app_apply (R : Sheaf J RingCat.{r})
    (M : SheafOfModules.{max u w} R) (U : Cᵒᵖ) (s : M.sections) :
    (globalSectionsForgetCone.{u, v, r, w} R M).π.app U s = s.eval U := rfl

/-- The group of global sections of a sheaf of modules is the limit of the groups of its sections.
-/
def isLimitGlobalSectionsForgetCone (R : Sheaf J RingCat.{r})
    (M : SheafOfModules.{max u w} R) : IsLimit (globalSectionsForgetCone.{u, v, r, w} R M) where
  lift c := AddCommGrpCat.ofHom
    { toFun x := M.val.sectionsMk (fun U ↦ c.π.app U x)
        (fun _ _ f ↦ ConcreteCategory.congr_hom (c.w f) x)
      map_zero' := PresheafOfModules.sections_ext _ _ fun U ↦ (c.π.app U).hom.map_zero
      map_add' _ _ := PresheafOfModules.sections_ext _ _ fun U ↦ (c.π.app U).hom.map_add _ _ }
  fac _ _ := rfl
  uniq _ _ hm := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    PresheafOfModules.sections_ext _ _ fun U ↦ ConcreteCategory.congr_hom (hm U) x

/-- The comparison isomorphisms between two limits of the same diagram are compatible with morphisms
between limits that are given by the same morphisms on the terms. -/
theorem _root_.CategoryTheory.Limits.IsLimit.comp_conePointUniqueUpToIso_hom_eq {I D : Type*}
    [Category* I] [Category* D] {F G : I ⥤ D} {s s' : Cone F} {t t' : Cone G} (hs : IsLimit s)
    (hs' : IsLimit s') (ht : IsLimit t) (ht' : IsLimit t') (d : ∀ j, F.obj j ⟶ G.obj j)
    (a : s.pt ⟶ t.pt) (b : s'.pt ⟶ t'.pt) (ha : ∀ j, a ≫ t.π.app j = s.π.app j ≫ d j)
    (hb : ∀ j, b ≫ t'.π.app j = s'.π.app j ≫ d j) :
    a ≫ (ht.conePointUniqueUpToIso ht').hom = (hs.conePointUniqueUpToIso hs').hom ≫ b :=
  ht'.hom_ext fun j ↦ by
    rw [Category.assoc, Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp, ha, hb,
      ← Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]

/-- The global sections of modules, as abelian groups, are the global sections of the underlying
abelian sheaves. -/
def globalSectionsForgetAddCommGrpIso (R : Sheaf J RingCat.{r})
    [HasWeakSheafify J AddCommGrpCat.{max u w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u w}] :
    globalSectionsFunctor.{u, v, r, max u w} R ⋙
        forget₂ (ModuleCat.{max u w} (RingCat.sectionsSubring R.obj))
          AddCommGrpCat.{max u w} ≅
      SheafOfModules.toSheaf.{max u w} R ⋙ Sheaf.Γ J AddCommGrpCat.{max u w} := by
  refine NatIso.ofComponents (fun M ↦
    (isLimitGlobalSectionsForgetCone.{u, v, r, w} R M).conePointUniqueUpToIso
      (Sheaf.isLimitConeΓ ((SheafOfModules.toSheaf.{max u w} R).obj M))) ?_
  exact fun {M N} f ↦ IsLimit.comp_conePointUniqueUpToIso_hom_eq
    (isLimitGlobalSectionsForgetCone.{u, v, r, w} R M) (Sheaf.isLimitConeΓ _)
    (isLimitGlobalSectionsForgetCone.{u, v, r, w} R N) (Sheaf.isLimitConeΓ _)
    (fun U ↦ ((SheafOfModules.toSheaf.{max u w} R).map f).hom.app U) _ _
    (fun U ↦ by ext s; rfl)
    (Sheaf.ΓRes_naturality ((SheafOfModules.toSheaf.{max u w} R).map f))

end DCAG.Cohomology.SiteModules

end

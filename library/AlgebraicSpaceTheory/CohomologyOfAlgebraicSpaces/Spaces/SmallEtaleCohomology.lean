/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# Cohomology of an algebraic space over a ring

## Main definitions

* `baseRingHom`: the ring map from `A` to the global functions of an algebraic space over `Spec A`.
* `cohomologyOverBase`: the cohomology of a module on an algebraic space over `Spec A`, as an
  `A`-module.

## Main results

* `smallEtaleAbelianSheaf_enoughInjectives`: abelian sheaves on the small étale site have enough
  injectives.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 071H, 08AS, 0A4K
-/

@[expose] public noncomputable section

open CategoryTheory

universe u w

namespace AlgebraicGeometry.Space

/-- Abelian sheaves on the small étale site of a presheaf on the big fppf site have enough
injectives. -/
instance smallEtaleAbelianSheaf_enoughInjectives (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    EnoughInjectives (Sheaf (SmallEtale.topology B S hS F) Ab.{u + 1}) := by
  let : EssentiallySmall.{u + 1} (SmallEtale B S hS F) := inferInstance
  let : IsGrothendieckAbelian.{u + 1}
      (Sheaf (SmallEtale.topology B S hS F) Ab.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall
      (SmallEtale.topology B S hS F) Ab.{u + 1}
  exact IsGrothendieckAbelian.enoughInjectives

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u})
    (hA : B.Contains (Spec (.of A)))
    (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)

/-- The ring map from `A` to the global functions of an algebraic space over `Spec A`: a scalar goes
to the family of its pullbacks to the étale charts. -/
def baseRingHom :
    A →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)) where
  toFun a := ⟨(fun U ↦
    (((Scheme.ΓSpecIso (.of A)).inv ≫
      Scheme.Γ.map ((B.inclusion.map
        ((SmallEtale.toOver B (Spec (.of A)) hA X).obj U.unop).hom).op)).hom a)),
    by
      intro U V g
      let T := SmallEtale.toOver B (Spec (.of A)) hA X
      have hw :
          B.inclusion.map (T.map g.unop).left ≫
              B.inclusion.map (T.obj U.unop).hom =
            B.inclusion.map (T.obj V.unop).hom := by
        simpa only [← Functor.map_comp] using
          congrArg B.inclusion.map (Over.w (T.map g.unop))
      change (((Scheme.ΓSpecIso (.of A)).inv ≫
        (B.inclusion.map (T.obj U.unop).hom).appTop ≫
        (B.inclusion.map (T.map g.unop).left).appTop).hom a) =
        (((Scheme.ΓSpecIso (.of A)).inv ≫
          (B.inclusion.map (T.obj V.unop).hom).appTop).hom a)
      rw [← Scheme.Hom.comp_appTop, hw]⟩
  map_one' := Subtype.ext <| funext fun _ ↦ RingHom.map_one _
  map_mul' a b := Subtype.ext <| funext fun _ ↦ RingHom.map_mul _ a b
  map_zero' := Subtype.ext <| funext fun _ ↦ RingHom.map_zero _
  map_add' a b := Subtype.ext <| funext fun _ ↦ RingHom.map_add _ a b

/-- The cohomology of an `𝒪_X`-module on the small étale site of an algebraic space `X` over `Spec
A`, as an `A`-module. -/
abbrev cohomologyOverBase (M : Modules.{u, max (u + 1) w} B (Spec (.of A)) hA X hX) (i : ℕ) :
    ModuleCat.{max (u + 1) w} A :=
  (ModuleCat.restrictScalars (baseRingHom A B hA X hX)).obj
    ((DCAG.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, max (u + 1) w}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)) i).obj M)

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleMapChartwiseVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroQuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement

/-!
# Vanishing of a map of modules on an algebraic space is étale local

Let `X` be an algebraic space over `S` and let `φ : M ⟶ N` be a map of `𝒪_X`-modules. Then `φ`
is zero exactly when each of its maps on sections over an étale chart is zero; it is enough that
every étale chart be covered by étale charts on which the maps on sections vanish, and it is
enough to test the étale charts with affine underlying scheme. The same criteria are stated for
the base-changed map of an `AlgebraicGeometry.Space.ModuleMapSituation` and for the map `u_s` on
the fibre `X_s` of an `AlgebraicGeometry.Space.ModuleMapFlatTargetSituation`.

## Main results

* `AlgebraicGeometry.Space.Modules.eq_zero_of_ofArrows`: the same with the covering sieves
  presented by generating families.
* `AlgebraicGeometry.Space.Modules.eq_zero_of_forall_app_isAffine_eq_zero`: **the affine étale
  charts suffice.**

## References

* [Stacks Project, Tag 0CWB](https://stacks.math.columbia.edu/tag/0CWB)
* [Stacks Project, Tag 083F](https://stacks.math.columbia.edu/tag/083F)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Modules

/-- If the map on sections of a map of `𝒪_X`-modules vanishes over an étale chart `V`, then the
image of any section over a chart `U` receiving a morphism from `V` restricts to zero on `V`. -/
theorem map_app_eq_zero {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N)
    {U V : SmallEtale B S hS X.1} (f : V ⟶ U) (hf : φ.val.app (op V) = 0)
    (a : M.val.obj (op U)) : (N.val.map f.op) ((φ.val.app (op U)) a) = 0 := by
  have happ : (φ.val.app (op V)) ((M.val.map f.op) a) = 0 := by rw [hf]; rfl
  exact (PresheafOfModules.naturality_apply φ.val f.op a).symm.trans happ

/-- `AlgebraicGeometry.Space.Modules.map_app_eq_zero`, with the restriction read on the
underlying presheaf of abelian groups. -/
theorem presheaf_map_app_eq_zero {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N)
    {U V : SmallEtale B S hS X.1} (f : V ⟶ U) (hf : φ.val.app (op V) = 0)
    (a : M.val.obj (op U)) : (N.val.presheaf.map f.op) ((φ.val.app (op U)) a) = 0 :=
  map_app_eq_zero B S hS φ f hf a

/-- **A map of `𝒪_X`-modules whose map on sections over every étale chart vanishes is zero.** -/
theorem eq_zero_of_forall_app_eq_zero {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N)
    (h : ∀ U : SmallEtale B S hS X.1, φ.val.app (op U) = 0) : φ = 0 :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => h U.unop)

/-- The map on sections over `U` vanishes if it does so over every member of a presieve on `U`
along which sections of the target are separated. -/
private theorem app_eq_zero_of_separated {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N) (U : SmallEtale B S hS X.1)
    (R : Presieve U)
    (hsep : ∀ x y : N.val.obj (op U),
      (∀ ⦃V : SmallEtale B S hS X.1⦄ (f : V ⟶ U), R f →
        N.val.presheaf.map f.op x = N.val.presheaf.map f.op y) → x = y)
    (h : ∀ ⦃V : SmallEtale B S hS X.1⦄ (f : V ⟶ U), R f → φ.val.app (op V) = 0) :
    φ.val.app (op U) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun a => hsep _ 0 fun _ f hf =>
    (presheaf_map_app_eq_zero B S hS φ f (h f hf) a).trans (map_zero _).symm)

/-- **Vanishing of a map of `𝒪_X`-modules is étale local**, with the covering sieves presented
by generating families of étale charts: if every étale chart carries a family of étale charts over
it which generates a covering sieve and whose members all have vanishing map on sections, then the
map is zero. -/
theorem eq_zero_of_ofArrows {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N)
    (h : ∀ U : SmallEtale B S hS X.1, ∃ (I : Type (u + 1)) (Y : I → SmallEtale B S hS X.1)
      (π : ∀ j, Y j ⟶ U), Sieve.ofArrows Y π ∈ SmallEtale.topology B S hS X.1 U ∧
        ∀ j, φ.val.app (op (Y j)) = 0) :
    φ = 0 := by
  refine eq_zero_of_forall_app_eq_zero B S hS φ fun U => ?_
  obtain ⟨I, Y, π, hcov, hvan⟩ := h U
  refine app_eq_zero_of_separated B S hS φ U (Presieve.ofArrows Y π) (fun x y hxy => ?_) ?_
  · exact ((Presieve.isSeparatedFor_iff_generate (R := Presieve.ofArrows Y π)).2
      (DCAG.SheafOfModules.isSeparated_presheaf N _ hcov)).ext hxy
  · rintro V f ⟨j⟩
    exact hvan j

/-- **The affine étale charts suffice.**  A map of `𝒪_X`-modules whose map on sections vanishes
over every étale chart with affine underlying scheme is zero. -/
theorem eq_zero_of_forall_app_isAffine_eq_zero {X : AlgebraicSpaces B S hS}
    {M N : Modules.{u, m} B S hS X.1 X.2} (φ : M ⟶ N)
    (h : ∀ U : SmallEtale B S hS X.1, IsAffine (chartScheme U) → φ.val.app (op U) = 0) :
    φ = 0 := by
  refine eq_zero_of_ofArrows B S hS φ fun U => ?_
  obtain ⟨I, Y, a, haff, hcov, -⟩ :=
    SmallEtale.exists_affine_etale_ofArrows B S hS X.1 U
  exact ⟨I, Y, a, hcov, fun j => h (Y j) (haff j)⟩

end Modules

end AlgebraicGeometry.Space

end

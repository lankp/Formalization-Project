/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/MapOutOfALocallyConstantComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.LocalRepresentationOfADerivedMap
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafFiniteness

public import Preliminaries.MoreOnAlgebra.Perfect.Defs
import Preliminaries.Tags.StacksAttribute

/-!
# Maps out of a complex of constant sheaves of modules

Let `Λ` be a ring and let `K^•` be a bounded complex of finite projective `Λ`-modules. The
complex of constant sheaves of modules `K̲^•` on a site is then strictly perfect, and
consequently every morphism `K̲^• ⟶ L^•` in the derived category of sheaves of modules is, after
restriction along the arrows of a covering sieve, the image of an honest map of complexes.

## Main results

* `DCAG.SheafOfModules.isDirectSummandOfFiniteFree_obj_of_finite_projective`: an additive
  right exact functor from `Λ`-modules to sheaves of `R`-modules carrying `Λ` to the unit sends
  a finite projective module to a direct summand of a finite free sheaf of modules.
* `DCAG.SheafOfModules.isStrictlyPerfect_mapHomologicalComplex_of_finite_projective`: the same
  functor sends a bounded complex of finite projective modules to a strictly perfect complex.

## References

* [Stacks Project, Tag 09BD](https://stacks.math.columbia.edu/tag/09BD)
* [Stacks Project, Tag 08FR](https://stacks.math.columbia.edu/tag/08FR)
* [Stacks Project, Tag 0657](https://stacks.math.columbia.edu/tag/0657)
* [Stacks Project, Tag 093N](https://stacks.math.columbia.edu/tag/093N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w d

namespace DCAG.SheafOfModules

section Transport

variable {Λ : Type w} [Ring Λ] {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Discrete colimits of presheaves of modules, supplied directly: instance search for them
times out. -/
local instance (priority := high) (K : Type w) :
    HasColimitsOfShape (Discrete K) (PresheafOfModules.{w} R.obj) :=
  PresheafOfModules.hasColimitsOfShape _ _

/-- An additive right exact functor from `Λ`-modules to sheaves of `R`-modules carrying `Λ` to
the unit object carries the finite free module on an index type `I` to the free sheaf of modules
on `I`. -/
def freeIsoMapFinitePi (Φ : ModuleCat.{w} Λ ⥤ _root_.SheafOfModules.{w} R)
    [PreservesFiniteColimits Φ]
    (e : Φ.obj (ModuleCat.of Λ Λ) ≅ _root_.SheafOfModules.unit R)
    (I : Type w) [Fintype I] [DecidableEq I] :
    _root_.SheafOfModules.free (R := R) I ≅ Φ.obj (ModuleCat.of Λ (I → Λ)) :=
  letI e1 : _root_.SheafOfModules.free (R := R) I ≅
      ∐ (fun _ : I => Φ.obj (ModuleCat.of Λ Λ)) :=
    HasColimit.isoOfNatIso (Discrete.natIso (fun _ => e.symm))
  e1 ≪≫ (HasColimit.isoOfNatIso
      (Discrete.compNatIsoDiscrete (fun _ : I => ModuleCat.of Λ Λ) Φ)).symm ≪≫
    (preservesColimitIso Φ (Discrete.functor (fun _ : I => ModuleCat.of Λ Λ))).symm ≪≫
    Φ.mapIso (DCAG.SheafOfModules.Constant.coprodIsoPi I)

/-- An additive right exact functor from `Λ`-modules to sheaves of `R`-modules carrying `Λ` to
the unit object carries a finite projective `Λ`-module to a direct summand of a finite free
sheaf of `R`-modules. -/
theorem isDirectSummandOfFiniteFree_obj_of_finite_projective
    (Φ : ModuleCat.{w} Λ ⥤ _root_.SheafOfModules.{w} R) [PreservesFiniteColimits Φ]
    (e : Φ.obj (ModuleCat.of Λ Λ) ≅ _root_.SheafOfModules.unit R) (M : ModuleCat.{w} Λ)
    (hfin : Module.Finite Λ M) (hproj : Module.Projective Λ M) :
    IsDirectSummandOfFiniteFree R (Φ.obj M) := by
  classical
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective Λ M
  let τ : ModuleCat.of Λ (Fin n → Λ) ≅ ModuleCat.of Λ (ULift.{w} (Fin n) → Λ) :=
    (LinearEquiv.funCongrLeft Λ Λ (Equiv.ulift.{w} (α := Fin n))).toModuleIso
  have hir : (ModuleCat.ofHom g ≫ τ.hom) ≫ (τ.inv ≫ ModuleCat.ofHom f) = 𝟙 M := by
    rw [Category.assoc, ← Category.assoc τ.hom, τ.hom_inv_id, Category.id_comp,
      ← ModuleCat.ofHom_comp, hfg, ModuleCat.ofHom_id]
  refine (isDirectSummandOfFiniteFree_iff_free R (Φ.obj M)).mpr
    ⟨n, Φ.map (ModuleCat.ofHom g ≫ τ.hom) ≫ (freeIsoMapFinitePi Φ e (ULift.{w} (Fin n))).inv,
      (freeIsoMapFinitePi Φ e (ULift.{w} (Fin n))).hom ≫
        Φ.map (τ.inv ≫ ModuleCat.ofHom f), ?_⟩
  rw [Category.assoc, ← Category.assoc _ _ (Φ.map (τ.inv ≫ ModuleCat.ofHom f)),
    Iso.inv_hom_id, Category.id_comp, ← Φ.map_comp, hir, CategoryTheory.Functor.map_id]

/-- An additive right exact functor from `Λ`-modules to sheaves of `R`-modules carrying `Λ` to
the unit object carries a bounded complex of finite projective `Λ`-modules to a strictly perfect
complex of sheaves of `R`-modules. -/
theorem isStrictlyPerfect_mapHomologicalComplex_of_finite_projective
    (Φ : ModuleCat.{w} Λ ⥤ _root_.SheafOfModules.{w} R) [Φ.Additive]
    [PreservesFiniteColimits Φ]
    (e : Φ.obj (ModuleCat.of Λ Λ) ≅ _root_.SheafOfModules.unit R)
    {P : CochainComplex (ModuleCat.{w} Λ) ℤ} (hb : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hfin : ∀ i : ℤ, Module.Finite Λ (P.X i)) (hproj : ∀ i : ℤ, Module.Projective Λ (P.X i)) :
    IsStrictlyPerfect R ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) where
  bounded := hb.subset fun _ hi hz => hi (Functor.map_isZero Φ hz)
  termDirectSummand i :=
    isDirectSummandOfFiniteFree_obj_of_finite_projective Φ e (P.X i) (hfin i) (hproj i)

end Transport

end DCAG.SheafOfModules

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/WedgeFiltrationGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.StalkSplitting
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.WedgeFiltration

/-!
# Sheafification and cokernels of modules on a topological space

## Main results

* `DCAG.AlgebraicGeometry.ProjEulerSequence.hasSheafify_opensGrothendieckTopology`: Presheaves of
  abelian groups on a topological space have a sheafification.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.wEqualsLocallyBijective_opensGrothendieckTopology`: a
  morphism of presheaves of abelian groups on a topological space is an isomorphism after
  sheafification if and only if it is locally bijective.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.shortExact_cokernelSequence`: the cokernel sequence of a
  monomorphism of sheaves of modules is short exact.
* `DCAG.AlgebraicGeometry.ProjEulerSequence.surjective_stalkMapL_cokernelπ`,
  `DCAG.AlgebraicGeometry.ProjEulerSequence.exists_stalkMapL_eq_of_stalkMapL_cokernelπ_eq_zero`: on
  stalks, the projection to the cokernel is surjective, and its kernel is the image of the
  monomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ProjEulerSequence

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

/-- Presheaves of abelian groups on a topological space have a sheafification. -/
instance hasSheafify_opensGrothendieckTopology (Y : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology ↥Y) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- A morphism of presheaves of abelian groups on a topological space is an isomorphism after
sheafification if and only if it is locally bijective. -/
instance wEqualsLocallyBijective_opensGrothendieckTopology (Y : TopCat.{u}) :
    (Opens.grothendieckTopology ↥Y).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-! ### The cokernel sequence of a monomorphism of sheaves of modules, and its stalks -/

section Cokernel

variable {X : TopCat.{u}} {Oc : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M N : SheafOfModules.{u} (ringSheafOfComm Oc)} (u : M ⟶ N) (y : ↥X)

/-- **The cokernel sequence of a monomorphism of sheaves of modules is short exact.** The
category is abelian, so the cokernel projection is an epimorphism and the sequence is exact in
the middle. -/
theorem shortExact_cokernelSequence (hu : Mono u) :
    (ShortComplex.cokernelSequence u).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact u) hu inferInstance

/-- The complex of stalks of the cokernel sequence is a complex: the stalk of the cokernel
projection kills the image of the stalk of the monomorphism. -/
theorem stalkMapL_cokernelπ_stalkMapL
    (z : ↑(TopCat.Presheaf.stalk M.val.presheaf y)) :
    PresheafOfModules.stalkMapL y (Limits.cokernel.π u).val
        (PresheafOfModules.stalkMapL y u.val z) = 0 :=
  congrArg (fun φ : _ ⟶ _ => ModuleCat.Hom.hom φ z)
    ((ShortComplex.cokernelSequence u).map
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (ringSheafOfComm Oc) y)).zero

/-- The stalk functor carries the cokernel sequence of a monomorphism to a short exact sequence. -/
private theorem shortExact_map_stalkFunctor_cokernelSequence (hu : Mono u) :
    ((ShortComplex.cokernelSequence u).map
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (ringSheafOfComm Oc) y)).ShortExact :=
  (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact
    (ShortComplex.cokernelSequence u)).1 (shortExact_cokernelSequence u hu) y

/-- **The stalk of the cokernel projection of a monomorphism is surjective**, short exactness of
the cokernel sequence being a stalkwise condition. -/
theorem surjective_stalkMapL_cokernelπ (hu : Mono u) :
    Function.Surjective (PresheafOfModules.stalkMapL y (Limits.cokernel.π u).val) := by
  have h := shortExact_map_stalkFunctor_cokernelSequence u y hu
  intro q
  exact (h.moduleCat_surjective_g q).elim fun w hw => ⟨w, hw⟩

/-- **The stalk of the cokernel projection of a monomorphism has kernel the image of the stalk of
the monomorphism**, short exactness of the cokernel sequence being a stalkwise condition. -/
theorem exists_stalkMapL_eq_of_stalkMapL_cokernelπ_eq_zero (hu : Mono u)
    (w : ↑(TopCat.Presheaf.stalk N.val.presheaf y))
    (hw : PresheafOfModules.stalkMapL y (Limits.cokernel.π u).val w = 0) :
    ∃ z, PresheafOfModules.stalkMapL y u.val z = w := by
  have h := shortExact_map_stalkFunctor_cokernelSequence u y hu
  exact ((ShortComplex.moduleCat_exact_iff _).1 h.exact w hw).elim fun z hz => ⟨z, hz⟩

end Cokernel

end DCAG.AlgebraicGeometry.ProjEulerSequence

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/UniformVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Vanishing of a module is a local property

`DCAG.AlgebraicGeometry.UniformVanishing.isZero_of_isZero_restrict`: a module on a scheme whose
restrictions to the members of an open covering are zero is zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.UniformVanishing

variable {X S : Scheme.{u}}

/-- A module on a scheme whose restrictions to the members of an open covering are zero is zero. -/
@[sga "4 IV 8.5.1" "partial"]
theorem isZero_of_isZero_restrict {T : Scheme.{u}} {I : Type*} (U : I → T.Opens)
    (hU : iSup U = ⊤) (M : T.Modules)
    (hrest : ∀ i, IsZero ((Scheme.Modules.restrictFunctor (U i).ι).obj M)) : IsZero M := by
  have hstalk (x : T) : IsZero (M.presheaf.stalk x) := by
    have hxcover : x ∈ ⋃ i, (U i : Set T) := by
      have hx : x ∈ (iSup U : T.Opens) := by rw [hU]; simp
      simpa using hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxcover
    let y : (U i : Scheme) := ⟨x, hxi⟩
    have hz : IsZero
        (((Scheme.Modules.restrictFunctor (U i).ι).obj M).presheaf.stalk y) :=
      Functor.map_isZero
        (Scheme.Modules.toPresheaf (U i : Scheme) ⋙
          TopCat.Presheaf.stalkFunctor.{u} Ab (y : TopCat.of (U i : Scheme))) (hrest i)
    exact IsZero.of_iso hz
      ((Scheme.Modules.restrictStalkNatIso (U i).ι y).app M).symm
  have hF := (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} _)).mpr hstalk
  have hP : IsZero ((Scheme.Modules.toPresheaf T).obj M) :=
    Functor.map_isZero (TopCat.Sheaf.forget Ab.{u} _) hF
  exact (IsZero.iff_id_eq_zero M).mpr
    ((Scheme.Modules.toPresheaf T).map_injective (hP.eq_of_src _ _))

end DCAG.AlgebraicGeometry.UniformVanishing

end

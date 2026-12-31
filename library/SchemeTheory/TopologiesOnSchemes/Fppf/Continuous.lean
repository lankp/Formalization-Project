/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Continuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# The inclusion of a big fppf site into all schemes is continuous

Let `Sch_κ` be the category of a big fppf site. The inclusion `Sch_κ ⥤ Sch` is continuous for the
fppf topologies, and so is `Sch_κ/S ⥤ Sch/S`. So the functor of points of any `S`-scheme is a sheaf
on the big fppf site of `S`.

## Main results

* `AlgebraicGeometry.BigFppfSite.isContinuous_inclusion`: the inclusion is continuous.
* `AlgebraicGeometry.BigFppfOver.isContinuous_post_inclusion`: the functor on slices is continuous.
* `AlgebraicGeometry.BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj`: the functor of points
  of an `S`-scheme is a sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace BigFppfSite

/-- The chosen covering families of a big fppf site generate fppf covering sieves of
schemes. -/
theorem precoverage_le_comap_fppfTopology (B : BigFppfSite.{u}) :
    B.precoverage ≤ Scheme.fppfTopology.toPrecoverage.comap B.inclusion := by
  rintro X _ ⟨E, rfl, hE⟩
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff]
  exact Precoverage.generate_mem_toGrothendieck hE.1

/-- The inclusion of the category of a big fppf site into all schemes is continuous. -/
instance isContinuous_inclusion (B : BigFppfSite.{u}) :
    B.inclusion.IsContinuous B.topology Scheme.fppfTopology := by
  have hcomap : B.inclusion.IsContinuous
      (Scheme.fppfTopology.toPrecoverage.comap B.inclusion).toGrothendieck
      Scheme.fppfTopology.toPrecoverage.toGrothendieck :=
    Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ le_rfl
  refine ⟨fun P ↦ (isSheaf_iff_isSheaf_of_type _ _).mp ?_⟩
  refine Presheaf.IsSheaf.of_le
    (Precoverage.toGrothendieck_mono B.precoverage_le_comap_fppfTopology)
    (B.inclusion.op_comp_isSheaf_of_isSheaf _ Scheme.fppfTopology.toPrecoverage.toGrothendieck
      P.obj ?_)
  exact Presheaf.IsSheaf.of_le
    (GrothendieckTopology.toGrothendieck_toPrecoverage_le Scheme.fppfTopology) P.property

/-- The inclusion of the underlying category of a big fppf site into all schemes preserves
`1`-hypercovers of the size of the site. -/
instance preservesOneHypercovers_inclusion (B : BigFppfSite.{u}) :
    Functor.PreservesOneHypercovers.{u + 1} B.inclusion B.topology Scheme.fppfTopology :=
  Functor.PreservesOneHypercovers.of_coverPreserving (CoverPreserving.of_isContinuous _ _ _)

end BigFppfSite

section Over

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace BigFppfOver

/-- The functor from the big fppf site of `S` to all `S`-schemes is continuous for the
localized fppf topologies. -/
instance isContinuous_post_inclusion :
    (Over.post (X := B.obj hS) B.inclusion).IsContinuous (BigFppfOver.topology B S hS)
      (Scheme.fppfTopology.over S) :=
  inferInstanceAs ((Over.post (X := B.obj hS) B.inclusion).IsContinuous
    (BigFppfOver.topology B S hS)
    (Scheme.fppfTopology.over (B.inclusion.obj (B.obj hS))))

/-- The restricted functor of points of an arbitrary `S`-scheme is a sheaf on the big fppf
site of `S`; the scheme `R` need not belong to the site. -/
theorem isSheaf_post_inclusion_op_comp_yoneda_obj (R : Over S) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS)
      ((Over.post B.inclusion).op ⋙ yoneda.obj R) :=
  (Over.post (X := B.obj hS) B.inclusion).op_comp_isSheaf_of_isSheaf
    (BigFppfOver.topology B S hS) (Scheme.fppfTopology.over S) _
    ((isSheaf_iff_isSheaf_of_type (Scheme.fppfTopology.over S) _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := Scheme.fppfTopology.over S) _))

end BigFppfOver

end Over

end AlgebraicGeometry

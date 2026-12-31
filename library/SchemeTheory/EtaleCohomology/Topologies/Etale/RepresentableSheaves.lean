/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/RepresentableSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.FpqcSmallEtaleSheaf
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleEtaleSheafPullback

/-!
# Representable presheaves are étale sheaves

## Main results

* `AlgebraicGeometry.Scheme.etaleTopology_subcanonical`: the étale topology on the category of
  schemes is subcanonical.
* `AlgebraicGeometry.Scheme.smallEtaleTopology_subcanonical`: so is the small étale site of a
  scheme.

## References

* [Stacks Project, Tag 03O4](https://stacks.math.columbia.edu/tag/03O4)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The étale topology on the category of schemes is subcanonical. -/
instance etaleTopology_subcanonical : Scheme.etaleTopology.{u}.Subcanonical :=
  GrothendieckTopology.Subcanonical.of_le DCAG.Sites.etaleTopology_le_fpqcTopology

/-- The small étale site of a scheme is subcanonical. -/
instance smallEtaleTopology_subcanonical (S : Scheme.{u}) :
    (Scheme.smallEtaleTopology S).Subcanonical :=
  have := Scheme.Etale.forget_isContinuous S
  GrothendieckTopology.subcanonical_of_full_of_faithful (Scheme.Etale.forget S)
    (Scheme.smallEtaleTopology S) (Scheme.etaleTopology.{u}.over S)

end AlgebraicGeometry.Scheme

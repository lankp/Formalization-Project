/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Sheafification/SmallEtaleAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Sheafification of abelian presheaves on the small étale site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme

/-- Presheaves of abelian groups on the small étale site of a scheme have a sheafification, for
groups in a universe that contains that of the objects of the site. -/
instance (priority := low) hasSheafify_smallEtaleTopology (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} :=
  letI : HasSheafify ((equivSmallModel.{max (u + 1) v} X.Etale).inverse.inducedTopology
      X.smallEtaleTopology) AddCommGrpCat.{max (u + 1) v} := inferInstance
  hasSheafifyEssentiallySmallSite.{u, _, u + 1, _, max (u + 1) v} X.smallEtaleTopology _

end AlgebraicGeometry.Scheme

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/EtaleZariskiCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Intersections of open subschemes as fibre products
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The intersection of two open subschemes `U` and `V` of `W`, as a cone over `U ⟶ W ⟵ V`. -/
def opensInfPullbackCone {U V W : S.Opens} (f : U ⟶ W) (g : V ⟶ W) : PullbackCone f g :=
  PullbackCone.mk (homOfLE inf_le_left : U ⊓ V ⟶ U)
    (homOfLE inf_le_right : U ⊓ V ⟶ V) (Subsingleton.elim _ _)

/-- In the category of open subschemes, `U ∩ V` is the fibre product of `U` and `V` over `W`. -/
def isLimitOpensInfPullbackCone {U V W : S.Opens} (f : U ⟶ W) (g : V ⟶ W) :
    IsLimit (opensInfPullbackCone f g) :=
  PullbackCone.IsLimit.mk _ (fun s ↦ homOfLE (le_inf (s.fst).le (s.snd).le))
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)

end AlgebraicGeometry

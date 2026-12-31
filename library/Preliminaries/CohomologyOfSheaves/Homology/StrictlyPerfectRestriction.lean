/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Restriction of sheaves of modules along an open embedding

## Main definitions

* `DCAG.SheafOfModules.restrictSheafOfRings`: the restriction of a sheaf of rings along an open
  embedding of topological spaces.
* `DCAG.SheafOfModules.restrictSheafOfModules`: the restriction of sheaves of modules along an open
  embedding, as a functor to modules over the restricted sheaf of rings.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Topology

universe w r t

namespace DCAG.SheafOfModules

variable {Y Z : TopCat.{t}} {f : Z ⟶ Y} (hf : IsOpenEmbedding f)
  (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{r})

/-- The restriction of a sheaf of rings on `Y` along an open embedding `f : Z ⟶ Y`. Its sections
over an open `V` of `Z` are the sections over `f(V)`. -/
def restrictSheafOfRings : Sheaf (Opens.grothendieckTopology Z) RingCat.{r} :=
  letI := hf.functor_isContinuous
  (hf.functor.sheafPushforwardContinuous RingCat.{r}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)).obj R

/-- The restriction of sheaves of modules along an open embedding `f : Z ⟶ Y`. -/
def restrictSheafOfModules :
    _root_.SheafOfModules.{w} R ⥤ _root_.SheafOfModules.{w} (restrictSheafOfRings hf R) :=
  letI := hf.functor_isContinuous
  _root_.SheafOfModules.pushforward (F := hf.functor) (𝟙 (restrictSheafOfRings hf R))

/-- Restriction of sheaves of modules along an open embedding is additive. -/
instance restrictSheafOfModules_additive : (restrictSheafOfModules.{w} hf R).Additive where
  map_add := by intros; ext; rfl

end DCAG.SheafOfModules

end

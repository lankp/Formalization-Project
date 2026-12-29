/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjEulerSequence/ExteriorPowerMono.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.StalkSplitting
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The exterior powers of a stalkwise split injection, and the first arrow of the Euler sequence

Let `X` be a topological space, `O♯` a sheaf of commutative rings on it and `f : M ⟶ N` a
morphism of sheaves of `O♯`-modules. Monomorphy of `f` is a stalkwise condition, and so is
monomorphy of the induced map `⋀ᵖ f : ⋀ᵖ M ⟶ ⋀ᵖ N`; but injectivity of a linear map does not by
itself make the induced map on exterior powers injective. What does suffice is a *retraction*: if
`g ∘ f = id` then `⋀ᵖ g ∘ ⋀ᵖ f = id`, so `⋀ᵖ f` is injective. Hence a morphism of sheaves of
modules whose stalk map is a split injection at every point has monomorphic exterior powers in
every degree.

The stalk of the functorial exterior power of `f` is the exterior power of the stalk of `f`,
under the identification `(⋀ᵖ M)_x ≅ ⋀ᵖ(M_x)` of Stacks Tag 01CH.

The Euler sequence of projective space splits on every stalk
(`DCAG.AlgebraicGeometry.ProjEulerSequence.eulerStalkSplitting`), so

`0 ⟶ ⋀ᵖ Ω_{X/R} ⟶ ⋀ᵖ (𝒪_X(-1)^{⊕ (n+1)})`

is exact on the left for every `p`.

## Main results

* `SheafOfModules.exists_germ_eq_family`: a finite family of germs is a family of germs of
  sections over one common neighbourhood.

## Implementation notes

Rewriting inside these goals, and `rcases`/`obtain` on an existential, exhausts the default
heartbeat budget while building a motive, so the proofs are chains of `Eq.trans` and `congrArg`,
and existentials are eliminated with `Exists.elim`. The degree of a homogeneous piece is `(p : ℤ)`
for `p : ℕ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

/-! ### Naturality of the stalk of an exterior power -/

section Naturality

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M N : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  {A B : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (gen : M ⟶ A.piece 1) (gen' : N ⟶ B.piece 1)

/-- A finite family of germs at `x` is a family of germs of sections over one common
neighbourhood of `x`. -/
theorem exists_germ_eq_family (K : SheafOfModules.{u}
    (toRingCat (Opens.grothendieckTopology ↥X) Osharp)) (x : ↥X) (p : ℕ)
    (v : Fin p → ↑(TopCat.Presheaf.stalk K.val.presheaf x)) :
    ∃ (U : Opens ↥X) (hx : x ∈ U) (s : Fin p → K.val.obj (op U)),
      ∀ i, TopCat.Presheaf.germ K.val.presheaf U x hx (s i) = v i := by
  choose U hU s hs using fun i : Fin p => TopCat.Presheaf.exists_germ_eq K.val.presheaf (v i)
  have hW : x ∈ (⨅ i, U i : Opens ↥X) := by
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.2 hU
  exact ⟨_, hW, fun i => K.val.map (homOfLE (iInf_le U i)).op (s i), fun i =>
    (TopCat.Presheaf.germ_res_apply K.val.presheaf (homOfLE (iInf_le U i)) x hW (s i)).trans
      (hs i)⟩

end Naturality

end SheafOfModules

end

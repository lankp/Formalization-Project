/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/PushforwardVanishingOnACover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.RightDerivedSectionsEssentiallySmall
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.HigherDirectImageLocalVanishing

/-!
# A higher direct image vanishes if cohomology vanishes on a covering family

Let `u : 𝒟 ⥤ 𝒞` be a continuous functor of sites and `ε_* = u^s` the induced direct image of
abelian sheaves. We prove that `R^p ε_* F = 0` as soon as every object `V` of `𝒟` has a covering
sieve all of whose members `W` satisfy `H^p(u(W), F) = 0`.

## Main results

* `DCAG.Cohomology.HigherDirectImageOnACover.isZero_pushforwardCohomologyPresheaf_obj`: the
  value at `V` of the `p`-th cohomology presheaf of the direct image is zero as soon as
  right-derived sections over `u(V)` vanish.
* `DCAG.Cohomology.HigherDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve`: the
  same with the covering family given as a presieve.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 01FW](https://stacks.math.columbia.edu/tag/01FW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SheafifiedHigherDirectImage

universe t v₁ u₁ v₂ u₂

namespace DCAG.Cohomology.HigherDirectImageOnACover

section Sections

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology D} {K : GrothendieckTopology C}
  (u : D ⥤ C) [u.IsContinuous J K]
  [HasSheafify J AddCommGrpCat.{t}] [HasSheafify K AddCommGrpCat.{t}]
  [J.HasSheafCompose (forget AddCommGrpCat.{t})]
  [EnoughInjectives (Sheaf K AddCommGrpCat.{t})]

/-- The `p`-th cohomology presheaf of a direct image vanishes at `V` as soon as right-derived
sections over `u(V)` vanish. -/
public theorem isZero_pushforwardCohomologyPresheaf_obj (p : ℕ)
    (F : Sheaf K AddCommGrpCat.{t}) (V : D)
    (h : IsZero ((((sheafSections K AddCommGrpCat.{t}).obj
      (op (u.obj V))).rightDerived p).obj F)) :
    IsZero ((((pushforwardCohomologyPresheaf (K := K) AddCommGrpCat.{t} u).rightDerived
      p).obj F).obj (op V)) :=
  h.of_iso ((pushforwardCohomologyPresheafEvaluationIso AddCommGrpCat.{t} u p V).app F).symm

/-- If each object `V` of the target site has a presieve generating a covering sieve, all of
whose members `W` have `R^p Γ(u(W), F) = 0`, then `R^p ε_* F = 0`. -/
public theorem isZero_rightDerived_pushforward_of_presieve (p : ℕ)
    (F : Sheaf K AddCommGrpCat.{t})
    (h : ∀ V : D, ∃ P : Presieve V, Sieve.generate P ∈ J V ∧
      ∀ ⦃W : D⦄ (g : W ⟶ V), P g →
        IsZero ((((sheafSections K AddCommGrpCat.{t}).obj
          (op (u.obj W))).rightDerived p).obj F)) :
    IsZero (((u.sheafPushforwardContinuous AddCommGrpCat.{t} J K).rightDerived p).obj F) := by
  refine isZero_rightDerived_pushforward_of_locallyZero u p F (fun V ξ ↦ ?_)
  obtain ⟨P, hgen, hvan⟩ := h V
  exact J.superset_covering ((Sieve.generate_le_iff P _).mpr (fun W g hg ↦
    (AddCommGrpCat.subsingleton_of_isZero
      (isZero_pushforwardCohomologyPresheaf_obj u p F W (hvan g hg))).elim _ _)) hgen

end Sections

end DCAG.Cohomology.HigherDirectImageOnACover

end

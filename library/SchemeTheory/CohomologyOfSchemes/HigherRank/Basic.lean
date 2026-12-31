/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherRank/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.HigherRankIrreducibleCriterion

/-!
# Properties of coherent modules on a Noetherian scheme

## Main results

* `DCAG.AlgebraicGeometry.HigherRankCriterion.property_higher_rank`: a property of coherent modules
  on a Noetherian scheme holds for all of them if it is stable under extensions and direct summands
  of powers and holds, for every integral closed subscheme, for one module with support this
  subscheme.

## References

* [Stacks Project, Tag 01YM](https://stacks.math.columbia.edu/tag/01YM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.HigherRankCriterion

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

/-- **Stacks 01YM.** Let `X` be a Noetherian scheme and `P` a property of the coherent modules on
`X` such that `P` holds for the zero module, is stable under extensions, and holds for `F` if it
holds for a power `F^{n + 1}`.  Suppose that for every integral closed subscheme `Z` with generic
point `ξ` there is a coherent module `G` with support `Z` whose stalk at `ξ` is annihilated by the
maximal ideal, and for every ideal `J` with `J_ξ = 𝒪_ξ` a quasi-coherent submodule `G' ⊆ J G` with
`G'_ξ = G_ξ` and `P G'`.  Then `P` holds for all coherent modules. -/
@[stacks 01YM]
theorem property_higher_rank (X : Scheme.{u}) [IsNoetherian X]
    (P : X.Modules → Prop)
    (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (hsum : ∀ F : X.Modules, F.IsCoherent →
      (∃ n : ℕ, P (∏ᶜ fun _ : Fin (n + 1) => F)) → P F)
    (hgeneric : ∀ (I : X.IdealSheafData) [IsIntegral I.subscheme],
      ∃ G : X.Modules, G.IsCoherent ∧
        (∀ x : X, x ∈ I.support ↔ Nontrivial (G.presheaf.stalk x)) ∧
        DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G
          (I.subschemeι (genericPoint I.subscheme)) ∧
        (∀ J : X.IdealSheafData,
          I.subschemeι (genericPoint I.subscheme) ∉ J.support →
          ∃ G' : G.Submodule,
            G'.toSheafOfModules.IsQuasicoherent ∧
            (∀ (U : X.affineOpens) (s : Γ(G'.toSheafOfModules, U.1)),
              (Scheme.Modules.Hom.app G'.ι U.1 s : Γ(G, U.1)) ∈
                J.ideal U • (⊤ : Submodule Γ(X, U.1) Γ(G, U.1))) ∧
            Function.Surjective
              (((TopCat.Presheaf.stalkFunctor Ab
                (I.subschemeι (genericPoint I.subscheme))).map
                  (Scheme.Modules.Hom.mapPresheaf G'.ι)).hom) ∧
            P G'.toSheafOfModules)) :
    ∀ F : X.Modules, F.IsCoherent → P F := by
  have key (C : Closeds X) : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z],
      (Scheme.Hom.ker i).support = C → ∀ H : (SheafOfModules.unit Z.ringCatSheaf).Submodule,
        H.toSheafOfModules.IsQuasicoherent →
        P ((Scheme.Modules.pushforward i).obj H.toSheafOfModules) := by
    induction C using (wellFounded_lt (α := Closeds X)).induction with
    | _ C ih =>
      intro Z i _ _ hC H _
      have : IsIntegral (Scheme.Hom.ker i).subscheme := IsIntegral.of_isIso i.toImage
      have hrange : Set.range i.base = C := by
        rw [← hC, Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
      have hξ := (genericPoint_spec (Scheme.Hom.ker i).subscheme).image
        (Scheme.Hom.ker i).subschemeι.continuous
      rw [Set.image_univ, (Scheme.Hom.ker i).subschemeι.isClosedEmbedding.isClosed_range.closure_eq,
        Scheme.IdealSheafData.range_subschemeι, hC] at hξ
      obtain ⟨G, hG, hsupp, hann, hGJ⟩ := hgeneric (Scheme.Hom.ker i)
      exact HigherRankIrreducibleDevissage.property_irreducible_higher_rank X (C : Set X)
        C.isClosed _ hξ P hzero hext hsum
        (fun J _ hle hne H' _ => ih J.support (lt_of_le_of_ne hle fun h => hne (congrArg _ h))
          J.subschemeι (by simp) H' inferInstance)
        ⟨G, hG, by rw [← hC]; exact hsupp, hann, hGJ⟩ _
        (ClosedImmersionCoherentImage.isCoherent_pushforward_ideal i H)
        fun x hx => hrange ▸ CoherentDevissage.supp_pushforward_subset_range i
          H.toSheafOfModules ((SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).2 hx)
  exact CoherentDevissage.property_of_isCoherent X P hzero hext
    fun i _ _ H hH => key _ i rfl H hH

end DCAG.AlgebraicGeometry.HigherRankCriterion

end

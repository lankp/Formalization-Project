/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineVanishingUnbounded.Tower
public import SchemeTheory.CohomologyOfSchemes.TruncationTowerAnyModel
public import Preliminaries.DerivedCategories.HomotopyLimit
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# From the truncation tower to the unbounded affine vanishing comparison

`library/SchemeTheory/CohomologyOfSchemes/AffineVanishingUnbounded/Tower.lean` runs the
`E = R\lim \tau_{\geq -n}E` argument of [Stacks, Tag 08D4] over an affine base and reduces the
invertibility of the comparison
$$ Q(\Gamma(\operatorname{Spec} R, \widetilde{M}^\bullet)) \longrightarrow R\Gamma(E),
   \qquad E = Q(\widetilde{M}^\bullet), $$
to the geometric input that `E` *is* the derived limit of the tower of its truncations. It takes
that input in the shape [Stacks, Tag 070F] and [Stacks, Tag 070M] deliver it — a tower `𝓘` of
bounded below complexes with `Γ`-acyclic terms, quasi-isomorphisms from the sheafified algebraic
truncations onto its terms, *and a presented derived-limit triangle for `𝓘 ⋙ Q` whose cone is the
canonical one*.

`library/SchemeTheory/CohomologyOfSchemes/TruncationTowerAnyModel.lean` proves
[Stacks, Tag 08D3] — but about `truncGETower`, the tower `n ↦ \tau_{\geq -n}E` inside the derived
category, and in the form *every presented derived limit of that tower receives an isomorphism
from `E`*. This file closes the gap between the two shapes, in two steps.

1. **Tag 08D3 in canonical form.** Products in `D(\mathcal{O}_X)` exist, so the truncation tower
   has *some* derived limit; the canonical cone `(\pi_{\tau_{\geq -n}})_n : E \to \prod
   \tau_{\geq -n}E` kills the Milnor difference map, because
   `TStructure.π_natTransTruncGEOfLE_app` says the truncation maps are compatible with the
   transitions, so it factors through that limit; Tag 08D3 makes the factorization invertible;
   and transporting the triangle along it exhibits **`E` itself** as a derived limit of
   `truncGETower`, with the canonical truncation maps as its projections. That is
   `DCAG.TruncationTower.exists_isDerivedLimit_truncGETower_of_isQuasicoherent`.
2. **Transport along an isomorphism of towers.** A presented derived-limit triangle for one
   `ℕᵒᵖ`-tower transports to any objectwise-isomorphic one whose isomorphisms commute with the
   successor transitions, the product comparison being carried by `HasLimit.isoOfNatIso`, and the
   normalization of the cone transports with it. That is
   `DCAG.DerivedLimit.exists_distTriang_of_towerIso`, and the proof is the product-comparison
   transport of
   `DCAG.TruncationTower.isIso_to_isDerivedLimit_truncGETower` with the comparison functor
   replaced by the identity and the tower isomorphism no longer required to be natural.

Composing the two discharges the derived-limit hypothesis of
`library/SchemeTheory/CohomologyOfSchemes/AffineVanishingUnbounded/Tower.lean` outright. What is
left of
the geometric input is purely local: a tower `𝓘` of `Γ`-acyclic resolutions of the sheafified
truncations (hypotheses `𝓘`, `hGE`, `hac`, `g`, `hg`), isomorphisms `ι` identifying `Q(𝓘_n)`
with `\tau_{\geq -n}E` under the canonical maps (`hι`), and the compatibility of the resolutions
with the transitions of the tower (`hnat`). No statement about derived limits, countable products
or Mittag-Leffler systems remains among the hypotheses.

## Main results

* `DCAG.TruncationTower.exists_isDerivedLimit_truncGETower_of_isQuasicoherent` —
  **[Stacks, Tag 08D3] in canonical form**: an object of `D(\mathcal{O}_X)` with quasi-coherent
  cohomology is a derived limit of the tower of its truncations from below, with the canonical
  truncation maps as the projections of the cone.

## Implementation notes

*Why the transport lemma takes objectwise isomorphisms rather than a natural isomorphism of
functors.* The tower it is applied to is `truncGETower`, built by
`CategoryTheory.Functor.ofOpSequence`, and the data available on the geometric side is one
isomorphism per natural number together with one square per successor. Promoting that to a
natural isomorphism of functors `ℕᵒᵖ ⥤ D` would require naturality for every `≤`, which is an
induction with nothing to gain: the product comparison and the Milnor difference map involve only
the successor transitions.

*Why three steps are in term mode.* `rw` builds its motive at `implicit` transparency, and
`(truncGETower A E).obj ⟨n⟩` is only semireducibly `(TStructure.t.truncGE (-n)).obj E`. So
`rw [← Category.assoc]` fails on goals whose middle object is written the first way, with the
misleading message that the pattern `?f ≫ ?g ≫ ?h` does not occur in a goal that visibly
contains it; the successor square in the last proof is therefore assembled from `congrArg`,
`Eq.trans` and `Category.assoc` as terms. For the same reason the canonical cone of the second
result is obtained as an existential — `Pi.lift` of the truncation maps, together with its
projection formula — rather than written into the proof, so that no rewrite ever has to abstract
over the mismatched spelling.

*Quasi-coherence of cohomology.* The quasi-coherent modules are a weak Serre class
(`DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerreClass`), hence closed
under kernels and cokernels, and the cohomology of a complex is a cokernel of a map into a
kernel; `DerivedCategory.homologyFunctorFactors` transfers that to the derived category.

## References

* [Stacks Project, Tag 08D3](https://stacks.math.columbia.edu/tag/08D3)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08TC](https://stacks.math.columbia.edu/tag/08TC)
* [Stacks Project, Tag 070F](https://stacks.math.columbia.edu/tag/070F)
* [Stacks Project, Tag 070M](https://stacks.math.columbia.edu/tag/070M)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated AlgebraicGeometry DerivedCategory
open DCAG.DerivedLimit

universe v u

namespace DCAG.TruncationTower

/-- **[Stacks, Tag 08D3] in canonical form.** An object `E` of `D(𝒪_X)` with quasi-coherent
cohomology, whose tower of truncations from below has a product, *is* a derived limit of that
tower: there is a distinguished triangle
`E ⟶ ∏ τ_{≥ -n}E ⟶ ∏ τ_{≥ -n}E ⟶ E⟦1⟧` whose middle map is the Milnor difference map and whose
first map has the canonical truncation maps `π_{τ_{≥ -n}}` as its components.

`DCAG.TruncationTower.isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent` says that every
*presented* derived limit of the tower receives an isomorphism from `E`. The tower has some
derived limit `L` because the product exists; the canonical cone kills the difference map, by
compatibility of the truncation maps with the transitions, hence factors through `L`; the cited
form of the tag makes that factorization invertible; and the triangle of `L` is transported along
it. -/
theorem exists_isDerivedLimit_truncGETower_of_isQuasicoherent
    (X : Scheme.{u}) (E : DerivedCategory X.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent)
    [HasProduct fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩] :
    ∃ (p : E ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩)
      (δ : (∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk p (Pi.lift fun n : ℕ ↦
          Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n -
            Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) (n + 1) ≫
              (truncGETower X.Modules E).map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory X.Modules) ∧
        ∀ n : ℕ, p ≫ Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
          (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
  obtain ⟨L, q, δ, hT⟩ := exists_isDerivedLimit (truncGETower X.Modules E)
  obtain ⟨u, hu⟩ : ∃ u : E ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩,
      ∀ n : ℕ, u ≫ Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E :=
    ⟨Pi.lift fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E,
      fun n ↦ Pi.lift_comp_π _ n⟩
  have hu0 : u ≫ (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) (n + 1) ≫
          (truncGETower X.Modules E).map (homOfLE (Nat.le_succ n)).op) = 0 := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, hu n, ← Category.assoc, hu (n + 1),
      truncGETower_map_homOfLE_succ, zero_comp]
    exact sub_eq_zero_of_eq (TStructure.t.π_natTransTruncGEOfLE_app _ _ _ E).symm
  obtain ⟨c, hc0⟩ := Triangle.coyoneda_exact₂ _ hT u hu0
  dsimp only [Triangle.mk_mor₁] at hc0
  have hc : ∀ n : ℕ, c ≫ q ≫
      Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
    intro n
    rw [← Category.assoc, ← hc0]
    exact hu n
  have hiso : IsIso c :=
    isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent X E hE L c q δ hT hc
  refine ⟨c ≫ q, δ ≫ (inv c)⟦(1 : ℤ)⟧', ?_, fun n ↦ (Category.assoc c q _).trans (hc n)⟩
  refine isomorphic_distinguished _ hT _ ?_
  refine Triangle.isoMk _ _ (asIso c) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · dsimp only [Triangle.mk_mor₁, Iso.refl_hom, asIso_hom]
    rw [Category.comp_id]
  · dsimp only [Triangle.mk_mor₂, Iso.refl_hom]
    rw [Category.comp_id, Category.id_comp]
  · dsimp only [Triangle.mk_mor₃, Iso.refl_hom, asIso_hom]
    rw [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

end DCAG.TruncationTower

end

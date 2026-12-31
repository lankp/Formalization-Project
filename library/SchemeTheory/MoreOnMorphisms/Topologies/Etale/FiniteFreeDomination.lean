/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/FiniteFreeDomination.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine

/-!
# Refinement of étale coverings by finite locally free morphisms

## Main results

* `DCAG.Topologies.Etale.exists_zariski_finiteLocallyFree_refinement`: an étale covering of `S` is
  refined by a family `W_{j,k} ⟶ W_j ⟶ V_j ⟶ S` with Zariski coverings `{V_j ⟶ S}` and `{W_{j,k} ⟶
  W_j}` and surjective finite locally free morphisms `W_j ⟶ V_j`.

## References

* [Stacks Project, Tag 02LI](https://stacks.math.columbia.edu/tag/02LI)
* [Stacks Project, Tag 02LH](https://stacks.math.columbia.edu/tag/02LH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u w

namespace DCAG.Topologies.Etale

/-- Let `g : U ⟶ V` be étale and `v` in its image.  Then `v` has an affine
open neighbourhood in the image of `g`. -/
private lemma exists_isAffineOpen_subset_range {U V : Scheme.{u}} (g : U ⟶ V) [Etale g]
    (u : U) : ∃ W : V.Opens, IsAffineOpen W ∧ g u ∈ W ∧ (W : Set V) ⊆ Set.range g := by
  have hopen : IsOpen (Set.range g) := by
    simpa only [Set.image_univ] using g.isOpenMap _ isOpen_univ
  obtain ⟨W, hW, hu, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show g u ∈ (⟨Set.range g, hopen⟩ : V.Opens) from ⟨u, rfl⟩)
  exact ⟨W, hW, hu, hle⟩

/-- Let `f : X ⟶ S` be étale and `s = f x`.  Then `s` has an affine open neighbourhood `V` with a
surjective étale morphism `U ⟶ V`, `U` affine, that factors through `f`. -/
private lemma exists_affine_etale_neighborhood
    {S X : Scheme.{u}} {s : S} (f : X ⟶ S) [Etale f] (x : X) (hx : f x = s) :
    ∃ (V : S.affineOpens) (_ : s ∈ V.1)
      (U : Scheme.{u}) (_ : IsAffine U) (q : U ⟶ V.1.toScheme)
      (_ : Etale q) (_ : Surjective q) (g : U ⟶ X),
        g ≫ f = q ≫ V.1.ι := by
  subst hx
  obtain ⟨V₀, hV₀, hfx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨U₀, hU₀, hxU₀, (hle : U₀ ≤ f ⁻¹ᵁ V₀)⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ V₀ from hfx)
  have : IsAffine U₀.toScheme := hU₀
  have : IsAffine V₀.toScheme := hV₀
  let g := f.resLE V₀ U₀ hle
  have : Etale g := inferInstanceAs (Etale (f.resLE V₀ U₀ hle))
  obtain ⟨W, hW, hxW, hWg⟩ := exists_isAffineOpen_subset_range g ⟨x, hxU₀⟩
  have : Surjective (g ∣_ W) := ⟨fun z ↦ by
    obtain ⟨a, ha⟩ := hWg z.2
    exact ⟨⟨a, show g a ∈ W from ha ▸ z.2⟩,
      Subtype.ext ((morphismRestrict_base_coe g W _).trans ha)⟩⟩
  have hfac : ((g ⁻¹ᵁ W).ι ≫ U₀.ι) ≫ f = (g ∣_ W ≫ (V₀.ι.isoImage W).hom) ≫ (V₀.ι ''ᵁ W).ι := by
    rw [Category.assoc, Category.assoc, Scheme.Hom.isoImage_hom_ι, morphismRestrict_ι_assoc,
      Scheme.Hom.resLE_comp_ι]
  exact ⟨⟨V₀.ι ''ᵁ W, hW.image_of_isOpenImmersion V₀.ι⟩,
    ⟨g ⟨x, hxU₀⟩, hxW, f.coe_resLE_apply hle _⟩, (g ⁻¹ᵁ W).toScheme, hW.preimage g,
    g ∣_ W ≫ (V₀.ι.isoImage W).hom, inferInstance, inferInstance, _, hfac⟩

/-- An affine open neighbourhood `V` of `s`, a surjective finite locally free morphism `W ⟶ V`, and
an open covering of `W` whose members all factor through one member of the family `E`. -/
private structure LocalRefinementAt {S : Scheme.{u}} (E : PreZeroHypercover.{w} S) (s : S) where
  /-- An affine open neighbourhood of `s` in `S`. -/
  V : S.affineOpens
  /-- The neighbourhood contains `s`. -/
  contains : s ∈ V.1
  /-- A scheme finite locally free over `V`. -/
  W : Scheme.{u}
  /-- The finite locally free morphism to `V`. -/
  p : W ⟶ V.1.toScheme
  /-- `p` is finite locally free. -/
  finiteLocallyFree : DCAG.Morphisms.IsFiniteLocallyFree p
  /-- `p` is surjective. -/
  surjective : Surjective p
  /-- A Zariski open covering of `W`. -/
  U : W.OpenCover.{u}
  /-- The index of a member of `E` through which the covering factors. -/
  i : E.I₀
  /-- The factorizations through that member. -/
  lift : ∀ k, U.X k ⟶ E.X i
  /-- The factorizations commute with the structure morphisms. -/
  comm : ∀ k, U.f k ≫ p ≫ V.1.ι = lift k ≫ E.f i

private lemma localRefinementAt_nonempty {S : Scheme.{u}} (E : PreZeroHypercover.{w} S)
    (hE : E.presieve₀ ∈ Scheme.etalePrecoverage S) (s : S) :
    Nonempty (LocalRefinementAt E s) := by
  classical
  have hdata := (Scheme.presieve₀_mem_precoverage_iff E).mp hE
  obtain ⟨i, x, hx⟩ := hdata.1 s
  have : Etale (E.f i) := hdata.2 i
  obtain ⟨V, hs, U, hU, q, hq, hqsurj, g, hfactor⟩ :=
    exists_affine_etale_neighborhood (E.f i) x hx
  have : IsAffine V.1.toScheme := V.2
  obtain ⟨T, p, hflf, hpsurj, 𝒯, -, g', hlift⟩ :=
    exists_isFiniteLocallyFree_surjective_finite_openCover_lift q
  exact ⟨⟨V, hs, T, p, hflf, hpsurj, 𝒯, i, fun k ↦ g' k ≫ g, fun k ↦ by
    simpa only [Category.assoc, hfactor] using congrArg (fun h ↦ h ≫ V.1.ι) (hlift k)⟩⟩

private noncomputable def localRefinementAt {S : Scheme.{u}} (E : PreZeroHypercover.{w} S)
    (hE : E.presieve₀ ∈ Scheme.etalePrecoverage S) (s : S) : LocalRefinementAt E s :=
  Classical.choice (localRefinementAt_nonempty E hE s)

/-- An étale covering of `S` is refined by a Zariski covering `{V_j ⟶ S}`, surjective finite locally
free morphisms `W_j ⟶ V_j`, and Zariski coverings of the `W_j`. -/
@[stacks 02LI]
theorem exists_zariski_finiteLocallyFree_refinement {S : Scheme.{u}}
    (E : PreZeroHypercover.{w} S) (hE : E.presieve₀ ∈ Scheme.etalePrecoverage S) :
    ∃ (V : S.OpenCover.{u}) (W : V.I₀ → Scheme.{u}) (p : ∀ j, W j ⟶ V.X j),
      (∀ j, DCAG.Morphisms.IsFiniteLocallyFree (p j)) ∧
        (∀ j, Surjective (p j)) ∧
          ∃ U : ∀ j, (W j).OpenCover.{u},
            Nonempty
              ((V.toPreZeroHypercover.bind fun j ↦
                (U j).toPreZeroHypercover.pushforward (p j)).Hom E) := by
  classical
  let D := localRefinementAt E hE
  let V : S.OpenCover.{u} :=
    { I₀ := S
      X := fun s ↦ (D s).V.1.toScheme
      f := fun s ↦ (D s).V.1.ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun s ↦ ⟨s, ⟨s, (D s).contains⟩, rfl⟩, fun s ↦ inferInstance⟩ }
  refine ⟨V, fun j ↦ (D j).W, fun j ↦ (D j).p, fun j ↦ (D j).finiteLocallyFree,
    fun j ↦ (D j).surjective, fun j ↦ (D j).U,
    ⟨{ s₀ := fun k ↦ (D k.1).i
       h₀ := fun k ↦ (D k.1).lift k.2
       w₀ := fun k ↦ ?_ }⟩⟩
  change (D k.1).lift k.2 ≫ E.f (D k.1).i = ((D k.1).U.f k.2 ≫ (D k.1).p) ≫ V.f k.1
  simpa [Category.assoc] using ((D k.1).comm k.2).symm

end DCAG.Topologies.Etale

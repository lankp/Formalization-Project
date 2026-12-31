/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings

/-!
# Open coverings on the big fppf site of a scheme

A scheme with a small open covering by schemes of a big fppf site lies in the site, and a jointly
surjective family of open immersions generates a covering sieve.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.homMk`: a morphism of schemes over `S`, as a morphism of that
  site.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_of_openCover`: a scheme with an open covering by schemes
  of the site, whose index set is smaller than the cofinality of the cutoff, lies in the site.
* `AlgebraicGeometry.BigFppfSite.ofArrows_mem_topology_of_isOpenImmersion`,
  `AlgebraicGeometry.BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion`: a jointly surjective
  family of open immersions generates a covering sieve.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 000Q](https://stacks.math.columbia.edu/tag/000Q)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- The open covering of `Y` given by a jointly surjective family of open immersions. -/
private def openCoverOfJointlySurjective {Y : Scheme.{u}} {ι : Type v} {X : ι → Scheme.{u}}
    (g : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hcov : ∀ y : Y, ∃ i, y ∈ Set.range (g i)) : Y.OpenCover.{v} where
  I₀ := ι
  X := X
  f := g
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hcov, fun i ↦ inferInstance⟩

/-- Let `X i ⟶ Y`, for `i : ι`, be a jointly surjective family of open immersions.  Then
`size Y ≤ max #ι (⨆ i, size (X i))`. -/
private lemma size_le_of_jointly_surjective {Y : Scheme.{u}} {ι : Type u} [Nonempty ι]
    {X : ι → Scheme.{u}} (g : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hcov : ∀ y : Y, ∃ i, y ∈ Set.range (g i)) :
    Y.size ≤ max #ι (⨆ i, (X i).size) := by
  refine (Scheme.size_le_of_iSup_eq_top (fun i ↦ (g i).opensRange)
    (openCoverOfJointlySurjective g hcov).iSup_opensRange).trans
    (max_le (le_max_left _ _) (ciSup_le' fun i ↦ ?_))
  rw [← Scheme.size_congr (g i).isoOpensRange]
  exact (le_ciSup Cardinal.bddAbove_of_small i).trans (le_max_right _ _)

/-- Let `X i ⟶ Y`, for `i : ι`, be a jointly surjective family of open immersions.  If each `X i`
lies in a big fppf site and `#ι` is smaller than the cofinality of the cutoff, then `Y` lies in the
site. -/
theorem BigFppfSite.contains_of_openCover (B : BigFppfSite.{u}) {Y : Scheme.{u}}
    {ι : Type u} [Nonempty ι] (hι : #ι < B.cutoff.ord.cof) {X : ι → Scheme.{u}}
    (g : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hcov : ∀ y : Y, ∃ i, y ∈ Set.range (g i)) (hX : ∀ i, B.Contains (X i)) :
    B.Contains Y :=
  (size_le_of_jointly_surjective g hcov).trans_lt
    (max_lt (hι.trans_le (Ordinal.cof_ord_le _)) (Cardinal.iSup_lt_of_lt_cof_ord hι hX))

/-- Let `X i ⟶ Y`, for `i : ι`, be a jointly surjective family of open immersions.  If `#ι` and the
sizes of all `X i` are at most a cardinal `μ` below the cutoff of a big fppf site, then `Y` lies in
the site. -/
theorem BigFppfSite.contains_of_openCover_of_size_le (B : BigFppfSite.{u})
    {Y : Scheme.{u}} {ι : Type u} [Nonempty ι] {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hι : #ι ≤ μ) {X : ι → Scheme.{u}} (g : ∀ i, X i ⟶ Y)
    [∀ i, IsOpenImmersion (g i)] (hcov : ∀ y : Y, ∃ i, y ∈ Set.range (g i))
    (hX : ∀ i, (X i).size ≤ μ) : B.Contains Y :=
  (size_le_of_jointly_surjective g hcov).trans_lt
    (max_lt (hι.trans_lt hμ) ((ciSup_le' hX).trans_lt hμ))

/-- A jointly surjective family of open immersions of a big fppf site generates a covering sieve. -/
theorem BigFppfSite.ofArrows_mem_topology_of_isOpenImmersion (B : BigFppfSite.{u})
    {T : B.Schemes} {ι : Type v} {X : ι → B.Schemes} (f : ∀ i, X i ⟶ T)
    (hf : ∀ i, IsOpenImmersion (B.inclusion.map (f i)))
    (hcov : ∀ x : B.inclusion.obj T, ∃ i, x ∈ Set.range (B.inclusion.map (f i))) :
    Sieve.ofArrows X f ∈ B.topology T := by
  have := hf
  let U := openCoverOfJointlySurjective (fun i ↦ B.inclusion.map (f i)) hcov
  obtain ⟨V, hV, htaut⟩ := exists_isCovering_tautologicallyEquivalent_openCover B T U
  refine B.topology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck ⟨V, rfl, hV⟩)
  rw [Sieve.generate_le_iff]
  rintro Z g ⟨j⟩
  obtain ⟨β, hβ⟩ := htaut.2
  obtain ⟨e, he⟩ := hβ j
  refine ⟨X (β j), B.inclusion.preimage
    (show B.inclusion.obj (V.X j) ⟶ B.inclusion.obj (X (β j)) from e.hom), f (β j), ⟨β j⟩,
    B.inclusion.map_injective ?_⟩
  rw [Functor.map_comp, B.inclusion.map_preimage]
  exact he

/-- A jointly surjective family of open immersions of the big fppf site of `S` generates a covering
sieve. -/
theorem BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) {T : BigFppfOver B S hS} {ι : Type v}
    {X : ι → BigFppfOver B S hS} (f : ∀ i, X i ⟶ T)
    (hf : ∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (f i)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (f i))) :
    Sieve.ofArrows X f ∈ BigFppfOver.topology B S hS T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact B.ofArrows_mem_topology_of_isOpenImmersion (fun i ↦ (f i).left) hf hcov

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of schemes over `S` to a scheme of a big fppf site, as a morphism of the big fppf
site of `S`. -/
def BigFppfOver.homMk {Y : Scheme.{u}} (hY : B.Contains Y) (p : Y ⟶ S)
    {T : BigFppfOver B S hS} (h : (BigFppfOver.toScheme B S hS).obj T ⟶ Y)
    (w : h ≫ p = B.inclusion.map T.hom) : T ⟶ siteObject B S hS hY p :=
  Over.homMk (ObjectProperty.homMk h) (by apply ObjectProperty.hom_ext; exact w)

/-- The morphism of schemes that underlies `BigFppfOver.homMk B S hS hY p h w` is `h`. -/
lemma BigFppfOver.toScheme_map_homMk {Y : Scheme.{u}} (hY : B.Contains Y) (p : Y ⟶ S)
    {T : BigFppfOver B S hS} (h : (BigFppfOver.toScheme B S hS).obj T ⟶ Y)
    (w : h ≫ p = B.inclusion.map T.hom) :
    (BigFppfOver.toScheme B S hS).map (BigFppfOver.homMk B S hS hY p h w) = h :=
  rfl

/-- A morphism of the big fppf site of `S` is determined by the morphism of schemes that underlies
it. -/
theorem BigFppfOver.map_toScheme_injective {T T' : BigFppfOver B S hS} :
    Function.Injective fun a : T ⟶ T' ↦ (BigFppfOver.toScheme B S hS).map a :=
  fun _ _ h ↦ (BigFppfOver.toScheme B S hS).map_injective h

end AlgebraicGeometry

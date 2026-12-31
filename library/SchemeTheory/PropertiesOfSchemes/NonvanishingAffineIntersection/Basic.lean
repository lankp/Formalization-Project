/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingAffineIntersection/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic

/-!
# The intersection of an affine open and a nonvanishing locus

Let `s` be a global section of an invertible module `M` on a scheme `X`. For every affine open `U`
the intersection `U ∩ X_s` is affine.

## Main results

* `DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nonvanishingOpen`: this statement.
* `DCAG.NonvanishingAffineIntersection.isCompact_nonvanishingLocus`: on a quasi-compact scheme,
  `X_s` is quasi-compact.

## References

* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.NonvanishingAffineIntersection

variable {X : Scheme.{u}} (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤))

/-! ### The local step -/

/-- Let `M` be trivial on an open `V`. If the basic open of a function `g` on an affine open lies in
`V`, then its intersection with `X_s` is affine. -/
theorem isAffineOpen_basicOpen_inf {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U))
    {V : X.Opens} (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V)
    (hgV : X.basicOpen g ≤ V) :
    IsAffineOpen (X.basicOpen g ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X M s) := by
  have key : X.basicOpen g ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X M s =
      X.basicOpen (DCAG.NonvanishingOpen.trivTop (t.comp (homOfLE hgV)) s) := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, DCAG.NonvanishingOpen.coe_nonvanishingOpen,
      Set.inter_comm]
    exact DCAG.NonvanishingOpen.nonvanishingLocus_inter (t.comp (homOfLE hgV)) s
  rw [key]
  exact (hU.basicOpen g).basicOpen _

/-! ### The covering step -/

/-- The functions `g` on `U` for which the intersection of the basic open of `g` with `X_s` is
affine. -/
def cutters (U : X.Opens) : Set Γ(X, U) :=
  {g | IsAffineOpen (X.basicOpen g ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X M s)}

/-- The basic opens of the functions in `cutters` cover an affine open `U`. -/
theorem self_le_iSup_basicOpen_cutters {U : X.Opens} (hU : IsAffineOpen U) :
    U ≤ ⨆ g : cutters M s U, X.basicOpen g.1 := by
  obtain ⟨V, hV, htriv⟩ := DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.2 M
  intro x hx
  obtain ⟨z, hz⟩ : ∃ z : X, x ∈ V z := Opens.mem_iSup.mp (hV ▸ Opens.mem_top x)
  obtain ⟨t⟩ := htriv z
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le (V := V z) ⟨x, hz⟩ hx
  exact Opens.mem_iSup.mpr ⟨⟨g, isAffineOpen_basicOpen_inf M s hU g t hgV⟩, hxg⟩

/-- The functions in `cutters` generate the unit ideal of `Γ(X, U)` for an affine open `U`. -/
theorem span_cutters_eq_top {U : X.Opens} (hU : IsAffineOpen U) :
    Ideal.span (cutters M s U) = ⊤ :=
  hU.self_le_iSup_basicOpen_iff.mp (self_le_iSup_basicOpen_cutters M s hU)

/-! ### The intersection of an affine open with a nonvanishing locus -/

/-- For a global section `s` of an invertible module on a scheme `X` and an affine open `U`, the
intersection `U ∩ X_s` is affine. -/
@[stacks 01PV,
  stacks 01SF "affineness of the inclusion j : X_s -> X, i.e. preimages of affine opens under j"]
theorem isAffineOpen_inf_nonvanishingOpen {U : X.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (U ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X M s) := by
  set W : X.Opens := U ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X M s with hW
  have hWU : W ≤ U := hW ▸ inf_le_left
  set ρ : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom with hρ
  refine AlgebraicGeometry.isAffineOpen_of_isAffineOpen_basicOpen W (ρ '' cutters M s U) ?_ ?_
  · rw [← Ideal.map_span, span_cutters_eq_top M s hU, Ideal.map_top]
  · rintro _ ⟨g, hg, rfl⟩
    have hres : X.basicOpen (ρ g) = W ⊓ X.basicOpen g :=
      X.basicOpen_res (f := g) (homOfLE hWU).op
    have hBU : X.basicOpen g ≤ U := X.basicOpen_le g
    have hinf : W ⊓ X.basicOpen g =
        X.basicOpen g ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X M s := by
      rw [hW]
      exact le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_right))
        (le_inf (le_inf (inf_le_left.trans hBU) inf_le_right) inf_le_left)
    rw [hres, hinf]
    exact hg

/-! ### Quasi-compactness of the nonvanishing locus -/

/-- On a quasi-compact scheme, the nonvanishing locus of a global section of an invertible module is
quasi-compact. -/
theorem isCompact_nonvanishingLocus [CompactSpace X] :
    IsCompact (DCAG.Ample.nonvanishingLocus M s) := by
  have hsub : (Set.univ : Set X) ⊆ ⋃ V : X.affineOpens, (V.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun V : X.affineOpens ↦ (V.1 : Set X)) (fun V ↦ V.1.2) hsub
  have hEq : DCAG.Ample.nonvanishingLocus M s =
      ⋃ V ∈ F, ((V.1 : Set X) ∩ DCAG.Ample.nonvanishingLocus M s) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun V _ ↦ ?_)
    · obtain ⟨V, hVF, hxV⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
      exact Set.mem_biUnion hVF ⟨hxV, hx⟩
    · exact Set.inter_subset_right
  rw [hEq]
  refine F.finite_toSet.isCompact_biUnion fun V _ ↦ ?_
  have h := (isAffineOpen_inf_nonvanishingOpen M s V.2).isCompact
  rwa [TopologicalSpace.Opens.coe_inf, DCAG.NonvanishingOpen.coe_nonvanishingOpen] at h

/-- On a quasi-compact scheme, the nonvanishing open of a global section of an invertible module is
quasi-compact. -/
theorem isCompact_nonvanishingOpen [CompactSpace X] :
    IsCompact ((DCAG.NonvanishingOpen.nonvanishingOpen X M s : X.Opens) : Set X) :=
  isCompact_nonvanishingLocus M s

end DCAG.NonvanishingAffineIntersection

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus

/-!
# Lifting germs to sections on an affine neighbourhood

## Main results

* `DCAG.AlgebraicGeometry.exists_affineOpen_lifts_of_isFlatAt`: if `f : X ⟶ S` is locally of finite
  presentation and flat at `x`, then finitely many elements of `𝒪_{X, x}` are the germs of global
  sections of an affine open neighbourhood of `x` that is flat over `S`.

## References

* [Stacks Project, Lemma 37.23.2 (Tag 06LI)](https://stacks.math.columbia.edu/tag/06LI)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- Let `a` be a global section of an open subscheme `U` of `X`. The stalk map of the inclusion
sends the germ of `a`, as a section of `X` on `U`, to the germ of `a`. -/
private theorem germ_stalkMap_topIso_hom (U : X.Opens) (y : U.toScheme) (a : Γ(U.toScheme, ⊤)) :
    (U.ι.stalkMap y).hom (X.presheaf.germ U y.1 y.2 (U.topIso.hom a)) =
      U.toScheme.presheaf.germ ⊤ y trivial a := by
  have h : X.presheaf.germ U y.1 y.2 (U.topIso.hom a) =
      X.presheaf.germ (U.ι ''ᵁ ⊤) y.1 ⟨y, trivial, rfl⟩ a := by
    rw [Scheme.Opens.topIso_hom]
    exact X.presheaf.germ_res_apply (i := eqToHom U.ι_image_top.symm) y.1 y.2 a
  rw [h]
  exact congr($(U.stalkIso_inv y) _).symm.trans congr($(U.germ_stalkIso_inv ⊤ y trivial) a)

/-- Finitely many elements of `𝒪_{X, x}` are the germs of global sections of an affine open
neighbourhood of `x` in a given open neighbourhood `O`. -/
private theorem exists_affineOpen_lifts_of_stalk (x : X) {r : ℕ} (h : Fin r → X.presheaf.stalk x)
    (O : X.Opens) (hxO : x ∈ O) :
    ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Fin r → Γ(U.1.toScheme, ⊤)), U.1 ≤ O ∧
      ∀ i, (U.1.ι.stalkMap ⟨x, hx⟩).hom (h i) =
        U.1.toScheme.presheaf.germ ⊤ ⟨x, hx⟩ trivial (a i) := by
  choose W hxW s hs using fun i : Fin r ↦ X.presheaf.exists_germ_eq (h i)
  have hmem (z : X) : z ∈ (⨅ i, W i : X.Opens) ↔ ∀ i, z ∈ W i := by
    simp [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ O ⊓ ⨅ i, W i from ⟨hxO, (hmem x).2 hxW⟩) (O ⊓ ⨅ i, W i).isOpen
  have hUW (i : Fin r) : U ≤ W i := fun z hz ↦ (hmem z).1 (hUV hz).2 i
  refine ⟨⟨U, hU⟩, hxU, fun i ↦ (Scheme.Opens.topIso U).inv.hom
    (X.presheaf.map (homOfLE (hUW i)).op (s i)), fun z hz ↦ (hUV hz).1, fun i ↦ ?_⟩
  rw [← germ_stalkMap_topIso_hom U ⟨x, hxU⟩, Iso.inv_hom_id_apply, TopCat.Presheaf.germ_res_apply,
    hs i]

variable {S : Scheme.{u}}

/-- The restriction of `f` to an open at all of whose points `f` is flat is a flat morphism. -/
private theorem flat_of_le_flatLocus (f : X ⟶ S) (U : X.Opens)
    (hU : ∀ x ∈ U, IsFlatAt f.toLRSHom.toShHom x) : Flat (U.ι ≫ f) := by
  refine Flat.of_stalkMap _ fun x ↦ ?_
  rw [Scheme.Hom.stalkMap_comp U.ι f x]
  exact RingHom.Flat.comp (hU (U.ι x) x.2) (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat) (U.ι.stalkMap x)))

/-- Let `f : X ⟶ S` be locally of finite presentation and flat at `x`. Then finitely many elements
of `𝒪_{X, x}` are the germs at `x` of global sections of an affine open neighbourhood of `x` that is
flat over `S`. -/
theorem exists_affineOpen_lifts_of_isFlatAt (f : X ⟶ S) [LocallyOfFinitePresentation f] (x : X)
    {r : ℕ} (h : Fin r → X.presheaf.stalk x) (hflat : IsFlatAt f.toLRSHom.toShHom x) :
    ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Fin r → Γ(U.1.toScheme, ⊤)), Flat (U.1.ι ≫ f) ∧
      ∀ i, (U.1.ι.stalkMap ⟨x, hx⟩).hom (h i) =
        U.1.toScheme.presheaf.germ ⊤ ⟨x, hx⟩ trivial (a i) := by
  obtain ⟨U, hxU, a, hUO, ha⟩ := exists_affineOpen_lifts_of_stalk x h
    ⟨{z : X | IsFlatAt f.toLRSHom.toShHom z}, isOpen_setOf_isFlatAt f⟩ hflat
  exact ⟨U, hxU, a, flat_of_le_flatLocus f U.1 fun z hz ↦ hUO hz, ha⟩

end DCAG.AlgebraicGeometry

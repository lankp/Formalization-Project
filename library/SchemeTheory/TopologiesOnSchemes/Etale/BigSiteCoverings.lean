/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/BigSiteCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import Preliminaries.Tags.StacksAttribute

/-!
# Étale coverings and a big étale site

A big étale site has a set of chosen coverings. This file compares them with all étale coverings of
an object of the site. The schemes of such a covering need not belong to the site.

## Main results

* `AlgebraicGeometry.BigEtaleSite.exists_covering_refining_etale_cover`: an étale covering is
  refined by a chosen one.
* `AlgebraicGeometry.BigEtaleSite.exists_isCovering_tautologicallyEquivalent_openCover`: a Zariski
  covering is tautologically equivalent to a chosen one.

## References

* [Stacks Project, Tag 03WW](https://stacks.math.columbia.edu/tag/03WW)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.BigEtaleSite

private lemma affineOpen_etale_size_lt {X Y : AlgebraicGeometry.Scheme.{u}} {κ : Cardinal.{u}}
    (hY : Y.size < κ) (f : X ⟶ Y) (hf : Etale f)
    (V : Y.affineOpens) (U : X.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1) : U.1.toScheme.size < κ := by
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  let q : U.1.toScheme ⟶ V.1.toScheme := f.resLE V.1 U.1 hUV
  have : Etale q := Etale.of_comp q V.1.ι
  have : IsAffineHom q := inferInstance
  exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact q
    (Scheme.size_lt_of_isOpenImmersion V.1.ι hY)

/-- A point of the source of a morphism lies in an affine open mapping into an affine open of the
target. -/
private theorem exists_affineOpens_le_preimage {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    (y : X) : ∃ (V : Y.affineOpens) (U : X.affineOpens), U.1 ≤ f ⁻¹ᵁ V.1 ∧ y ∈ U.1 := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  obtain ⟨U, hU, hyU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ f ⁻¹ᵁ V from hyV)
  exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hUV, hyU⟩

/-- Every étale covering in a big étale site is refined, over the schemes, by a chosen covering of
the site. -/
private theorem exists_isCovering_hom_map (B : AlgebraicGeometry.BigEtaleSite.{u}) {T : B.Scheme}
    (𝒱 : PreZeroHypercover.{u + 1} T) (h𝒱 : AlgebraicGeometry.IsEtaleCovering ⟨T, 𝒱⟩) :
    ∃ 𝒲 : PreZeroHypercover.{u + 1} T, B.IsCovering ⟨T, 𝒲⟩ ∧
      Nonempty ((𝒲.map B.inclusion).Hom (𝒱.map B.inclusion)) := by
  obtain ⟨W, hW, htarget, hcomb⟩ := B.exists_covering_rep ⟨T, 𝒱⟩ h𝒱
  cases htarget
  obtain ⟨β, hX, hf⟩ := hcomb.2
  refine ⟨W.2, hW, ⟨{
    s₀ := β
    h₀ j := B.inclusion.map (eqToHom (hX j))
    w₀ j := ?_ }⟩⟩
  change B.inclusion.map (eqToHom (hX j)) ≫ B.inclusion.map (𝒱.f (β j)) =
    B.inclusion.map (W.2.f j)
  rw [← Functor.map_comp, hf j]

/-- Every étale covering of an object of a big étale site is refined by a chosen covering of the
site. -/
@[stacks 03WW "etale_refinement"]
theorem exists_covering_refining_etale_cover
    (B : AlgebraicGeometry.BigEtaleSite.{u}) {T : B.Scheme}
    (𝒰 : PreZeroHypercover.{u + 1} (B.inclusion.obj T))
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.etalePrecoverage (B.inclusion.obj T)) :
    ∃ 𝒱 : PreZeroHypercover.{u + 1} T,
      B.IsCovering ⟨T, 𝒱⟩ ∧ Nonempty ((𝒱.map B.inclusion).Hom 𝒰) := by
  classical
  have hcover : (∀ x, ∃ i, x ∈ Set.range (𝒰.f i)) ∧ ∀ i, Etale (𝒰.f i) :=
    (Scheme.presieve₀_mem_precoverage_iff 𝒰).mp
      (by simpa only [Scheme.etalePrecoverage] using h𝒰)
  let I : Type (u + 1) :=
    Σ i : 𝒰.I₀, Σ V : T.1.affineOpens,
      {U : (𝒰.X i).affineOpens // U.1 ≤ (𝒰.f i) ⁻¹ᵁ V.1}
  let 𝒱 : PreZeroHypercover.{u + 1} T := {
    I₀ := I
    X a := B.obj (a.2.2.1.1.toScheme)
      (affineOpen_etale_size_lt T.2 (𝒰.f a.1) (hcover.2 a.1)
        a.2.1 a.2.2.1 a.2.2.2)
    f a := ⟨a.2.2.1.1.ι ≫ 𝒰.f a.1⟩
  }
  have h𝒱cover :
      (∀ x, ∃ a : I, x ∈ Set.range ((𝒱.map B.inclusion).f a)) ∧
        ∀ a, Etale ((𝒱.map B.inclusion).f a) := by
    refine ⟨fun x ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨i, y, hy⟩ := hcover.1 x
      obtain ⟨V, U, hUV, hyU⟩ := exists_affineOpens_le_preimage (𝒰.f i) y
      exact ⟨⟨i, V, U, hUV⟩, ⟨y, hyU⟩, hy⟩
    · dsimp [𝒱, PreZeroHypercover.map]
      have : Etale (𝒰.f a.1) := hcover.2 a.1
      infer_instance
  obtain ⟨𝒲, h𝒲, ⟨θ⟩⟩ := exists_isCovering_hom_map B 𝒱
    ((Scheme.presieve₀_mem_precoverage_iff (𝒱.map B.inclusion)).mpr h𝒱cover)
  exact ⟨𝒲, h𝒲, ⟨θ.comp { s₀ a := a.1, h₀ a := a.2.2.1.1.ι, w₀ _ := rfl }⟩⟩

private lemma combinatoriallyEquivalent_map_inclusion (B : AlgebraicGeometry.BigEtaleSite.{u})
    {T : B.Scheme} {E F : PreZeroHypercover.{u + 1} T}
    (h : PreZeroHypercover.CombinatoriallyEquivalent E F) :
    PreZeroHypercover.CombinatoriallyEquivalent (E.map B.inclusion) (F.map B.inclusion) := by
  obtain ⟨⟨α, hX, hf⟩, ⟨β, hY, hg⟩⟩ := h
  constructor
  · exact ⟨α, fun i ↦ congrArg B.inclusion.obj (hX i), fun i ↦ by
      simpa [PreZeroHypercover.map] using congrArg B.inclusion.map (hf i)⟩
  · exact ⟨β, fun j ↦ congrArg B.inclusion.obj (hY j), fun j ↦ by
      simpa [PreZeroHypercover.map] using congrArg B.inclusion.map (hg j)⟩

/-- If a family `W` over `T` is an étale covering and is tautologically equivalent to `U` after
mapping to schemes, then `U` is tautologically equivalent to a covering of the site. -/
private theorem exists_isCovering_tautologicallyEquivalent_of_equivalent
    (B : AlgebraicGeometry.BigEtaleSite.{u}) {T : B.Scheme}
    (U : PreZeroHypercover.{u + 1} (B.inclusion.obj T)) (W : PreZeroHypercover.{u + 1} T)
    (hW : AlgebraicGeometry.IsEtaleCovering (⟨T, W⟩ : Covering B.Scheme))
    (hU : PreZeroHypercover.TautologicallyEquivalent U (W.map B.inclusion)) :
    ∃ V : PreZeroHypercover.{u + 1} T,
      B.IsCovering ⟨T, V⟩ ∧ PreZeroHypercover.TautologicallyEquivalent U (V.map B.inclusion) := by
  obtain ⟨W', hW', htarget, hcomb⟩ := B.exists_covering_rep ⟨T, W⟩ hW
  cases htarget
  exact ⟨W'.2, hW', PreZeroHypercover.tautologicallyEquivalent_trans U _ _ hU
    (PreZeroHypercover.tautologicallyEquivalent_of_combinatoriallyEquivalent _ _
      (combinatoriallyEquivalent_map_inclusion B hcomb))⟩

/-- A Zariski covering of an object of a big étale site is
tautologically equivalent to a covering belonging to that site. -/
@[stacks 03WW "zariski_equivalence"]
theorem exists_isCovering_tautologicallyEquivalent_openCover
    (B : AlgebraicGeometry.BigEtaleSite.{u}) (T : B.Scheme)
    (U : (B.inclusion.obj T).OpenCover.{u + 1}) :
    ∃ V : PreZeroHypercover.{u + 1} T,
      B.IsCovering ⟨T, V⟩ ∧
        PreZeroHypercover.TautologicallyEquivalent U.toPreZeroHypercover
          (V.map B.inclusion) := by
  let W : Covering B.Scheme :=
    ⟨T, ⟨U.I₀, fun i ↦ B.obj (U.X i) (Scheme.size_lt_of_isOpenImmersion (U.f i) T.2),
      fun i ↦ ⟨U.f i⟩⟩⟩
  have hW : AlgebraicGeometry.IsEtaleCovering W := by
    change (W.2.map B.inclusion).presieve₀ ∈ Scheme.etalePrecoverage (B.inclusion.obj T)
    exact Scheme.precoverage_mono (P := @IsOpenImmersion) (Q := @Etale)
      (fun _ _ _ _ ↦ inferInstance)
      (B.inclusion.obj T) (by simpa [W, PreZeroHypercover.map] using U.mem₀)
  exact exists_isCovering_tautologicallyEquivalent_of_equivalent B U.toPreZeroHypercover W.2 hW
    (by constructor <;> exact ⟨id, fun i ↦ ⟨eqToIso rfl, rfl⟩⟩)

end AlgebraicGeometry.BigEtaleSite

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/StandardRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Characterization

/-!
# Standard fpqc coverings

A standard fpqc covering of an affine scheme is a finite jointly surjective family of flat morphisms
from affine schemes. Each fpqc covering of an affine scheme is refined by one.

## Main definitions

* `AlgebraicGeometry.Scheme.AffineCover.reindex`: an affine covering with another index set.

## Main results

* `AlgebraicGeometry.presieve₀_mem_fpqcPrecoverage_of_finite_affineCover`: a standard fpqc covering
  is an fpqc covering.
* `AlgebraicGeometry.exists_finite_affineCover_flat_refinement`: the refinement of an fpqc covering;
  `AlgebraicGeometry.exists_finite_affineCover_flat_hom_of_mem_fpqcPrecoverage` and
  `AlgebraicGeometry.exists_fin_affineCover_flat_hom_of_mem_fpqcPrecoverage` have other index sets.
* `AlgebraicGeometry.exists_finite_affineCover_flat_refinement_over_affineOpen`: the refinement over
  an affine open of any scheme.

## Implementation notes

A standard fpqc covering is an `AlgebraicGeometry.Scheme.AffineCover` for `AlgebraicGeometry.Flat`
with finite index set over an affine scheme.

## References

* [Stacks Project, Tag 022E](https://stacks.math.columbia.edu/tag/022E)
* [Stacks Project, Tag 022F](https://stacks.math.columbia.edu/tag/022F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- The affine covering indexed by `ι` along `e : ι ≃ 𝒱.I₀`. -/
noncomputable def Scheme.AffineCover.reindex {S : Scheme.{u}}
    {P : MorphismProperty Scheme.{u}} (𝒱 : S.AffineCover.{v} P) {ι : Type w} (e : ι ≃ 𝒱.I₀) :
    S.AffineCover.{w} P where
  I₀ := ι
  X i := 𝒱.X (e i)
  f i := 𝒱.f (e i)
  idx x := e.symm (𝒱.idx x)
  covers x := by
    rw [e.apply_symm_apply]
    exact 𝒱.covers x
  map_prop i := 𝒱.map_prop _

/-- The index type of `𝒱.reindex e` is the domain of `e`. -/
@[simp]
lemma Scheme.AffineCover.reindex_I₀ {S : Scheme.{u}} {P : MorphismProperty Scheme.{u}}
    (𝒱 : S.AffineCover.{v} P) {ι : Type w} (e : ι ≃ 𝒱.I₀) : (𝒱.reindex e).I₀ = ι :=
  rfl

/-- The morphism of `𝒱.reindex e` at `i` is the morphism of `𝒱` at `e i`. -/
@[simp]
lemma Scheme.AffineCover.reindex_f {S : Scheme.{u}} {P : MorphismProperty Scheme.{u}}
    (𝒱 : S.AffineCover.{v} P) {ι : Type w} (e : ι ≃ 𝒱.I₀) (i : ι) :
    (𝒱.reindex e).f i = 𝒱.f (e i) :=
  rfl

/-- A standard fpqc covering, **Stacks 022F**, is an fpqc covering. -/
@[sga "3 IV 6.3.1" "(v), special case"]
lemma presieve₀_mem_fpqcPrecoverage_of_finite_affineCover {T : Scheme.{u}} [IsAffine T]
    (𝒱 : T.AffineCover.{v} (@Flat.{u})) [Finite 𝒱.I₀] :
    𝒱.cover.presieve₀ ∈ Scheme.fpqcPrecoverage T := by
  have hjs : Scheme.JointlySurjective (Scheme.precoverage (@Flat.{u})) :=
    @AlgebraicGeometry.Scheme.instJointlySurjectivePrecoverage.{u} (@Flat.{u})
  have hfin : Finite 𝒱.cover.I₀ := ‹Finite 𝒱.I₀›
  have hqcmap (i : 𝒱.cover.I₀) : AlgebraicGeometry.QuasiCompact (𝒱.cover.f i) :=
    inferInstanceAs (AlgebraicGeometry.QuasiCompact (𝒱.f i))
  have hqc : QuasiCompactCover 𝒱.cover.toPreZeroHypercover := QuasiCompactCover.of_finite
  change 𝒱.cover.presieve₀ ∈ Scheme.qcPrecoverage T ∧
    𝒱.cover.presieve₀ ∈ Scheme.precoverage (@Flat.{u}) T
  exact ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.mpr hqc, 𝒱.cover.mem₀⟩

/-- An fpqc covering `𝒰` of an affine scheme is refined by a standard fpqc covering whose members
are open in those of `𝒰`; the index set is in the universe of that of `𝒰`. -/
theorem exists_finite_affineCover_flat_hom_of_mem_fpqcPrecoverage
    {T : Scheme.{u}} [IsAffine T] (𝒰 : PreZeroHypercover.{v} T)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage T) :
    ∃ (𝒱 : T.AffineCover.{v} (@Flat : MorphismProperty Scheme.{u}))
      (φ : 𝒱.cover.toPreZeroHypercover.Hom 𝒰),
      Finite 𝒱.I₀ ∧
        𝒱.cover.toPreZeroHypercover.presieve₀ ∈ Scheme.fpqcPrecoverage T ∧
        ∀ j, IsOpenImmersion (φ.h₀ j) := by
  have hmem : 𝒰.presieve₀ ∈ Scheme.qcPrecoverage T ∧
      𝒰.presieve₀ ∈ Scheme.precoverage (@Flat.{u} : MorphismProperty Scheme.{u}) T := h𝒰
  let 𝒰' : T.Cover (Scheme.precoverage (@Flat : MorphismProperty Scheme.{u})) :=
    { toPreZeroHypercover := 𝒰, mem₀ := hmem.2 }
  have hqc : QuasiCompactCover 𝒰'.toPreZeroHypercover :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.mp hmem.1
  have hrl : MorphismProperty.RespectsLeft
      (@Flat : MorphismProperty Scheme.{u}) @IsOpenImmersion :=
    (inferInstance : MorphismProperty.Respects (@Flat.{u}) @IsOpenImmersion).toRespectsLeft
  obtain ⟨𝒱, φ, hfin, hopen⟩ := QuasiCompactCover.exists_hom 𝒰'
  exact ⟨𝒱, φ, hfin, presieve₀_mem_fpqcPrecoverage_of_finite_affineCover 𝒱, hopen⟩

/-- An fpqc covering `𝒰` of an affine scheme is refined by a standard fpqc covering, indexed by `Fin
n`, whose members are open in those of `𝒰`. -/
theorem exists_fin_affineCover_flat_hom_of_mem_fpqcPrecoverage
    {T : Scheme.{u}} [IsAffine T] (𝒰 : PreZeroHypercover.{v} T)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage T) :
    ∃ (n : ℕ) (𝒱 : T.AffineCover.{0} (@Flat : MorphismProperty Scheme.{u}))
      (φ : 𝒱.cover.toPreZeroHypercover.Hom 𝒰),
      𝒱.I₀ = Fin n ∧
        𝒱.cover.toPreZeroHypercover.presieve₀ ∈ Scheme.fpqcPrecoverage T ∧
        ∀ j, IsOpenImmersion (φ.h₀ j) := by
  classical
  obtain ⟨𝒱, φ, hfin, -, hopen⟩ :=
    exists_finite_affineCover_flat_hom_of_mem_fpqcPrecoverage 𝒰 h𝒰
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒱.I₀
  let 𝒲 : T.AffineCover.{0} (@Flat : MorphismProperty Scheme.{u}) := 𝒱.reindex e.symm
  have h𝒲 : Finite 𝒲.I₀ := inferInstanceAs (Finite (Fin n))
  refine ⟨n, 𝒲,
    { s₀ j := φ.s₀ (e.symm j)
      h₀ j := φ.h₀ (e.symm j)
      w₀ j := φ.w₀ (e.symm j) }, rfl,
    presieve₀_mem_fpqcPrecoverage_of_finite_affineCover 𝒲, fun j ↦ hopen (e.symm j)⟩

/-- An fpqc covering `U` of an affine scheme is refined by a standard fpqc covering whose members
are open in those of `U`. -/
@[stacks 022E]
theorem exists_finite_affineCover_flat_refinement {T : Scheme.{u}} [IsAffine T]
    (U : PreZeroHypercover.{v} T) (hU : U.presieve₀ ∈ Scheme.fpqcPrecoverage T) :
    ∃ (V : T.AffineCover.{0} (@Flat.{u})) (refinement : V.cover.toPreZeroHypercover.Hom U),
      Finite V.I₀ ∧ V.cover.presieve₀ ∈ Scheme.fpqcPrecoverage T ∧
        ∀ j, IsOpenImmersion (refinement.h₀ j) := by
  obtain ⟨n, V, φ, hV, hmem, hopen⟩ :=
    exists_fin_affineCover_flat_hom_of_mem_fpqcPrecoverage U hU
  exact ⟨V, φ, hV ▸ inferInstanceAs (Finite (Fin n)), hmem, hopen⟩

/-- Over an affine open of a scheme, an fpqc covering is refined by a standard fpqc covering. -/
theorem exists_finite_affineCover_flat_refinement_over_affineOpen {S : Scheme.{u}}
    (U : PreZeroHypercover.{v} S) (hU : U.presieve₀ ∈ Scheme.fpqcPrecoverage S)
    (V : S.affineOpens) :
    ∃ (W : (V.1.toScheme).AffineCover.{0} (@Flat.{u}))
      (refinement : W.cover.toPreZeroHypercover.Hom (U.pullback₁ V.1.ι)),
      Finite W.I₀ ∧ W.cover.presieve₀ ∈ Scheme.fpqcPrecoverage V.1.toScheme ∧
        ∀ j, IsOpenImmersion (refinement.h₀ j) := by
  have : IsAffine (V.1.toScheme) := V.2
  exact exists_finite_affineCover_flat_refinement (U.pullback₁ V.1.ι)
    ((⟨U, hU⟩ : Scheme.fpqcPrecoverage.ZeroHypercover S).pullback₁ V.1.ι).mem₀

end AlgebraicGeometry

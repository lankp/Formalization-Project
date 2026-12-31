/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
import Preliminaries.Categories.Abelian.RightDerivedPostcompose

/-!
# Coverings by affine opens

Let `X` be a scheme.

## Main definitions

* `AlgebraicGeometry.Scheme.affineZeroHypercover`: the covering of an open by all affine opens in
  it.
* `AlgebraicGeometry.Scheme.affineCoverings`: the coverings of an open by affine opens.
* `AlgebraicGeometry.Scheme.affineRefinement`: the refinement of a covering by the affine opens in
  its members.

## Main results

* `DCAG.Cohomology.isZero_moduleCohomology_of_isAffineOpen`: the cohomology in positive degrees of a
  quasi-coherent module over an affine open is zero.
* `AlgebraicGeometry.Scheme.exists_mem_affineCoverings_nonempty_hom`: every covering has a
  refinement by affine opens.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 0D6M](https://stacks.math.columbia.edu/tag/0D6M)
-/


@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Cohomology

/-- **Stacks 01XB.** The cohomology `Hᵖ(U, F)` of a quasi-coherent module over an affine open `U`,
as a module over the functions on `U`, is zero for `p > 0`. -/
theorem isZero_moduleCohomology_of_isAffineOpen (X : Scheme.{u}) (F : X.Modules)
    (hF : F.IsQuasicoherent) (U : X.Opens) (hU : IsAffineOpen U) (p : ℕ) (hp : 0 < p) :
    IsZero (moduleCohomology X.ringCatSheaf U p F) := by
  have := hF
  have h01XB := DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F U hU p hp
  let E := _root_.SheafOfModules.evaluation X.ringCatSheaf (.op U)
  let G := forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (.op U))) AddCommGrpCat.{u}
  have hEadd : E.Additive := ⟨rfl⟩
  have hGz : IsZero (G.obj ((E.rightDerived p).obj F)) :=
    h01XB.of_iso ((Functor.rightDerivedCompIso E G p).app F).symm
  refine (IsZero.iff_id_eq_zero _).2 (G.map_injective ?_)
  rw [G.map_id, G.map_zero]
  exact hGz.eq_of_src _ _

end DCAG.Cohomology

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

/-- The covering of an open of a scheme by all affine opens contained in it. -/
def affineZeroHypercover (U : X.Opens) : PreZeroHypercover.{u} U where
  I₀ := { V : X.Opens // IsAffineOpen V ∧ V ≤ U }
  X V := V.1
  f V := homOfLE V.2.2

/-- The members of `affineZeroHypercover U` are the affine opens in `U`. -/
@[simp]
theorem affineZeroHypercover_X (U : X.Opens) (i : (X.affineZeroHypercover U).I₀) :
    (X.affineZeroHypercover U).X i = i.1 :=
  rfl

/-- The members of `affineZeroHypercover U` are affine. -/
theorem isAffineOpen_affineZeroHypercover_X (U : X.Opens)
    (i : (X.affineZeroHypercover U).I₀) :
    IsAffineOpen ((X.affineZeroHypercover U).X i) :=
  i.2.1

/-- The affine opens in `U` cover `U`. -/
theorem affineZeroHypercover_sieve₀_mem (U : X.Opens) :
    (X.affineZeroHypercover U).sieve₀ ∈ Opens.grothendieckTopology (↥X) U := by
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hx
  exact ⟨V, homOfLE hVU, (X.affineZeroHypercover U).sieve₀_f ⟨V, hV, hVU⟩, hxV⟩

/-- The coverings of an open of a scheme by affine opens. -/
def affineCoverings (V : X.Opens) : Set (PreZeroHypercover.{u} V) :=
  {𝒰 | 𝒰.sieve₀ ∈ Opens.grothendieckTopology (↥X) V ∧ ∀ i, IsAffineOpen (𝒰.X i)}

/-- An element of `affineCoverings V` is a covering. -/
theorem sieve₀_mem_of_mem_affineCoverings {V : X.Opens} {𝒰 : PreZeroHypercover.{u} V}
    (h : 𝒰 ∈ X.affineCoverings V) :
    𝒰.sieve₀ ∈ Opens.grothendieckTopology (↥X) V :=
  h.1

/-- The members of an element of `affineCoverings V` are affine. -/
theorem isAffineOpen_of_mem_affineCoverings {V : X.Opens} {𝒰 : PreZeroHypercover.{u} V}
    (h : 𝒰 ∈ X.affineCoverings V) (i : 𝒰.I₀) : IsAffineOpen (𝒰.X i) :=
  h.2 i

/-- The covering by the affine opens contained in the members of `𝒰`. -/
def affineRefinement {V : X.Opens} (𝒰 : PreZeroHypercover.{u} V) : PreZeroHypercover.{u} V where
  I₀ := Σ i : 𝒰.I₀, { W : X.Opens // IsAffineOpen W ∧ W ≤ 𝒰.X i }
  X p := p.2.1
  f p := homOfLE (p.2.2.2.trans (leOfHom (𝒰.f p.1)))

/-- The covering `affineRefinement 𝒰` is a refinement of `𝒰`. -/
def affineRefinementHom {V : X.Opens} (𝒰 : PreZeroHypercover.{u} V) :
    (X.affineRefinement 𝒰).Hom 𝒰 where
  s₀ p := p.1
  h₀ p := homOfLE p.2.2.2

/-- Every covering of an open of a scheme has a refinement by affine opens. -/
theorem exists_mem_affineCoverings_nonempty_hom {V : X.Opens} (𝒰 : PreZeroHypercover.{u} V)
    (h𝒰 : 𝒰.sieve₀ ∈ Opens.grothendieckTopology (↥X) V) :
    ∃ 𝒱 ∈ X.affineCoverings V, Nonempty (𝒱.Hom 𝒰) := by
  refine ⟨X.affineRefinement 𝒰, ⟨?_, fun p => p.2.2.1⟩, ⟨X.affineRefinementHom 𝒰⟩⟩
  intro x hx
  obtain ⟨W, g, hg, hxW⟩ := h𝒰 x hx
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
  obtain ⟨W', hW', hxW', hW'i⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens (leOfHom a hxW)
  exact ⟨W', homOfLE (hW'i.trans (leOfHom (𝒰.f i))),
    (X.affineRefinement 𝒰).sieve₀_f ⟨i, W', hW', hW'i⟩, hxW'⟩

end AlgebraicGeometry.Scheme

end

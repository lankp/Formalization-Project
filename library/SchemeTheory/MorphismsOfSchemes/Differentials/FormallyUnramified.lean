/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/FormallyUnramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentials.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative differentials of a formally unramified morphism

## Main results

* `AlgebraicGeometry.Scheme.Hom.isZero_relativeDifferentials_of_formallyUnramified`: if `f : X ⟶ S`
  is formally unramified, then `Ω_{X/S} = 0`.

## References

* [Stacks Project, Tag 02G4](https://stacks.math.columbia.edu/tag/02G4)
* [Stacks Project, Tag 01US](https://stacks.math.columbia.edu/tag/01US)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.AffineDifferentials

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- A derivation over a formally unramified ring map is zero. -/
private theorem moduleCatDerivation_d_eq_zero_of_formallyUnramified {A B : CommRingCat.{u}}
    (g : A ⟶ B) (hg : g.hom.FormallyUnramified) {M : ModuleCat.{u} B} (D : M.Derivation g)
    (b : B) : D.d b = 0 := by
  let := g.hom.toAlgebra
  let := Module.compHom M g.hom
  have hfu : Algebra.FormallyUnramified A B := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hg
  let : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : Subsingleton (KaehlerDifferential A B) := (Algebra.formallyUnramified_iff A B).mp hfu
  let D' : Derivation A B M := D
  have h := congrArg
    (fun L : KaehlerDifferential A B →ₗ[B] M ↦ L (KaehlerDifferential.D A B b))
    (Subsingleton.elim D'.liftKaehlerDifferential (0 : KaehlerDifferential A B →ₗ[B] M))
  exact (by simpa using h : D' b = 0)

/-- If `f` is formally unramified, then `d` vanishes on the functions of an affine open over an
affine open. -/
private theorem universalRelativeDerivation_d_eq_zero_of_isAffineOpen (f : X ⟶ S)
    [FormallyUnramified f] {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens}
    (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V) (a : Γ(X, U)) :
    (universalRelativeDerivation f).d a = 0 :=
  moduleCatDerivation_d_eq_zero_of_formallyUnramified (f.appLE V U hUV)
    (f.formallyUnramified_appLE hV hU hUV) (sectionsDerivation f V U hUV) a

/-- If `f` is formally unramified, then the universal derivation `d : 𝒪_X ⟶ Ω_{X/S}` is zero. -/
theorem universalRelativeDerivation_d_eq_zero (f : X ⟶ S) [FormallyUnramified f]
    (W : X.Opens) (s : Γ(X, W)) : (universalRelativeDerivation f).d s = 0 := by
  refine (relativeDifferentials f).isSheaf.section_ext (U := .op W) ?_
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ W ⊓ f ⁻¹ᵁ V from ⟨hx, hxV⟩) (W.2.inter (V.2.preimage f.base.hom.continuous))
  have hUW' : U ≤ W ⊓ f ⁻¹ᵁ V := hUW
  have hUW'' : U ≤ W := hUW'.trans inf_le_left
  refine ⟨U, hUW'', hxU, ?_⟩
  change (relativeDifferentials f).val.map (homOfLE hUW'').op
      ((universalRelativeDerivation f).d s) =
    (relativeDifferentials f).val.map (homOfLE hUW'').op 0
  rw [map_zero]
  exact ((universalRelativeDerivation f).d_map (homOfLE hUW'').op s).symm.trans
    (universalRelativeDerivation_d_eq_zero_of_isAffineOpen f hV hU (hUW'.trans inf_le_right) _)

/-- If `f : X ⟶ S` is formally unramified, then `Ω_{X/S} = 0`. -/
@[ega "IV 17.4.2" "a) ⇒ c)"]
theorem isZero_relativeDifferentials_of_formallyUnramified (f : X ⟶ S) [FormallyUnramified f] :
    IsZero (relativeDifferentials f) := by
  obtain ⟨c, -, hu⟩ := SheafOfModules.universalDerivation_isUniversal (inverseImageStructureMap f)
    (relativeDifferentials f) (universalRelativeDerivation f)
  have hid : (𝟙 (relativeDifferentials f)) = c := by
    refine hu _ ?_
    ext U x
    rfl
  have hzero : (0 : relativeDifferentials f ⟶ relativeDifferentials f) = c := by
    refine hu _ ?_
    ext U x
    change ((0 : relativeDifferentials f ⟶ relativeDifferentials f).val.app U).hom
      ((universalRelativeDerivation f).d x) = (universalRelativeDerivation f).d x
    rw [universalRelativeDerivation_d_eq_zero f U.unop x, map_zero]
  exact (IsZero.iff_id_eq_zero _).mpr (hid.trans hzero.symm)

end AlgebraicGeometry.Scheme.Hom

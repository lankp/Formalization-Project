/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/AffineTestReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FpqcDescent
public import SchemeTheory.MoreOnFlatness.IsomorphismFunctorRepresentability
public import SchemeTheory.MoreOnFlatness.PureModules.Purity

/-!
# The isomorphism locus of a module map is tested on affine schemes

Let `u : F ⟶ G` be a homomorphism of quasi-coherent modules on a scheme `X` over `S`.

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isIsomorphismAfterBaseChange_of_openCover`: the
  condition that the base change of `u` to `T` is an isomorphism is Zariski local on `T`.
* `DCAG.Flatness.ModuleMapBaseChangeSituation.isoFactorizationCriterion_of_affineTests`: let `Z ⟶ S`
  be a monomorphism. If the base change of `u` to an affine scheme over `S` is an isomorphism
  exactly when the scheme maps to `Z`, then this holds for all schemes over `S`.

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

variable (D : ModuleMapBaseChangeSituation.{u})

/-- Let `W ⟶ S` be a monomorphism.  A scheme `T` over `S` maps to `W` if the members of an open
cover do. -/
theorem exists_comp_eq_of_openCover {S : Scheme.{u}} (T W : Over S) (hW : Mono W.hom)
    (𝒰 : T.left.OpenCover)
    (h : ∀ i, ∃ g : 𝒰.X i ⟶ W.left, g ≫ W.hom = 𝒰.f i ≫ T.hom) :
    ∃ g : T.left ⟶ W.left, g ≫ W.hom = T.hom := by
  choose g hg using h
  have := hW
  have hc : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    refine (cancel_mono W.hom).mp ?_
    rw [Category.assoc, Category.assoc, hg, hg, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  refine ⟨𝒰.glueMorphisms g hc, Scheme.Cover.hom_ext 𝒰 _ _ fun i ↦ ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms g hc i, hg]

/-- The condition that the base change of `u` to `T` is an isomorphism may be tested on an open
cover of `T`. -/
theorem isIsomorphismAfterBaseChange_of_openCover (T : Over D.S) (𝒰 : T.left.OpenCover)
    (h : ∀ i, D.IsIsomorphismAfterBaseChange (Over.mk (𝒰.f i ≫ T.hom))) :
    D.IsIsomorphismAfterBaseChange T :=
  (D.isIsomorphismAfterBaseChange_iff_fpqcCover T
      ⟨𝒰.toPreZeroHypercover,
        Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ 𝒰.mem₀⟩).2 h

/-- Let `i : Z ⟶ S` be a monomorphism.  If the base change of `u` to an affine scheme over `S` is an
isomorphism exactly when the scheme maps to `Z`, then this holds for all schemes over `S`. -/
theorem isoFactorizationCriterion_of_affineTests {Z : Scheme.{u}} (i : Z ⟶ D.S) (hi : Mono i)
    (h : ∀ T : Over D.S, IsAffine T.left →
      (D.IsIsomorphismAfterBaseChange T ↔ ∃ g : T.left ⟶ Z, g ≫ i = T.hom)) :
    D.IsoFactorizationCriterion i := by
  have hiso : D.IsIsomorphismAfterBaseChange (Over.mk i) := by
    refine D.isIsomorphismAfterBaseChange_of_openCover (Over.mk i) Z.affineCover fun j ↦ ?_
    exact (h (Over.mk (Z.affineCover.f j ≫ i)) (by dsimp; infer_instance)).2
      ⟨Z.affineCover.f j, rfl⟩
  intro T
  refine ⟨fun hT ↦ ?_, fun ⟨g, hg⟩ ↦ D.isIsomorphismAfterBaseChange_of_hom
    (T := Over.mk i) (Over.homMk g hg) hiso⟩
  refine exists_comp_eq_of_openCover T (Over.mk i) hi T.left.affineCover fun j ↦ ?_
  exact (h (Over.mk (T.left.affineCover.f j ≫ T.hom)) (by dsimp; infer_instance)).1
    (D.isIsomorphismAfterBaseChange_of_hom (Over.homMk (T.left.affineCover.f j) rfl) hT)

end DCAG.Flatness.ModuleMapBaseChangeSituation

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Norm/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Preliminaries.SheavesOfModules.LocallyFree
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections
import SchemeTheory.Varieties.ComponentDegrees.Rank

/-!
# The norm of a finite locally free morphism of varying rank

## Main definitions

* `DCAG.Divisors.DeterminantNorm`: a norm for a morphism that is the determinant of multiplication
  on affine opens, and on functions of the target the power by the rank.
* `DCAG.Divisors.finiteLocallyFreeNorm`: the norm of a finite locally free morphism.

## References

* [Stacks Project, Tag 0BD1](https://stacks.math.columbia.edu/tag/0BD1)
* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct TopologicalSpace
open scoped TensorProduct

universe u

namespace DCAG.Divisors

open DCAG.Norm

/-- Transporting generating sections along a colimit-preserving functor and then along an
isomorphism keeps the presentation an isomorphism. -/
private lemma isIso_map_ofEpi_π
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
    {M : SheafOfModules.{u} R} (σ : M.GeneratingSections) [IsIso σ.π]
    (G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [PreservesColimitsOfSize.{u, u} G]
    (η : SheafOfModules.unit S ≅ G.obj (SheafOfModules.unit R))
    {N : SheafOfModules.{u} S} (ε : G.obj M ≅ N) :
    IsIso ((σ.map G η).ofEpi ε.hom).π := by
  have hx : IsIso (σ.map G η).π := inferInstance
  have hy : IsIso ((σ.map G η).π ≫ ε.hom) := @IsIso.comp_isIso _ _ _ _ _ _ _ hx inferInstance
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  exact hy

/-- Local generators of `M` pull back to local generators of the pullback of `M`, with the same
index type and the same local index types, over the preimages of the same opens. -/
theorem local_generators_pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat _ _).obj R)
    (M : SheafOfModules.{u} S) (q : SheafOfModules.LocalGeneratorsData.{u} M)
    (hq : q.IsLocallyFreeData) :
    ∃ q' : SheafOfModules.LocalGeneratorsData.{u, u, u, u}
        ((SheafOfModules.pullback φ).obj M),
      q'.IsLocallyFreeData.{u, u, u, u} ∧ ∃ e : q'.I ≃ q.I,
        (∀ i, q'.X i = (Opens.map f).obj (q.X (e i))) ∧
        (∀ i, (q'.generators i).I = (q.generators (e i)).I) := by
  have := DCAG.Topology.final_opensMap f
  choose G hG eUnit eM using fun i ↦
    DCAG.AlgebraicGeometry.ComponentDegrees.exists_pullbackOver f φ M (q.X i)
  let q' : ((SheafOfModules.pullback φ).obj M).LocalGeneratorsData := {
    I := q.I
    X i := (Opens.map f).obj (q.X i)
    coversTop := (Opens.coversTop_iff _ _).2
      (((Opens.coversTop_iff _ _).1 q.coversTop).comap f.hom)
    generators i := ((q.generators i).map (G i) (eUnit i).some).ofEpi (eM i).some.hom }
  refine ⟨q', ?_, ⟨Equiv.refl _, ?_, ?_⟩⟩
  · constructor
    intro i
    have h0 : IsIso (q.generators i).π := hq.isIso i
    have h1 : PreservesColimitsOfSize.{u, u} (G i) := hG i
    exact isIso_map_ofEpi_π (q.generators i) (G i) (eUnit i).some (eM i).some
  · intro i
    rfl
  · intro i
    rfl

attribute [-instance] CategoryTheory.catToReflQuiver in
/-- A determinant norm, with the power law whenever the morphism has constant rank.
The underlying map does not require a constant or positive rank. -/
structure DeterminantNorm {X Y : Scheme.{u}} (f : X ⟶ Y)
    extends MorphismNormMap f where
  /-- On affine opens where the algebra is finite free, the norm is its determinant norm. -/
  isDeterminantNorm : IsDeterminantNorm toMorphismNormMap
  /-- At constant rank `d`, the norm of a pulled-back function is its `d`-th power. -/
  app_pullback (d : ℕ) [Morphisms.IsFiniteLocallyFreeOfRank f d]
    (U : Y.Opens) (g : Γ(Y, U)) : app U (f.app U g) = g ^ d

/-- The canonical determinant norm of a finite locally free morphism exists ([Stacks, Tag 0BD2]),
and on an affine open of the target it is `Algebra.projectiveNorm`, the determinant of
multiplication. -/
private lemma exists_determinantNorm
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Morphisms.IsFiniteLocallyFree f] :
    ∃ N : DeterminantNorm f, ∀ (U : Y.affineOpens),
      letI := (f.app U.1).hom.toAlgebra
      ∀ (_ : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
        (_ : Module.Projective Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
        (s : Γ(X, f ⁻¹ᵁ U.1)),
        N.app U.1 s = Algebra.projectiveNorm Γ(Y, U.1) s := by
  refine ⟨{
    app := normApp f
    naturality := normApp_naturality f
    app_eq_zero_at_image := normApp_eq_zero_at_image f
    isDeterminantNorm := ?_
    app_pullback := normApp_pullback f }, ?_⟩
  · intro U hU _ _ _ s
    rw [normApp_affine f ⟨U, hU⟩]
    exact affineLocalNorm_eq_norm_of_free f ⟨U, hU⟩ inferInstance inferInstance s
  · intro U _ _ s
    exact normApp_affine f U s

attribute [-instance] CategoryTheory.catToReflQuiver in
/-- The determinant norm of a finite locally free morphism, of arbitrary rank ([Stacks, Tag 0BD2]).
-/
@[stacks 0BD2 "the canonical norm", ega "II 6.5.1" "special case", sga "3 V 4.1.1" "more general"]
noncomputable def finiteLocallyFreeNorm {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Morphisms.IsFiniteLocallyFree f] : DeterminantNorm f :=
  Classical.choose (show ∃ N : DeterminantNorm f, ∀ (U : Y.affineOpens),
    let := (f.app U.1).hom.toAlgebra
    ∀ (_ : Module.Finite Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
      (_ : Module.Projective Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1))
      (s : Γ(X, f ⁻¹ᵁ U.1)),
      N.app U.1 s = Algebra.projectiveNorm Γ(Y, U.1) s from by
        exact exists_determinantNorm f)

end DCAG.Divisors

end

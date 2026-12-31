/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceQuotientFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators

/-!
# Quotients of the structure sheaf by ideals of finite type

## Main results

* `DCAG.SheafOfModules.isFinitePresentationOnSite_cokernel_of_mono_unit`: for a sheaf of rings `R`
  on a site and a sheaf of ideals `I` of finite type, the module `R / I` is of finite presentation.
* `isFinitePresentationOnSite_pushforwardStructureSheaf`: for a closed subspace `i : Z ⟶ X` whose
  ideal sheaf is of finite type, the module `i_* 𝒪_Z` is of finite presentation.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DL, 09RP
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u v w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {M : _root_.SheafOfModules.{w} R} (φ : M ⟶ _root_.SheafOfModules.unit R)

/-- For a monomorphism `φ`, the sequence of sections of `M ⟶ R ⟶ R / M` is exact. -/
private theorem exact_app_cokernel_π [Mono φ] (U : Cᵒᵖ) :
    Function.Exact (φ.val.app U) ((cokernel.π φ).val.app U) := by
  refine _root_.SheafOfModules.exact_val_app_cokernel_π φ U ?_
  have : IsIso (Abelian.factorThruImage φ) := isIso_of_mono_of_epi _
  have : IsIso ((_root_.SheafOfModules.evaluation R U).map (Abelian.factorThruImage φ)) :=
    ((_root_.SheafOfModules.evaluation R U).mapIso
      (asIso (Abelian.factorThruImage φ))).isIso_hom
  exact (ConcreteCategory.bijective_of_isIso
    ((_root_.SheafOfModules.evaluation R U).map (Abelian.factorThruImage φ))).2

/-- The image of a function `a` in `R / M` is `a` times the image of `1`. -/
private theorem smul_cokernel_π_app_one {U : Cᵒᵖ} (a : R.obj.obj U) :
    a • (cokernel.π φ).val.app U (unitOf (1 : R.obj.obj U)) =
      (cokernel.π φ).val.app U (unitOf a) := by
  rw [← map_smul, _root_.SheafOfModules.unit_smul]
  exact congrArg _ (congrArg unitOf (mul_one a))

/-- The image of `1` in `R / M` is compatible with restriction. -/
private theorem restrict_cokernel_π_app_one {Y V : C} (g : Y ⟶ V) :
    (cokernel φ).val.restrictₛₗ g.op
        ((cokernel.π φ).val.app (op V) (unitOf (1 : R.obj.obj (op V)))) =
      (cokernel.π φ).val.app (op Y) (unitOf (1 : R.obj.obj (op Y))) := by
  rw [← PresheafOfModules.unit_map_one R.obj g.op]
  exact (PresheafOfModules.naturality_apply (cokernel.π φ).val g.op _).symm

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Let `y` be a section of `M` on `W` that restricts to `Y` as a combination of restrictions of
sections `g k` on `V`.  Then `φ y` restricts to the same combination of the `φ (g k)`. -/
private theorem sum_smul_restrict_app {V W Y : C} (hW : W ⟶ V) (p : Y ⟶ W) {n : ℕ}
    (g : Fin n → M.val.obj (op V)) (y : M.val.obj (op W)) (d : Fin n → R.obj.obj (op Y))
    (h : ∑ k, d k • M.val.restrictₛₗ (p ≫ hW).op (g k) = M.val.restrictₛₗ p.op y) :
    ∑ k, d k • (_root_.SheafOfModules.unit R).val.restrictₛₗ (p ≫ hW).op (φ.val.app (op V) (g k)) =
      (_root_.SheafOfModules.unit R).val.restrictₛₗ p.op (φ.val.app (op W) y) := by
  have hy : φ.val.app (op Y) (M.val.restrictₛₗ p.op y) =
      (_root_.SheafOfModules.unit R).val.restrictₛₗ p.op (φ.val.app (op W) y) :=
    PresheafOfModules.naturality_apply φ.val p.op y
  rw [← hy, ← h, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (congrArg (d k • ·) (PresheafOfModules.naturality_apply φ.val (p ≫ hW).op (g k)).symm).trans
    (map_smul _ (d k) _).symm

/-- Let `φ : M ⟶ R` be a monomorphism and `V` an object over which `M` is generated by finitely many
sections.  Over `V` the module `R / M` has a finite presentation, with the generator `1` and the
generators of `M` as relations. -/
private theorem hasFiniteGlobalPresentation_over_cokernel [Mono φ] (V : C)
    (h : (M.over V).HasFiniteGlobalGenerators) :
    ((cokernel φ).over V).HasFiniteGlobalPresentation := by
  obtain ⟨n, g, hgen⟩ := exists_generates_of_hasFiniteGlobalGenerators_over M V h
  refine _root_.SheafOfModules.hasFiniteGlobalPresentation_over_of_generates (cokernel φ) V
    (n := 1) (p := n) (fun _ ↦ (cokernel.π φ).val.app (op V) (unitOf (1 : R.obj.obj (op V))))
    (fun k _ ↦ unitVal (φ.val.app (op V) (g k))) (fun k ↦ ?_) (fun W f t ↦ ?_) fun W hW τ hτ ↦ ?_
  · rw [Fin.sum_univ_one, smul_cokernel_π_app_one]
    exact ((exact_app_cokernel_π φ (op V)) _).mpr ⟨g k, rfl⟩
  · obtain ⟨T, hT, himg⟩ := EpiMono.exists_covering_of_epi (cokernel.π φ) t
    refine ⟨T, hT, fun Y p hp ↦ ?_⟩
    obtain ⟨y, hy⟩ := himg p hp
    refine ⟨fun _ ↦ unitVal y, ?_⟩
    rw [Fin.sum_univ_one, restrict_cokernel_π_app_one, smul_cokernel_π_app_one]
    exact hy
  · rw [Fin.sum_univ_one, restrict_cokernel_π_app_one, smul_cokernel_π_app_one] at hτ
    obtain ⟨y, hy⟩ := (exact_app_cokernel_π φ (op W) (unitOf (τ 0))).mp hτ
    obtain ⟨T, hT, hd⟩ := hgen W hW y
    refine ⟨T, hT, fun Y p hp ↦ ?_⟩
    obtain ⟨d, hdY⟩ := hd Y p hp
    refine ⟨d, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have := sum_smul_restrict_app φ hW p g y d hdY
    rw [hy] at this
    exact this

/-- Let `φ : M ⟶ R` be a monomorphism of modules over a sheaf of rings `R` on a site.  If `M` is of
finite type, then `R / M` is of finite presentation. -/
theorem isFinitePresentationOnSite_cokernel_of_mono_unit [Mono φ] (h : M.IsFiniteTypeOnSite) :
    (cokernel φ).IsFinitePresentationOnSite where
  locally_hasFiniteGlobalPresentation U := by
    obtain ⟨I, V, f, hcover, hV⟩ := h.locally_finitelyGenerated U
    exact ⟨I, V, f, hcover, fun i ↦ hasFiniteGlobalPresentation_over_cokernel φ (V i) (hV i)⟩

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

/-- Let `i : Z ⟶ X` be the inclusion of a closed subspace whose ideal sheaf is of finite type.  Then
`i_* 𝒪_Z` is an `𝒪_X`-module of finite presentation. -/
theorem isFinitePresentationOnSite_pushforwardStructureSheaf (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)
    (h : SheafOfModules.IsFiniteTypeOnSite (definingIdealSheaf B S hS X Z).toSheafOfModules) :
    (pushforwardStructureSheaf B S hS X Z).IsFinitePresentationOnSite := by
  have : Mono (definingIdealSheaf B S hS X Z).ι :=
    (definingIdealShortComplex_shortExact B S hS X Z).mono_f
  have h := DCAG.SheafOfModules.isFinitePresentationOnSite_cokernel_of_mono_unit
    (definingIdealSheaf B S hS X Z).ι h
  exact .of_iso (conormalAlgebraDegreeZeroIso B S hS X Z) h

end AlgebraicGeometry.Space

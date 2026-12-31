/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/LocalOnSource/SourceLocalityTransfer.lean,
StacksFrontier/AlgebraicGeometry/Spaces/FpqcSourceLocalityTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcCoveringRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Coverings by schemes in the topologies of algebraic spaces

Each of the five topologies on the algebraic spaces over `S` ([Stacks, Tag 03YH]) has a counterpart
on schemes.

## Main definitions

* `AlgebraicGeometry.Space.Topology.schemePrecoverage`: this counterpart.

## Main results

* `AlgebraicGeometry.Space.scheme_family_jointly_surjective_of_points`: a family of morphisms of
  schemes is jointly surjective if it is so on the points of the associated algebraic spaces.
* `AlgebraicGeometry.Space.isFpqcCovering_yoneda_of_isCovering`,
  `AlgebraicGeometry.Space.Topology.isCovering_yoneda`: a covering of a scheme by schemes, in the
  sense of algebraic spaces, is a covering of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A family of morphisms of schemes is jointly surjective if it is so on the points of the
associated algebraic spaces. -/
theorem scheme_family_jointly_surjective_of_points
    {I : Type v} (U : I → BigFppfOver B S hS) (V : BigFppfOver B S hS) (f : ∀ i, U i ⟶ V)
    (hpoints : (⋃ i, Set.range (pointsMap B S hS (yoneda.obj (U i))
      (yoneda.map (f i)))) = Set.univ) :
    ∀ x : (BigFppfOver.toScheme B S hS).obj V,
      ∃ i y, ((BigFppfOver.toScheme B S hS).map (f i)) y = x := by
  intro x
  obtain ⟨i, q, hq⟩ := Set.mem_iUnion.1
    (hpoints.ge (Set.mem_univ ((pointsEquivScheme B S hS V).symm x)))
  refine ⟨i, pointsToScheme B S hS (U i) q, ?_⟩
  rw [← pointsToScheme_pointsMap_yoneda, hq]
  exact (pointsEquivScheme B S hS V).apply_symm_apply x

/-- An fpqc covering family of algebraic spaces over `S` whose members and target are objects of the
site is an fpqc covering family of schemes. -/
theorem isFpqcCovering_yoneda_of_isCovering
    {I : Type v} (U : I → BigFppfOver B S hS) (V : BigFppfOver B S hS) (f : ∀ i, U i ⟶ V)
    (hcover : Topology.IsCovering .fpqc B S hS
      (fun i ↦ yoneda.obj (U i)) (fun i ↦ yoneda.map (f i))) :
    Presieve.ofArrows
      (fun i ↦ (BigFppfOver.toScheme B S hS).obj (U i))
      (fun i ↦ (BigFppfOver.toScheme B S hS).map (f i)) ∈
      Scheme.fpqcPrecoverage ((BigFppfOver.toScheme B S hS).obj V) := by
  obtain ⟨-, -, hc⟩ := hcover
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨W, hW, hWf⟩ := exists_fpqcCovering_refinement hc (𝟙 (yoneda.obj V))
  choose k l hl using hWf
  let E : PreZeroHypercover (T.obj V) := ⟨I, fun i ↦ T.obj (U i), fun i ↦ T.map (f i)⟩
  let G : PreZeroHypercover (T.obj V) := ⟨W.I₀, fun p ↦ T.obj (W.X p), fun p ↦ T.map (W.f p)⟩
  let φ : G.Hom E :=
    { s₀ := k
      h₀ p := T.map (yoneda.preimage (l p))
      w₀ p := (T.map_comp _ _).symm.trans (congrArg T.map (yoneda.map_injective (by simp [hl p]))) }
  have : QuasiCompactCover G := Scheme.presieve₀_mem_qcPrecoverage_iff.1 hW.1
  refine ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.2 (QuasiCompactCover.of_hom φ),
    (Scheme.presieve₀_mem_precoverage_iff E).2 ⟨fun x ↦ ?_, fun i ↦ hc.1 i _ _ (𝟙 _) (𝟙 _) (f i)
      (presheaf_etale_id B S hS _) (presheaf_etale_id B S hS _) (by simp)⟩⟩
  obtain ⟨p, y, rfl⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 hW.2).1 x
  exact ⟨k p, φ.h₀ p y, by rw [← Scheme.Hom.comp_apply, φ.w₀]⟩

/-- The precoverage on schemes that corresponds to one of the five topologies on algebraic spaces.
-/
def Topology.schemePrecoverage : Topology → Precoverage Scheme.{u}
  | .fpqc => Scheme.fpqcPrecoverage
  | .fppf => Scheme.fppfPrecoverage
  | .syntomic => Scheme.precoverage (@Syntomic.{u})
  | .smooth => Scheme.precoverage (@Smooth.{u})
  | .etale => Scheme.etalePrecoverage

/-- A `τ`-covering family of algebraic spaces over `S` whose members and target are objects of the
site is a covering family of schemes for the counterpart of `τ`. -/
theorem Topology.isCovering_yoneda (τ : Topology) {I : Type v}
    (U : I → BigFppfOver B S hS) (V : BigFppfOver B S hS) (f : ∀ i, U i ⟶ V)
    (hcover : τ.IsCovering B S hS
      (fun i ↦ yoneda.obj (U i)) (fun i ↦ yoneda.map (f i))) :
    Presieve.ofArrows
      (fun i ↦ (BigFppfOver.toScheme B S hS).obj (U i))
      (fun i ↦ (BigFppfOver.toScheme B S hS).map (f i)) ∈
      τ.schemePrecoverage ((BigFppfOver.toScheme B S hS).obj V) := by
  have hid (W : BigFppfOver B S hS) := presheaf_etale_id B S hS W
  have hsq (i : I) :
      yoneda.map (f i) ≫ 𝟙 (yoneda.obj V) = 𝟙 (yoneda.obj (U i)) ≫ yoneda.map (f i) := by simp
  cases τ with
  | fpqc => exact isFpqcCovering_yoneda_of_isCovering B S hS U V f hcover
  | fppf =>
    obtain ⟨-, -, hc⟩ := hcover
    exact (Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨scheme_family_jointly_surjective_of_points B S hS U V f hc.jointly_surjective, fun i ↦
        ⟨hc.flat i _ _ _ _ _ (hid _) (hid _) (hsq i),
          hc.locallyOfFinitePresentation i _ _ _ _ _ (hid _) (hid _) (hsq i)⟩⟩
  | syntomic =>
    obtain ⟨-, -, hc⟩ := hcover
    exact (Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨scheme_family_jointly_surjective_of_points B S hS U V f hc.jointly_surjective, fun i ↦
        hc.syntomic i _ _ _ _ _ (hid _) (hid _) (hsq i)⟩
  | smooth =>
    obtain ⟨-, -, hc⟩ := hcover
    exact (Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨scheme_family_jointly_surjective_of_points B S hS U V f hc.jointly_surjective, fun i ↦
        hc.smooth i _ _ _ _ _ (hid _) (hid _) (hsq i)⟩
  | etale =>
    obtain ⟨-, -, hc⟩ := hcover
    exact (Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨scheme_family_jointly_surjective_of_points B S hS U V f hc.jointly_surjective, fun i ↦
        (presheaf_yoneda_map_etale_iff B S hS (f i)).1 (by simpa using hc.etale i _ _ (hid (U i)))⟩

end AlgebraicGeometry.Space

end

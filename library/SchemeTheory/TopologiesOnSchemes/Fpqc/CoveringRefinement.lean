/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/CoveringRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionExistence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Refining an fpqc covering in the big fppf category over a scheme

An fpqc covering of an object `X` of the big fppf category over `S` is refined by an affine open
covering of `X` followed by standard fpqc coverings of its members.

## Main results

* `AlgebraicGeometry.Scheme.ofArrows_mem_fpqcPrecoverage_of_finite`: a standard fpqc covering is an
  fpqc covering.
* `AlgebraicGeometry.BigFppfOver.exists_affine_flat_family_of_isAffineOpen`: the standard fpqc
  covering of one affine open.
* `AlgebraicGeometry.BigFppfOver.exists_zariski_affine_flat_refinement`: the refinement.

## Implementation notes

A standard fpqc covering need not be of finite presentation, so
`AlgebraicGeometry.IsStandardFppfCovering` does not apply and the conditions are written out.

## References

* [Stacks Project, Tag 022F](https://stacks.math.columbia.edu/tag/022F)
* [Stacks Project, Tag 022H](https://stacks.math.columbia.edu/tag/022H)
* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-! ### Standard fpqc coverings of a scheme -/

/-- A finite jointly surjective family of flat morphisms from affine schemes to an affine scheme is
an fpqc covering. -/
@[sga "3 IV 6.3.1" "(v), special case", sga "3 IV 6.3.2" "special case"]
theorem Scheme.ofArrows_mem_fpqcPrecoverage_of_finite {T : Scheme.{u}} (hT : IsAffine T)
    {m : ℕ} (Y : Fin m → Scheme.{u}) (q : ∀ i, Y i ⟶ T) (hY : ∀ i, IsAffine (Y i))
    (hq : ∀ i, Flat (q i)) (hcov : ∀ x : T, ∃ i, x ∈ Set.range (q i)) :
    Presieve.ofArrows Y q ∈ Scheme.fpqcPrecoverage T := by
  have := hT
  let 𝒰 : T.Cover (Scheme.precoverage @Flat) := Scheme.Cover.mkOfCovers (Fin m) Y q hcov hq
  have hcompact : ∀ i, QuasiCompact (𝒰.f i) := fun i ↦ by
    change QuasiCompact (q i)
    have := hY i
    infer_instance
  have : Scheme.JointlySurjective (Scheme.precoverage (@Flat.{u})) :=
    @Scheme.instJointlySurjectivePrecoverage.{u} (@Flat.{u})
  have hfin : Finite 𝒰.I₀ := inferInstanceAs (Finite (Fin m))
  have hqc : QuasiCompactCover 𝒰.toPreZeroHypercover := QuasiCompactCover.of_finite
  exact ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.2 hqc,
    (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨hcov, hq⟩⟩

namespace BigFppfOver

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The refinement over one affine open -/

/-- An open subscheme of the scheme underlying `X`, as an object of the big fppf category over
`S`. -/
private noncomputable def openObj (X : BigFppfOver B S hS) (U : ((toScheme B S hS).obj X).Opens) :
    BigFppfOver B S hS :=
  Over.mk (Y := (⟨U, Scheme.size_lt_of_isOpenImmersion U.ι X.left.2⟩ : B.Schemes))
    (ObjectProperty.homMk (U.ι ≫ X.hom.hom))

/-- The inclusion of an open subscheme, in the big fppf category over `S`. -/
private noncomputable def openObjι (X : BigFppfOver B S hS)
    (U : ((toScheme B S hS).obj X).Opens) : openObj X U ⟶ X :=
  Over.homMk (ObjectProperty.homMk U.ι) (by apply ObjectProperty.hom_ext; rfl)

/-- The restriction of a morphism to open subschemes, in the big fppf category over `S`. -/
private noncomputable def openObjMap {X Z : BigFppfOver B S hS} (g : Z ⟶ X)
    (U : ((toScheme B S hS).obj X).Opens) (V : ((toScheme B S hS).obj Z).Opens)
    (h : V ≤ (toScheme B S hS).map g ⁻¹ᵁ U) : openObj Z V ⟶ openObj X U :=
  Over.homMk (ObjectProperty.homMk (((toScheme B S hS).map g).resLE U V h)) (by
    apply ObjectProperty.hom_ext
    change (((toScheme B S hS).map g).resLE U V h ≫ U.ι) ≫ X.hom.hom = V.ι ≫ Z.hom.hom
    rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
    exact congrArg (fun k ↦ V.ι ≫ k) (congrArg InducedCategory.Hom.hom (Over.w g)))

private theorem openObjMap_comp {X Z : BigFppfOver B S hS} (g : Z ⟶ X)
    (U : ((toScheme B S hS).obj X).Opens) (V : ((toScheme B S hS).obj Z).Opens)
    (h : V ≤ (toScheme B S hS).map g ⁻¹ᵁ U) :
    openObjMap g U V h ≫ openObjι X U = openObjι Z V ≫ g := by
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  exact Scheme.Hom.resLE_comp_ι _ h

/-- Let `g i : Z i ⟶ X` be flat morphisms in the big fppf category over `S`, `U` an affine open of
`X` and `V i` finitely many affine opens of the sources whose images have union `U`. Then the `V i ⟶
U` are a standard fpqc covering in this category. -/
theorem exists_affine_flat_family_of_isAffineOpen {X : BigFppfOver B S hS} {ι : Type*}
    (Z : ι → BigFppfOver B S hS) (g : ∀ i, Z i ⟶ X)
    (hflat : ∀ i, Flat ((toScheme B S hS).map (g i)))
    {U : ((toScheme B S hS).obj X).Opens} (hU : IsAffineOpen U)
    {m : ℕ} (a : Fin m → ι) (V : ∀ i, ((toScheme B S hS).obj (Z (a i))).Opens)
    (hVaff : ∀ i, IsAffineOpen (V i))
    (hVcov : ⋃ i, ((toScheme B S hS).map (g (a i))) '' (V i) = (U : Set _)) :
    ∃ (Y : BigFppfOver B S hS) (u : Y ⟶ X) (W : Fin m → BigFppfOver B S hS)
      (w : ∀ i, W i ⟶ Y),
      IsAffine ((toScheme B S hS).obj Y) ∧
      IsOpenImmersion ((toScheme B S hS).map u) ∧
      Set.range ((toScheme B S hS).map u) = (U : Set _) ∧
      (∀ i, IsAffine ((toScheme B S hS).obj (W i))) ∧
      (∀ i, Flat ((toScheme B S hS).map (w i))) ∧
      Presieve.ofArrows W w ∈ Scheme.fpqcPrecoverage.comap (toScheme B S hS) Y ∧
      ∀ i, ∃ v : W i ⟶ Z (a i), w i ≫ u = v ≫ g (a i) := by
  have hle (i) : V i ≤ ((toScheme B S hS).map (g (a i))) ⁻¹ᵁ U := fun p hp ↦ by
    change _ ∈ (U : Set ((toScheme B S hS).obj X))
    exact hVcov ▸ Set.mem_iUnion.2 ⟨i, p, hp, rfl⟩
  have hresflat (i) : Flat (((toScheme B S hS).map (g (a i))).resLE U (V i) (hle i)) := by
    have := hflat (a i)
    infer_instance
  refine ⟨openObj X U, openObjι X U, fun i ↦ openObj (Z (a i)) (V i),
    fun i ↦ openObjMap (g (a i)) U (V i) (hle i), hU, inferInstanceAs (IsOpenImmersion U.ι),
    U.range_ι, hVaff, hresflat, ?_, fun i ↦ ⟨openObjι _ _, openObjMap_comp _ _ _ _⟩⟩
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  refine Scheme.ofArrows_mem_fpqcPrecoverage_of_finite (T := U) hU (fun i ↦ (V i : Scheme.{u})) _
    hVaff hresflat fun y ↦ ?_
  obtain ⟨i, p, hp, hpe⟩ := Set.mem_iUnion.1 (hVcov.symm.subset (show y.1 ∈ (U : Set _) from y.2))
  refine ⟨i, ⟨p, hp⟩, U.ι.isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun q : (V i : Scheme.{u}) ⟶ (toScheme B S hS).obj X ↦ q ⟨p, hp⟩)
    (Scheme.Hom.resLE_comp_ι ((toScheme B S hS).map (g (a i))) (hle i))).trans hpe

/-! ### The refinement -/

/-- **Stacks 022H** in the big fppf category over `S`: an fpqc covering `R` of `X` is refined by a
Zariski covering `u j : Y j ⟶ X` by affine objects together with standard fpqc coverings `w j i : W
j i ⟶ Y j`. -/
@[sga "3 IV 6.3.1" "(i), special case"]
theorem exists_zariski_affine_flat_refinement {X : BigFppfOver B S hS} (R : Presieve X)
    (hR : R ∈ Scheme.fpqcPrecoverage.comap (toScheme B S hS) X) :
    ∃ (J : Type u) (Y : J → BigFppfOver B S hS) (u : ∀ j, Y j ⟶ X) (m : J → ℕ)
      (W : ∀ j, Fin (m j) → BigFppfOver B S hS) (w : ∀ j i, W j i ⟶ Y j),
      (∀ j, IsAffine ((toScheme B S hS).obj (Y j))) ∧
      (∀ j, IsOpenImmersion ((toScheme B S hS).map (u j))) ∧
      Presieve.ofArrows Y u ∈ Scheme.zariskiPrecoverage.comap (toScheme B S hS) X ∧
      (∀ j i, IsAffine ((toScheme B S hS).obj (W j i))) ∧
      (∀ j i, Flat ((toScheme B S hS).map (w j i))) ∧
      (∀ j, Presieve.ofArrows (W j) (w j) ∈
        Scheme.fpqcPrecoverage.comap (toScheme B S hS) (Y j)) ∧
      ∀ j i, ∃ (T : BigFppfOver B S hS) (f : T ⟶ X), R f ∧
        ∃ v : W j i ⟶ T, w j i ≫ u j = v ≫ f := by
  classical
  obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  obtain ⟨hqc, hfl⟩ := hR
  have hflat : ∀ i, Flat ((toScheme B S hS).map (g i)) :=
    fun i ↦ ((Scheme.ofArrows_mem_precoverage_iff _).mp hfl).2 i
  let E : PreZeroHypercover _ :=
    ⟨ι, fun i ↦ (toScheme B S hS).obj (Z i), fun i ↦ (toScheme B S hS).map (g i)⟩
  have hEqc : QuasiCompactCover E := Scheme.presieve₀_mem_qcPrecoverage_iff.mp hqc
  choose m a V hVaff hVcov using fun (U : ((toScheme B S hS).obj X).affineOpens) ↦
    QuasiCompactCover.exists_isAffineOpen_of_isCompact E U.2.isCompact
  choose Y u W w hYaff hu hrange hWaff hwflat hWfpqc hfac using
    fun (U : ((toScheme B S hS).obj X).affineOpens) ↦
      exists_affine_flat_family_of_isAffineOpen Z g hflat U.2 (a U) (V U) (hVaff U) (hVcov U)
  refine ⟨_, Y, u, m, W, w, hYaff, hu, ?_, hWaff, hwflat, hWfpqc,
    fun j i ↦ ⟨Z (a j i), g (a j i), ⟨a j i⟩, hfac j i⟩⟩
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  refine (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ?_, fun j ↦ hu j⟩
  obtain ⟨W', hW', hxW', -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (toScheme B S hS).obj X) (x := x) (U := ⊤) trivial
  exact ⟨⟨W', hW'⟩, (hrange ⟨W', hW'⟩).symm ▸ hxW'⟩

end BigFppfOver

end AlgebraicGeometry

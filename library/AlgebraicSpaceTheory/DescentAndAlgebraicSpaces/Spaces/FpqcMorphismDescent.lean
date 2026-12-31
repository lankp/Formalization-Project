/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcCoveringRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.IndQuasiAffineFpqcSheaf
public import Preliminaries.SitesAndSheaves.DescentAlongLocallySurjective

/-!
# Fpqc descent of morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.existsUnique_desc_of_fpqcCovering_of_target_isSheaf_fpqc`: compatible
  morphisms from the members of an fpqc covering to an fpqc sheaf descend uniquely.
* `AlgebraicGeometry.Space.existsUnique_desc_of_fpqcCovering`: compatible morphisms from the
  members of an fpqc covering to an algebraic space descend uniquely.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u v

/-- Let `{Xᵢ ⟶ Y}` be an fpqc covering family of algebraic spaces over `S`, and let `Z` be an
algebraic space that is a sheaf for the fpqc topology. Morphisms `Xᵢ ⟶ Z` that agree on the fibre
products `Xᵢ ×[Y] Xⱼ` are the restrictions of a unique morphism `Y ⟶ Z`. -/
theorem existsUnique_desc_of_fpqcCovering_of_target_isSheaf_fpqc
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X : I → AlgebraicSpaces B S hS}
    {Y : AlgebraicSpaces B S hS}
    (f : ∀ i, X i ⟶ Y)
    (hf : IsFpqcCovering B S hS (fun i ↦ (f i).hom))
    (Z : AlgebraicSpaces B S hS)
    (hZfpqc : Presheaf.IsSheaf
      ((Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck) Z.obj)
    (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j,
      (ObjectProperty.homMk (pullback.fst (f i).hom (f j).hom) :
        AlgebraicSpaces.fiberProduct B S hS (f i) (f j) ⟶ X i) ≫ g i =
      (ObjectProperty.homMk (pullback.snd (f i).hom (f j).hom) :
        AlgebraicSpaces.fiberProduct B S hS (f i) (f j) ⟶ X j) ≫ g j) :
    ∃! h : Y ⟶ Z, ∀ i, f i ≫ h = g i := by
  have hloc (T : BigFppfOver B S hS) (y : Y.obj.obj (op T)) :
      ∃ R ∈ (Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck T,
        ∀ (W : BigFppfOver B S hS) (k : W ⟶ T), R k →
          ∃ (i : I) (x : (X i).obj.obj (op W)), (f i).hom.app (op W) x = Y.obj.map k.op y := by
    obtain ⟨W, hW, h⟩ := exists_fpqcCovering_refinement hf (yonedaEquiv.symm y)
    refine ⟨_, Precoverage.generate_mem_toGrothendieck (R := Presieve.ofArrows W.X W.f) ?_, ?_⟩
    · rwa [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    · rintro V _ ⟨_, r, _, ⟨k⟩, rfl⟩
      obtain ⟨i, l, hl⟩ := h k
      refine ⟨i, yonedaEquiv (yoneda.map r ≫ l), ?_⟩
      rw [← yonedaEquiv_comp, Category.assoc, hl, ← Category.assoc, ← Functor.map_comp,
        ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  obtain ⟨d, hd, hdu⟩ := Presieve.IsSheaf.existsUnique_desc
    ((isSheaf_iff_isSheaf_of_type _ Z.obj).1 hZfpqc) (f := fun i ↦ (f i).hom) hloc
    (fun i j ↦ IsPullback.of_hasPullback (f i).hom (f j).hom) (g := fun i ↦ (g i).hom)
    fun i j ↦ congrArg (·.hom) (hg i j)
  exact ⟨ObjectProperty.homMk d, fun i ↦ ObjectProperty.hom_ext _ (hd i), fun d' hd' ↦
    ObjectProperty.hom_ext _ (hdu d'.hom fun i ↦ congrArg (·.hom) (hd' i))⟩

/-- **Stacks 04P2.** Let `{Xᵢ ⟶ Y}` be an fpqc covering family of algebraic spaces over `S` and `Z`
an algebraic space over `S`. Morphisms `Xᵢ ⟶ Z` that agree on the fibre products `Xᵢ ×[Y] Xⱼ` are
the restrictions of a unique morphism `Y ⟶ Z`. -/
@[stacks 04P2]
theorem existsUnique_desc_of_fpqcCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X : I → AlgebraicSpaces B S hS}
    {Y : AlgebraicSpaces B S hS}
    (f : ∀ i, X i ⟶ Y)
    (hf : IsFpqcCovering B S hS (fun i ↦ (f i).hom))
    (Z : AlgebraicSpaces B S hS)
    (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j,
      (ObjectProperty.homMk (pullback.fst (f i).hom (f j).hom) :
        AlgebraicSpaces.fiberProduct B S hS (f i) (f j) ⟶ X i) ≫ g i =
      (ObjectProperty.homMk (pullback.snd (f i).hom (f j).hom) :
        AlgebraicSpaces.fiberProduct B S hS (f i) (f j) ⟶ X j) ≫ g j) :
    ∃! h : Y ⟶ Z, ∀ i, f i ≫ h = g i :=
  existsUnique_desc_of_fpqcCovering_of_target_isSheaf_fpqc B S hS f hf Z
    (IsAlgebraicSpace.isSheaf_fpqc Z.property) g hg

end AlgebraicGeometry.Space

end

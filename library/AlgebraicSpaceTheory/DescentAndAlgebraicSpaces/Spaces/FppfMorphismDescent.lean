/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FppfMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import Preliminaries.SitesAndSheaves.DescentAlongLocallySurjective
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Fppf descent of morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.exists_sieve_factorization_of_isFppfCovering`: a morphism from a scheme
  to an algebraic space factors locally through the members of an fppf covering.
* `AlgebraicGeometry.Space.existsUnique_desc_of_isFppfCovering`: compatible morphisms from the
  members of an fppf covering to a sheaf descend uniquely.
* `AlgebraicGeometry.Space.hom_ext_of_isFppfCovering`: morphisms to a sheaf that agree on the
  members of an fppf covering are equal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

/-- Let `{Xᵢ ⟶ F}` be an fppf covering family of algebraic spaces and `g : U ⟶ F` a morphism from
an object of the site. There is a covering sieve of `U` such that the composite of each of its
members with `g` factors through some `Xᵢ`. -/
theorem exists_sieve_factorization_of_isFppfCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F)
    (hf : IsFppfCovering B S hS X f)
    (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ F) :
    ∃ R : Sieve U, R ∈ BigFppfOver.topology B S hS U ∧
      ∀ ⦃W : BigFppfOver B S hS⦄ (k : W ⟶ U), R k →
        ∃ (i : I) (η : yoneda.obj W ⟶ X i), η ≫ f i = yoneda.map k ≫ g := by
  let F' : AlgebraicSpaces B S hS := ⟨F, hf.target_isAlgebraicSpace⟩
  let X' (i : I) : AlgebraicSpaces B S hS := ⟨X i, hf.source_isAlgebraicSpace i⟩
  let f' (i : I) : X' i ⟶ F' := ObjectProperty.homMk (f i)
  let U' : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  let g' : U' ⟶ F' := ObjectProperty.homMk g
  obtain ⟨T, a, hT⟩ := exists_fppfCovering_scheme_refinement B S hS _ _
    (isFppfCovering_fibreProduct B S hS X' f' g' hf)
  let q (i : I) : T i ⟶ U := yoneda.preimage (a i ≫ pullback.fst g (f i))
  have hq (i : I) : yoneda.map (q i) = a i ≫ pullback.fst g (f i) := yoneda.map_preimage _
  refine ⟨_, BigFppfOver.sieve_generate_ofArrows_mem_topology T q
    (yoneda_fppfCovering_mem_fppfPrecoverage B S hS T U q (by
      have h : IsFppfCovering B S hS (fun i ↦ yoneda.obj (T i))
        (fun i ↦ a i ≫ pullback.fst g (f i)) := hT
      simpa only [hq] using h)), ?_⟩
  rintro W _ ⟨_, m, _, ⟨i⟩, rfl⟩
  refine ⟨i, yoneda.map m ≫ a i ≫ pullback.snd g (f i), ?_⟩
  rw [Functor.map_comp, hq]
  simp only [Category.assoc]
  exact congrArg (fun t ↦ yoneda.map m ≫ a i ≫ t) (pullback.condition (f := g) (g := f i)).symm

/-- Let `{Xᵢ ⟶ F}` be an fppf covering family of algebraic spaces and `Z` a sheaf on the big fppf
site of `S`. Morphisms `Xᵢ ⟶ Z` that agree on the fibre products `Xᵢ ×[F] Xⱼ` are the restrictions
of a unique morphism `F ⟶ Z`. This is the fppf case of [Stacks, Tag 04P2]. -/
theorem existsUnique_desc_of_isFppfCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F)
    (hf : IsFppfCovering B S hS X f)
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Z)
    (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j : I,
      pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) :
    ∃! d : F ⟶ Z, ∀ i, f i ≫ d = g i := by
  refine Presieve.IsSheaf.existsUnique_desc ((isSheaf_iff_isSheaf_of_type _ Z).1 hZ) (fun T y ↦ ?_)
    (fun i j ↦ IsPullback.of_hasPullback (f i) (f j)) hg
  obtain ⟨R, hR, h⟩ := exists_sieve_factorization_of_isFppfCovering B S hS X f hf T
    (yonedaEquiv.symm y)
  refine ⟨R, hR, fun W k hk ↦ ?_⟩
  obtain ⟨i, η, hη⟩ := h k hk
  exact ⟨i, yonedaEquiv η, by
    rw [← yonedaEquiv_comp, hη, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]⟩

/-- Two morphisms to a sheaf that agree on the members of an fppf covering family of algebraic
spaces are equal. -/
theorem hom_ext_of_isFppfCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F)
    (hf : IsFppfCovering B S hS X f)
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Z)
    {a b : F ⟶ Z} (hab : ∀ i, f i ≫ a = f i ≫ b) : a = b := by
  obtain ⟨d, _, hdu⟩ := existsUnique_desc_of_isFppfCovering B S hS X f hf hZ
    (fun i ↦ f i ≫ a) fun i j ↦ pullback.condition_assoc a
  exact (hdu a fun _ ↦ rfl).trans (hdu b fun i ↦ (hab i).symm).symm

end AlgebraicGeometry.Space

end

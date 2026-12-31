/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FppfSourceLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import SchemeTheory.Descent.Morphisms.EtaleSourceLocality
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria

/-!
# Finite type is fppf local on the source

## Main results

* `AlgebraicGeometry.exists_finite_affine_fppf_refinement`: an fppf covering of an affine scheme has
  a finite refinement by affine opens of its members.
* `AlgebraicGeometry.LocallyOfFiniteType.isLocalAtSource_fppfPrecoverage`: being locally of finite
  type is local on the source for the fppf topology.

## References

* [Stacks Project, Tag 036O](https://stacks.math.columbia.edu/tag/036O)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- Every point of a scheme is in the image of an affine open subscheme of a member of a given fppf
covering. -/
private theorem exists_isOpenImmersion_mem_range {T : Scheme.{u}}
    (U : T.Cover.{v} Scheme.fppfPrecoverage) (t : T) :
    ∃ (i : U.I₀) (R : CommRingCat.{u}) (j : Spec R ⟶ U.X i), IsOpenImmersion j ∧
      Flat (j ≫ U.f i) ∧ LocallyOfFinitePresentation (j ≫ U.f i) ∧
        t ∈ Set.range (j ≫ U.f i) := by
  obtain ⟨hcov, hprop⟩ := (Scheme.presieve₀_mem_precoverage_iff U.toPreZeroHypercover).mp U.mem₀
  obtain ⟨i, y, hy⟩ := hcov t
  have : Flat (U.f i) := (hprop i).1
  have : LocallyOfFinitePresentation (U.f i) := (hprop i).2
  obtain ⟨z, hz⟩ := (U.X i).affineOpenCover.covers y
  exact ⟨i, _, (U.X i).affineOpenCover.f _, inferInstance, inferInstance, inferInstance, z,
    (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (U.f i) hz).trans hy)⟩

/-- An fppf covering of an affine scheme has a finite refinement whose members are affine open
subschemes of members of the covering. -/
theorem exists_finite_affine_fppf_refinement {T : Scheme.{u}} [IsAffine T]
    (U : T.Cover.{v} Scheme.fppfPrecoverage) :
    ∃ (V : T.AffineCover.{u} (@Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}))
        (refinement : V.cover.toPreZeroHypercover.Hom U.toPreZeroHypercover),
      Finite V.I₀ ∧ ∀ j, IsOpenImmersion (refinement.h₀ j) := by
  classical
  choose i R j hj hflat hlfp hmem using exists_isOpenImmersion_mem_range U
  let g (t : T) : Spec (R t) ⟶ T := j t ≫ U.f (i t)
  obtain ⟨s, hs₀⟩ := CompactSpace.elim_nhds_subcover (fun t : T => Set.range (g t))
    fun t => (g t).isOpenMap.isOpen_range.mem_nhds (hmem t)
  have hs (t : T) : ∃ q : s, t ∈ Set.range (g q.1) := by
    have ht : t ∈ (⊤ : Set T) := trivial
    rw [← hs₀, Set.mem_iUnion] at ht
    rcases ht with ⟨q, _, ⟨hq, rfl⟩, hqt⟩
    exact ⟨⟨q, hq⟩, hqt⟩
  let V : T.AffineCover.{u} (@Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
    { I₀ := s
      X q := R q.1
      f q := g q.1
      idx t := (hs t).choose
      covers t := (hs t).choose_spec
      map_prop q := ⟨hflat q.1, hlfp q.1⟩ }
  exact ⟨V, { s₀ q := i q.1
              h₀ q := j q.1
              w₀ q := rfl },
    inferInstanceAs (Finite s), fun q => hj q.1⟩

/-- **Stacks 036O.** Being locally of finite type is local on the source for the fppf topology of
schemes. -/
@[stacks 036O, ega "IV 11.3.16" "local finite type of g", sga "3 V 9.1" "partial"]
instance LocallyOfFiniteType.isLocalAtSource_fppfPrecoverage :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
  letI : MorphismProperty.RespectsLeft
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (@Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
    { precomp := fun i hi f hf => by
        have : LocallyOfFinitePresentation i := hi.2
        have : LocallyOfFiniteType f := hf
        exact inferInstance }
  letI : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  letI : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @LocallyOfFiniteType.{u}) (Q := RingHom.FiniteType)
  isLocalAtSource_fppf_of_affine_descent (@LocallyOfFiniteType.{u})
    fun {_X' _X _Y} _ _ _ g f hg hgflat hglfp hcomp => by
      have : Surjective g := hg
      have : Flat g := hgflat
      have : LocallyOfFinitePresentation g := hglfp
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
      refine RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
        (f := f.appTop.hom) (g := g.appTop.hom) ?_ ?_
        (Scheme.Hom.finitePresentation_appTop g)
      · simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          HasRingHomProperty.appTop (@LocallyOfFiniteType.{u}) (g ≫ f) hcomp
      · exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry

end

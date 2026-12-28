/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Existence
public import StacksFrontier.AlgebraicGeometry.Duality.FiniteTwistedTrace
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.CodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Neighbourhood
import StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionUpperShriekDualizing
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.AffinePerfectGenerator

/-!
# A dualizing complex near a point of codimension at most one

## Main results

* `AlgebraicGeometry.RationalSection.exists_isAffineOpen_isGE_bijective_smul`: near a point of
  codimension at most one the lowest cohomology sheaf of a dualizing complex is free of rank one.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open Stacks.Duality Stacks.Duality.FiniteTrace Stacks.Duality.OpenImmersion
open Stacks.ModuleSkyscraper

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [IsLocallyNoetherian W]

/-- If the cohomology sheaves of $\omega$ are coherent and their stalks at `x` vanish below degree
`m`, then $\omega$ has no cohomology below degree `m` over a neighbourhood of `x`. -/
theorem exists_opens_forall_isGE (ω : DerivedCategory W.Modules)
    (hc : ∀ i, (cohomologySheaf ω i).IsCoherent) (hb : DerivedCategoryB.IsBoundedBelow ω)
    {x : W} {m : ℤ}
    (h : ∀ i < m, Subsingleton ((modulesStalkFunctor W x).obj (cohomologySheaf ω i))) :
    ∃ O : W.Opens, x ∈ O ∧ ∀ U ≤ O, ((derivedRestrict U.ι).obj ω).IsGE m := by
  obtain ⟨a, ha⟩ := hb
  choose! O hxO hO using fun i (hi : i < m) ↦
    Scheme.Modules.exists_opens_subsingleton_stalk (cohomologySheaf ω i) (h i hi)
  refine ⟨⟨⋂ i ∈ Set.Ico a m, O i, (Set.finite_Ico a m).isOpen_biInter fun i _ ↦ (O i).2⟩,
    Set.mem_iInter₂.2 fun i hi ↦ hxO i hi.2, fun U hU ↦ (DerivedCategory.isGE_iff _ _).2
      fun i hi ↦ ?_⟩
  refine IsZero.of_iso ?_ (((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryHomologyIso
    i).app ω)
  by_cases hia : i < a
  · exact (Scheme.Modules.restrictFunctor U.ι).map_isZero (ha i hia)
  · refine Supported.isZero_restrictFunctor_obj_of_forall_isZero_stalk U _ fun y ↦ ?_
    have := hO i hi y.1 (Set.mem_iInter₂.1 (hU y.2) i ⟨not_lt.1 hia, hi⟩)
    have h1 : IsZero ((modulesStalkFunctor W y.1).obj (cohomologySheaf ω i)) :=
      ModuleCat.isZero_of_subsingleton _
    rw [ModuleCat.isZero_iff_subsingleton] at h1
    exact AddCommGrpCat.isZero_iff_subsingleton.2 h1

/-- Let `x` be a point of codimension at most one of a normal integral scheme with the dualizing
complex $\omega$, and `m` the degree of a rational section.  Over an affine neighbourhood of `x` the
complex $\omega$ has no cohomology below degree `m`, and $H^m(\omega)$ is free of rank one. -/
theorem RationalSection.exists_isAffineOpen_isGE_bijective_smul [IsNormal W] [IsIntegral W]
    [CompactSpace W] {ω : quasiCoherentDerivedCategory W}
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {x : W} (hx : coheight x ≤ 1)
    (η : genericPoints W) :
    ∃ U : W.Opens, IsAffineOpen U ∧ x ∈ U ∧ ((restrictU U).obj ω).obj.IsGE (s.degree η) ∧
      ∃ g : Γ(cohomologySheaf ω.obj (s.degree η), U),
        Function.Bijective fun b : Γ(W, U) ↦ b • g := by
  have hc (i : ℤ) : (cohomologySheaf ω.obj i).IsCoherent :=
    isCoherent_homology_of_isDualizingComplex hω i
  obtain ⟨m, hm⟩ := exists_degree hω η
  have hη (z : W) : W.componentGenericPoint z = η := Subtype.ext
    (((Set.ext_iff.1 (genericPoints_eq_singleton (α := W)) _).1 (Subtype.prop _)).trans
      ((Set.ext_iff.1 (genericPoints_eq_singleton (α := W)) _).1 η.2).symm)
  obtain rfl : s.degree η = m := by
    by_contra h
    have := (hm η.1 (Scheme.coheight_le_one_of_mem_genericPoints η.2) (hη _)).2 _ h
    exact s.ne_zero η (Subsingleton.elim _ _)
  obtain ⟨e, h0⟩ := hm x hx (hη x)
  obtain ⟨O, hxO, hO⟩ := exists_opens_forall_isGE ω.obj hc
    (isBoundedBelow_of_isDualizingComplex _ hω) fun i hi ↦ h0 i hi.ne
  obtain ⟨U, hU, hxU, hUO, h⟩ :=
    Scheme.Modules.exists_isAffineOpen_bijective_smul (cohomologySheaf ω.obj _) hxO e
  exact ⟨U, hU, hxU, hO U hUO, h⟩

/-- At a generic point a dualizing complex has cohomology only in the degree of a rational
section. -/
theorem RationalSection.subsingleton_stalk_of_ne_degree [IsNormal W]
    {ω : DerivedCategory W.Modules} (hω : IsDualizingComplex ω) (s : RationalSection ω)
    {η : genericPoints W} {m : ℤ} (hm : m ≠ s.degree η) :
    Subsingleton ((modulesStalkFunctor W η.1).obj (cohomologySheaf ω m)) := by
  obtain ⟨d, hd⟩ := exists_degree hω η
  have hd := (hd η.1 (Scheme.coheight_le_one_of_mem_genericPoints η.2)
    (Scheme.componentGenericPoint_coe η)).2
  rcases eq_or_ne (s.degree η) d with h | h
  · exact hd m (h ▸ hm)
  · have := hd _ h
    exact (s.ne_zero η (Subsingleton.elim _ _)).elim

end AlgebraicGeometry

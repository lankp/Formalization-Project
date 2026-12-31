/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/SheafConditionDisjointUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import Mathlib.CategoryTheory.Sites.Preserves
public import SchemeTheory.TopologiesOnSchemes.Fppf.FiniteCoproducts
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fpqc sheaf condition for one morphism of affine schemes

An algebraic space over $S$ preserves finite products. It is a sheaf for the fpqc topology if it
satisfies the sheaf condition for the surjective, flat and quasi-compact morphisms of affine
schemes.

## Main results

* `AlgebraicGeometry.BigFppfOver.exists_iso_sigma_of_isColimit_cofan`: finite coproducts of the big
  fppf category over $S$ are coproducts of schemes.
* `AlgebraicGeometry.IsAlgebraicSpace.preservesLimitsOfShape_discrete`: an algebraic space preserves
  finite products.
* `AlgebraicGeometry.IsAlgebraicSpace.isSheafFor_ofArrows_of_isSheafFor_singleton_cofanDesc`: the
  sheaf condition for a finite family follows from the one for the morphism from its coproduct.
* `AlgebraicGeometry.IsAlgebraicSpace.isSheaf_fpqc_of_isSheafFor_singleton_affine`: the fpqc sheaf
  condition follows from the one for single morphisms of affine schemes.

## References

* [Stacks Project, Tag 022H](https://stacks.math.columbia.edu/tag/022H)
* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace BigFppfOver

/-! ### Finite coproducts of the site -/

/-- The scheme of a finite coproduct in the big fppf category over $S$ is the coproduct of the
schemes, compatibly with the injections. -/
theorem exists_iso_sigma_of_isColimit_cofan {ι : Type v} [Finite ι]
    (W : ι → BigFppfOver B S hS) {c : Cofan W} (hc : IsColimit c) :
    ∃ e : (∐ fun i ↦ (toScheme B S hS).obj (W i)) ≅ (toScheme B S hS).obj c.pt,
      ∀ i, Sigma.ι (fun i ↦ (toScheme B S hS).obj (W i)) i ≫ e.hom =
        (toScheme B S hS).map (c.inj i) := by
  have hd : IsColimit (Cofan.mk ((toScheme B S hS).obj c.pt)
      (fun i ↦ (toScheme B S hS).map (c.inj i))) :=
    Cofan.isColimitMapCoconeEquiv (toScheme B S hS) W c (isColimitOfPreserves _ hc)
  refine ⟨(coproductIsCoproduct _).coconePointUniqueUpToIso hd, fun i ↦ ?_⟩
  exact (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hd ⟨i⟩

/-- The injections of a finite coproduct in the big fppf category over $S$ form an fppf covering
of schemes. -/
theorem ofArrows_cofan_inj_mem_fppfPrecoverage {ι : Type v} [Finite ι]
    (W : ι → BigFppfOver B S hS) {c : Cofan W} (hc : IsColimit c) :
    Presieve.ofArrows (fun i ↦ (toScheme B S hS).obj (W i))
        (fun i ↦ (toScheme B S hS).map (c.inj i)) ∈
      Scheme.fppfPrecoverage ((toScheme B S hS).obj c.pt) := by
  obtain ⟨e, he⟩ := exists_iso_sigma_of_isColimit_cofan W hc
  refine Scheme.zariskiPrecoverage_le_fppfPrecoverage _ ?_
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, z, hz⟩ : ∃ (i : ι) (z : (toScheme B S hS).obj (W i)),
        Sigma.ι (fun i ↦ (toScheme B S hS).obj (W i)) i z = e.inv x :=
      (sigmaOpenCover _).exists_eq (e.inv x)
    refine ⟨i, z, ?_⟩
    rw [← he i, Scheme.Hom.comp_apply, hz]
    exact Scheme.inv_hom_apply e x
  · rw [← he i]
    infer_instance

end BigFppfOver

namespace IsAlgebraicSpace

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Finite products -/

/-- An algebraic space satisfies the sheaf condition for a family of the site that is an fppf
covering of schemes. -/
private theorem isSheafFor_ofArrows_of_mem_fppfPrecoverage (hF : IsAlgebraicSpace B S hS F)
    {X : BigFppfOver B S hS} {ι : Type*} (Z : ι → BigFppfOver B S hS) (u : ∀ j, Z j ⟶ X)
    (h : Presieve.ofArrows (fun j ↦ (BigFppfOver.toScheme B S hS).obj (Z j))
        (fun j ↦ (BigFppfOver.toScheme B S hS).map (u j)) ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj X)) :
    Presieve.IsSheafFor F (Presieve.ofArrows Z u) :=
  (Presieve.isSheafFor_iff_generate _).mpr
    (((isSheaf_iff_isSheaf_of_type _ _).mp hF.isSheaf) _
      (BigFppfOver.sieve_generate_ofArrows_mem_topology Z u h))

/-- An algebraic space satisfies the sheaf condition for the empty covering of an initial object
of the site. -/
theorem isSheafFor_empty_of_isInitial (hF : IsAlgebraicSpace B S hS F)
    {I : BigFppfOver B S hS} (hI : IsInitial I) {ι : Type v} [IsEmpty ι]
    (Z : ι → BigFppfOver B S hS) (u : ∀ j, Z j ⟶ I) :
    Presieve.IsSheafFor F (Presieve.ofArrows Z u) := by
  have hIe : IsEmpty ((BigFppfOver.toScheme B S hS).obj I) :=
    isInitial_iff_isEmpty.mp ⟨hI.isInitialObj (BigFppfOver.toScheme B S hS) I⟩
  refine hF.isSheafFor_ofArrows_of_mem_fppfPrecoverage Z u ?_
  have hbot : Presieve.ofArrows (fun j ↦ (BigFppfOver.toScheme B S hS).obj (Z j))
      (fun j ↦ (BigFppfOver.toScheme B S hS).map (u j)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [Presieve.ofArrows_le_iff]
    intro j
    exact (IsEmpty.false j).elim
  rw [hbot]
  exact Scheme.bot_mem_precoverage _ _

/-- An algebraic space satisfies the sheaf condition for the injections of a finite coproduct of
the site. -/
theorem isSheafFor_ofArrows_cofan_inj (hF : IsAlgebraicSpace B S hS F) {ι : Type v} [Finite ι]
    (W : ι → BigFppfOver B S hS) {c : Cofan W} (hc : IsColimit c) :
    Presieve.IsSheafFor F (Presieve.ofArrows W c.inj) :=
  hF.isSheafFor_ofArrows_of_mem_fppfPrecoverage W c.inj
    (BigFppfOver.ofArrows_cofan_inj_mem_fppfPrecoverage W hc)

/-- An algebraic space over $S$ preserves finite products. -/
theorem preservesLimitsOfShape_discrete (hF : IsAlgebraicSpace B S hS F) (ι : Type v)
    [Finite ι] : PreservesLimitsOfShape (Discrete ι) F := by
  apply (config := { allowSynthFailures := true }) preservesLimitsOfShape_of_discrete
  intro Y
  set Z : ι → BigFppfOver B S hS := fun i ↦ unop (Y i) with hZ
  have hmono (i : ι) : Mono ((Cofan.mk (∐ Z) (Sigma.ι Z)).inj i) :=
    inferInstanceAs (Mono (Sigma.ι Z i))
  refine Presieve.preservesProduct_of_isSheafFor F
    (hF.isSheafFor_empty_of_isInitial initialIsInitial _ _) initialIsInitial
    (Cofan.mk (∐ Z) (Sigma.ι Z)) (coproductIsCoproduct Z) (fun i j ↦ ?_)
    (hF.isSheafFor_ofArrows_cofan_inj Z (coproductIsCoproduct Z))
  exact CoproductDisjoint.isPullback_of_isInitial (coproductIsCoproduct Z) initialIsInitial

/-! ### Reduction to one morphism -/

/-- An algebraic space over $S$ that satisfies the sheaf condition for $⨿_i W_i → Y$, with a
finite index set, satisfies it for the family of the $W_i → Y$. -/
theorem isSheafFor_ofArrows_of_isSheafFor_singleton_cofanDesc (hF : IsAlgebraicSpace B S hS F)
    {ι : Type v} [Finite ι] {Y : BigFppfOver B S hS} (W : ι → BigFppfOver B S hS)
    (w : ∀ i, W i ⟶ Y) {c : Cofan W} (hc : IsColimit c)
    (h : Presieve.IsSheafFor F (Presieve.singleton (Cofan.IsColimit.desc hc w))) :
    Presieve.IsSheafFor F (Presieve.ofArrows W w) := by
  have h₁ := hF.preservesLimitsOfShape_discrete ι
  have h₂ := hF.preservesLimitsOfShape_discrete (ι × ι)
  exact (Presieve.isSheafFor_sigmaDesc_iff w hc
    (FinitaryExtensive.isVanKampen_finiteCoproducts hc).isUniversal F).mp h

/-- An algebraic space over $S$ that satisfies the sheaf condition for every surjective, flat
and quasi-compact morphism of affine schemes of the site is a sheaf for the fpqc topology. -/
@[sga "3 IV 6.3.1" "(ii), special case"]
theorem isSheaf_fpqc_of_isSheafFor_singleton_affine (hF : IsAlgebraicSpace B S hS F)
    (h : ∀ ⦃Y T : BigFppfOver B S hS⦄ (f : T ⟶ Y),
      IsAffine ((BigFppfOver.toScheme B S hS).obj Y) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) →
      Surjective ((BigFppfOver.toScheme B S hS).map f) →
      Flat ((BigFppfOver.toScheme B S hS).map f) →
      QuasiCompact ((BigFppfOver.toScheme B S hS).map f) →
      Presieve.IsSheafFor F (Presieve.singleton f)) :
    Presheaf.IsSheaf
      ((Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck) F := by
  refine hF.isSheaf_fpqc_of_isSheafFor_affine_flat_finite fun {Y} m W w _ hWaff hwflat hmem ↦ ?_
  let G := BigFppfOver.toScheme B S hS
  have hc : IsColimit (Cofan.mk (∐ W) (Sigma.ι W)) := coproductIsCoproduct W
  obtain ⟨e, he⟩ := BigFppfOver.exists_iso_sigma_of_isColimit_cofan W hc
  let g := Cofan.IsColimit.desc hc w
  have hg : G.map g = e.inv ≫ Sigma.desc fun i ↦ G.map (w i) := by
    rw [Iso.eq_inv_comp]
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [← Category.assoc, he i, Sigma.ι_comp_desc, ← Functor.map_comp]
    exact congrArg G.map (Cofan.IsColimit.fac hc w i)
  have (i : Fin m) : IsAffine (G.obj (W i)) := hWaff i
  have (i : Fin m) : Flat (G.map (w i)) := hwflat i
  have : IsAffine (G.obj (Cofan.mk (∐ W) (Sigma.ι W)).pt) := IsAffine.of_isIso e.inv
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hmem
  have : Surjective (Sigma.desc fun i ↦ G.map (w i)) := ⟨fun y ↦ by
    obtain ⟨i, z, hz⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp hmem.2).1 y
    refine ⟨Sigma.ι (fun i ↦ G.obj (W i)) i z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact hz⟩
  have hsurj : Surjective (G.map g) := by
    rw [hg]
    infer_instance
  have hflat : Flat (G.map g) := by
    rw [hg]
    infer_instance
  have : IsAffine (G.obj Y) := ‹_›
  exact hF.isSheafFor_ofArrows_of_isSheafFor_singleton_cofanDesc W w hc
    (h g ‹_› ‹_› hsurj hflat inferInstance)

end IsAlgebraicSpace

end AlgebraicGeometry

end

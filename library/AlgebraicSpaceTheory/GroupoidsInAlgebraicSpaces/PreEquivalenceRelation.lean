/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/PreEquivalenceRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.SheafFromSubsheaves
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Sheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.ObjectProperty.Comma
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.KernelPair
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous

/-!
# Equality in the quotient by a pre-equivalence relation

Let `j : R ⟶ U ×_Z U` be a pre-equivalence relation.  Two sections of `U` have the same image in the
quotient sheaf `U/R` if and only if, on an fppf covering, they are the source and the target of a
section of `R`.  In other words, `R ⟶ U ×_{U/R} U` is locally surjective.

## Main results

* `AlgebraicGeometry.Space.toQuotientSheaf_app_eq_iff`
* `AlgebraicGeometry.Space.isLocallySurjective_pullbackLift_toQuotientSheaf`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 043C, 044I, 044J, 046O
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

private theorem fppf_hypercover_sieve_mem
    {site : BigFppfSite.{u}} {S : Scheme.{u}} (hS : site.Contains S)
    (T : BigFppfOver site S hS) (E : PreZeroHypercover.{u + 1} T)
    (hE : BigFppfOver.IsCovering site S hS ⟨T, E⟩) :
    Sieve.generate E.presieve₀ ∈ BigFppfOver.topology site S hS T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate]
  apply Precoverage.mem_toGrothendieck_iff.2
  let F := BigFppfOver.forget site S hS
  have hsat : site.precoverage.Saturate T.left (Sieve.generate (E.map F).presieve₀) :=
    Precoverage.Saturate.of _ _ ⟨E.map F, rfl, hE⟩
  rw [PreZeroHypercover.presieve₀_map] at hsat
  simpa only [← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve] using hsat

private theorem sieve_mem_topology_of_forall_f
    {site : BigFppfSite.{u}} {S : Scheme.{u}} (hS : site.Contains S)
    (T : BigFppfOver site S hS) (E : PreZeroHypercover.{u + 1} T)
    (hE : BigFppfOver.IsCovering site S hS ⟨T, E⟩) (W : Sieve T) (h : ∀ i, W (E.f i)) :
    W ∈ BigFppfOver.topology site S hS T := by
  refine (BigFppfOver.topology site S hS).superset_covering ?_
    (fppf_hypercover_sieve_mem hS T E hE)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact h

variable {site : BigFppfSite.{u}} {S : Scheme.{u}} {hS : site.Contains S}
  {Z : (BigFppfOver site S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

private theorem sectionRel_of_quotientPresheaf_eq (j : PreRelation R U)
    (hj : IsPreEquivalenceRelation j) (T : BigFppfOver site S hS) (x y : U.left.obj (op T))
    (hxy : (coequalizer.π j.target.left j.source.left).app (op T) x =
      (coequalizer.π j.target.left j.source.left).app (op T) y) :
    j.SectionRel T x y := by
  obtain ⟨e, he⟩ := exists_quotientPresheaf_obj_equiv j T
  have hj' := j.equivalence_sectionRel hj T
  exact hj'.eqvGen_iff.1 ((Quot.eqvGen_exact ((he x).symm.trans
    ((congrArg e hxy).trans (he y)))).mono
    fun a b ⟨r, ht, hs⟩ ↦ hj'.symm ⟨r, hs, ht⟩)

variable (j : PreRelation R U) (hj : IsPreEquivalenceRelation j)

include hj

/-- **Stacks 046O.** Two sections of `U` have the same image in the quotient sheaf if and only
if, on an fppf covering, they are the source and the target of a section of `R`. -/
@[stacks 046O "local characterization"]
theorem toQuotientSheaf_app_eq_iff (T : BigFppfOver site S hS)
    (a b : U.left.obj (op T)) :
    ((toQuotientSheaf j).app (op T) a = (toQuotientSheaf j).app (op T) b) ↔
      ∃ E : PreZeroHypercover.{u + 1} T,
        BigFppfOver.IsCovering site S hS ⟨T, E⟩ ∧
          ∀ i : E.I₀, ∃ r : R.left.obj (op (E.X i)),
            (U.left.map (E.f i).op a = j.source.left.app (op (E.X i)) r) ∧
              (U.left.map (E.f i).op b = j.target.left.app (op (E.X i)) r) := by
  constructor
  · intro hab
    let π := coequalizer.π j.target.left j.source.left
    let J := BigFppfOver.topology site S hS
    have : Presheaf.IsLocallyInjective J (toSheafify J (quotientPresheaf j)) :=
      inferInstance
    obtain ⟨E, hE, hEref⟩ := exists_overCovering_refining_sieve site S hS
      (Presheaf.equalizerSieve_mem J (toSheafify J (quotientPresheaf j)) (π.app (op T) a)
        (π.app (op T) b) hab)
    refine ⟨E, hE, fun i ↦ ?_⟩
    obtain ⟨r, hs, ht⟩ := sectionRel_of_quotientPresheaf_eq j hj (E.X i)
      (U.left.map (E.f i).op a) (U.left.map (E.f i).op b) (by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        exact hEref _ _ ⟨i⟩)
    exact ⟨r, hs.symm, ht.symm⟩
  · rintro ⟨E, hE, hrel⟩
    let q := toQuotientSheaf j
    have hW : Presheaf.equalizerSieve (F := (quotientSheaf j).obj) (X := op T)
        (q.app (op T) a) (q.app (op T) b) ∈ BigFppfOver.topology site S hS T := by
      refine sieve_mem_topology_of_forall_f hS T E hE _ fun i ↦ ?_
      obtain ⟨r, ha, hb⟩ := hrel i
      rw [Presheaf.equalizerSieve_apply, ← NatTrans.naturality_apply q (E.f i).op a,
        ← NatTrans.naturality_apply q (E.f i).op b, ha, hb]
      exact (congrArg (fun f ↦ f.app (op (E.X i)) r) (target_comp_toQuotientSheaf j)).symm
    exact (quotientSheaf j).property.isSeparated T _ hW _ _ fun Y f hf ↦ hf

/-- **Stacks 046O.** The map from `R` to the fibre square `U ×_{U/R} U` of the canonical map to the
quotient sheaf is locally surjective for the fppf topology. -/
@[stacks 046O "surjectivity of the relation map"]
theorem isLocallySurjective_pullbackLift_toQuotientSheaf :
    Presheaf.IsLocallySurjective (BigFppfOver.topology site S hS)
      (pullback.lift j.source.left j.target.left
        (target_comp_toQuotientSheaf j).symm) := by
  let q := toQuotientSheaf j
  let lift := pullback.lift j.source.left j.target.left (target_comp_toQuotientSheaf j).symm
  refine ⟨fun {T} x ↦ ?_⟩
  let a := (pullback.fst q q).app (op T) x
  let b := (pullback.snd q q).app (op T) x
  have hab : q.app (op T) a = q.app (op T) b := by
    simpa [a, b, q] using congrArg (fun f ↦ f.app (op T) x) (pullback.condition (f := q) (g := q))
  obtain ⟨E, hE, hrel⟩ := (toQuotientSheaf_app_eq_iff j hj T a b).1 hab
  refine sieve_mem_topology_of_forall_f hS T E hE _ fun i ↦ ?_
  obtain ⟨r, ha, hb⟩ := hrel i
  refine ⟨r, ?_⟩
  have hmor : yonedaEquiv.symm (lift.app (op (E.X i)) r) =
      yonedaEquiv.symm ((pullback q q).map (E.f i).op x) := by
    rw [← yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_map]
    apply pullback.hom_ext
    · simp only [Category.assoc, lift, pullback.lift_fst]
      simpa [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_left, a, q]
        using congrArg yonedaEquiv.symm ha.symm
    · simp only [Category.assoc, lift, pullback.lift_snd]
      simpa [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_left, b, q]
        using congrArg yonedaEquiv.symm hb.symm
  exact yonedaEquiv.symm.injective hmor

end AlgebraicGeometry.Space

end

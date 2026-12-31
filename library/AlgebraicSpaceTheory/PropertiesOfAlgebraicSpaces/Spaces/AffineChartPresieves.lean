/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartPresieves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.RestrictionToAlgebraicSpace
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.InheritedTopology.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Points of algebraic spaces lie locally on affine étale charts

Let `F` be an algebraic space and `a` a point of `F` with values in an object `V` of the big fppf
site. Locally on `V`, the point `a` comes from an affine étale chart of `F`.

## Main definitions

* `AlgebraicGeometry.Space.affineChartPresieve`: the affine objects over `V` on which `a` comes from
  an affine étale chart.

## Main results

* `AlgebraicGeometry.BigFppfOver.generate_affine_mem`: the affine members of a covering sieve
  generate a covering sieve.
* `AlgebraicGeometry.Space.generate_affineChartPresieve_mem`: the presieve above generates a
  covering sieve.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The arrows with affine source of a covering sieve generate a covering sieve. -/
theorem generate_affine_mem {V : BigFppfOver B S hS} {Q : Sieve V} (hQ : Q ∈ topology B S hS V) :
    Sieve.generate (fun V' (e : V' ⟶ V) ↦ Q e ∧ IsAffineOver B S hS V') ∈
      topology B S hS V := by
  choose I W π hW _ hcov _ using fun (Y : BigFppfOver B S hS) ↦
    exists_affine_open_cover' B S hS Y
  refine (topology B S hS).superset_covering ?_
    ((topology B S hS).bind_covering (R := fun Y _ _ ↦ Sieve.ofArrows (W Y) (π Y)) hQ
      (fun Y _ _ ↦ hcov Y))
  intro Z f hf
  obtain ⟨Y, g, h, hg, hh, hfac⟩ := hf
  obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hh
  refine ⟨_, k, π Y i ≫ h, ⟨Q.downward_closed hg _, hW Y i⟩, ?_⟩
  rw [← hfac, Category.assoc]

end AlgebraicGeometry.BigFppfOver

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The affine objects over `V` on which the point `a` comes from an affine étale chart of `F`. -/
def affineChartPresieve (F : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS}
    (a : F.1.obj (op V)) : Presieve V :=
  fun V' h ↦ IsAffineOver B S hS V' ∧ ∃ (W : SmallEtale B S hS F.1)
    (_ : IsAffineOver B S hS ((SmallEtale.toOver B S hS F.1).obj W))
    (g : V' ⟶ (SmallEtale.toOver B S hS F.1).obj W),
    F.1.map h.op a = F.1.map g.op (yonedaEquiv W.obj.hom)

/-- Let `Q` be a covering sieve such that, for each `f` in `Q`, the arrows `e` with affine source
whose composite with `f` lies in `P` generate a covering sieve. Then `P` generates a covering sieve.
-/
private theorem generate_mem_of_bind_affine {V : BigFppfOver B S hS} {Q : Sieve V}
    (hQ : Q ∈ BigFppfOver.topology B S hS V) (P : Presieve V)
    (h : ∀ ⦃Y⦄ ⦃f : Y ⟶ V⦄, Q f → Sieve.generate (fun V' (e : V' ⟶ Y) ↦
      IsAffineOver B S hS V' ∧ P (e ≫ f)) ∈ BigFppfOver.topology B S hS Y) :
    Sieve.generate P ∈ BigFppfOver.topology B S hS V := by
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    ((BigFppfOver.topology B S hS).bind_covering
      (R := fun Y f hf ↦ Sieve.generate (fun V' (e : V' ⟶ Y) ↦
        IsAffineOver B S hS V' ∧ P (e ≫ f))) hQ h)
  intro Z f hf
  obtain ⟨Y, g, h, _hg, hh, hfac⟩ := hf
  obtain ⟨Z', k, e, ⟨_, he⟩, hkfac⟩ := hh
  exact ⟨_, k, e ≫ h, he, by rw [← hfac, ← hkfac, Category.assoc]⟩

/-- The objects over `V` on which the point `a` comes from an étale chart of `F`. -/
private def chartSieve (F : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS}
    (a : F.1.obj (op V)) : Sieve V where
  arrows Y f := ∃ (A : SmallEtale B S hS F.1) (h : Y ⟶ (SmallEtale.toOver B S hS F.1).obj A),
    F.1.map f.op a = F.1.map h.op (yonedaEquiv A.obj.hom)
  downward_closed := by
    rintro Y Z f ⟨A, h, hf⟩ g
    exact ⟨A, g ≫ h, (Functor.map_comp_apply F.1 f.op g.op a).trans
      ((congrArg _ hf).trans (Functor.map_comp_apply F.1 h.op g.op _).symm)⟩

/-- The objects over `V` on which the point `a` comes from an étale chart of `F` contain a covering
sieve. -/
private theorem exists_chart_mem_topology (F : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS}
    (a : F.1.obj (op V)) :
    chartSieve B S hS F a ∈ BigFppfOver.topology B S hS V := by
  let 𝒰 := (Stack.fibredCategory B S hS F.1).val
  have h𝒰 : 𝒰.p.IsFiberedInGroupoids := (Stack.fibredCategory B S hS F.1).property
  let y : 𝒰.obj := ⟨V, Discrete.mk a⟩
  have hcov := restrictionFunctor_coversTop B S hS F.1 𝒰.p F.2 h𝒰
    (DCAG.RepresentableFibered.EquivalenceOver.refl _) y
  have hpush := (Functor.mem_inheritedTopology_iff_functorPushforward 𝒰.p
    (BigFppfOver.baseOverTopology B S hS .etale) h𝒰 _).1 hcov
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (BigFppfOver.baseOverTopology_le_fppf B S hS .etale _ hpush)
  rintro Y _ ⟨Z, g, h, ⟨A, ⟨b⟩⟩, rfl⟩
  have hga : Z.fiber.as = F.1.map g.base.op a := Discrete.eq_of_hom g.fiber
  have hba : Z.fiber.as = F.1.map b.base.op (yonedaEquiv A.obj.hom) := Discrete.eq_of_hom b.fiber
  refine ⟨A, h ≫ b.base, ?_⟩
  exact (Functor.map_comp_apply F.1 g.base.op h.op a).trans
    ((congrArg _ (hga.symm.trans hba)).trans
      (Functor.map_comp_apply F.1 b.base.op h.op (yonedaEquiv A.obj.hom)).symm)

/-- The affine objects on which a point of an algebraic space comes from an affine étale chart
generate a covering sieve. -/
theorem generate_affineChartPresieve_mem (F : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS}
    (a : F.1.obj (op V)) :
    Sieve.generate (affineChartPresieve B S hS F a) ∈ BigFppfOver.topology B S hS V := by
  refine generate_mem_of_bind_affine B S hS (exists_chart_mem_topology B S hS F a) _ ?_
  rintro Y f ⟨A, h, hfa⟩
  obtain ⟨J, W, π, hW, hπ, hcovA, -⟩ := BigFppfOver.exists_affine_open_cover' B S hS
    ((SmallEtale.toOver B S hS F.1).obj A)
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (BigFppfOver.generate_affine_mem B S hS
      ((BigFppfOver.topology B S hS).pullback_stable h
        (show Sieve.ofArrows W π ∈ _ from hcovA)))
  rintro V'' e ⟨V₃, e₁, e₂, ⟨he₂, hV₃⟩, rfl⟩
  obtain ⟨j, k, hk⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 he₂
  have hj : IsEtaleChart B S hS F.1 (CostructuredArrow.mk (yoneda.map (π j) ≫ A.obj.hom)) :=
    have := hπ j
    etale_comp_of_scheme B S hS (π j) A.obj.hom inferInstance A.property
  refine ⟨V₃, e₁, e₂, ⟨hV₃, hV₃, ⟨_, hj⟩, hW j, k, ?_⟩, rfl⟩
  change F.1.map (e₂ ≫ f).op a = F.1.map k.op (yonedaEquiv (yoneda.map (π j) ≫ A.obj.hom))
  rw [← yonedaEquiv_naturality]
  refine (Functor.map_comp_apply F.1 f.op e₂.op a).trans ((congrArg _ hfa).trans ?_)
  refine (Functor.map_comp_apply F.1 h.op e₂.op _).symm.trans ?_
  refine Eq.trans ?_ (Functor.map_comp_apply F.1 (π j).op k.op _)
  exact congrArg (fun m ↦ F.1.map (Quiver.Hom.op m) (yonedaEquiv A.obj.hom)) hk

end AlgebraicGeometry.Space

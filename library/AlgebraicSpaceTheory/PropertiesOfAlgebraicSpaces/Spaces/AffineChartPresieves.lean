/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartPresieves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.RestrictionToAlgebraicSpace
public import SchemeTheory.TopologiesOnSchemes.Stacks.Sheaves.AffineSiteEquivalence

/-!
# Points of algebraic spaces factor locally through affine étale charts

Let `F` be an algebraic space over a scheme `S` of a big fppf site and let `a` be a point of `F`
with values in an object `V` of the big fppf site.  Locally on `V` for the fppf topology, the
point `a` is the restriction of the tautological point of an *affine* étale chart of `F`, along a
morphism from an *affine* object.

For a pair of morphisms `s, t : R ⟶ U` of algebraic spaces and two étale charts `W₁, W₂` of `U`, a
point `r` of `R` whose images under `s` and `t` factor through `W₁` and `W₂` locally factors
through an affine étale chart `V` of `R` which is the source of commutative squares of charts over
`s` to `W₁` and over `t` to `W₂`.

## Main definitions

* `AlgebraicGeometry.Space.affineChartPresieve`: the affine objects over which a point factors
  through an affine étale chart.

## Main results

* `AlgebraicGeometry.BigFppfOver.generate_affine_mem`: the affine members of a covering sieve of
  the big fppf site generate a covering sieve.
* `AlgebraicGeometry.Space.generate_affineChartPresieve_mem` and
  `AlgebraicGeometry.Space.generate_twoChartPresieve_mem`: both presieves generate covering
  sieves for the fppf topology.

## References

* [Stacks Project, Tag 073M](https://stacks.math.columbia.edu/tag/073M)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The arrows with affine source of a covering sieve of the big fppf site generate a covering
sieve. -/
theorem generate_affine_mem {V : BigFppfOver B S hS} {Q : Sieve V} (hQ : Q ∈ topology B S hS V) :
    Sieve.generate (fun V' (e : V' ⟶ V) => Q e ∧ IsAffineOver B S hS V') ∈
      topology B S hS V := by
  choose I W π hW _ hcov _ using fun (Y : BigFppfOver B S hS) =>
    exists_affine_open_cover' B S hS Y
  refine (topology B S hS).superset_covering ?_
    ((topology B S hS).bind_covering (R := fun Y _ _ => Sieve.ofArrows (W Y) (π Y)) hQ
      (fun Y _ _ => hcov Y))
  intro Z f hf
  obtain ⟨Y, g, h, hg, hh, hfac⟩ := hf
  obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hh
  refine ⟨_, k, π Y i ≫ h, ⟨Q.downward_closed hg _, hW Y i⟩, ?_⟩
  rw [← hfac, Category.assoc]

end AlgebraicGeometry.BigFppfOver

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presieve of affine objects over which a point of an algebraic space factors through an
affine étale chart. -/
def affineChartPresieve (F : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS}
    (a : F.1.obj (op V)) : Presieve V :=
  fun V' h => IsAffineOver B S hS V' ∧ ∃ (W : SmallEtale B S hS F.1)
    (_ : IsAffineOver B S hS ((SmallEtale.toOver B S hS F.1).obj W))
    (g : V' ⟶ (SmallEtale.toOver B S hS F.1).obj W),
    F.1.map h.op a = F.1.map g.op (yonedaEquiv W.obj.hom)

/-- If a covering sieve `Q` is such that, for each `f ∈ Q`, the affine arrows into the source of
`f` whose composite with `f` lies in `P` generate a covering sieve, then `P` generates a covering
sieve. -/
private theorem generate_mem_of_bind_affine {V : BigFppfOver B S hS} {Q : Sieve V}
    (hQ : Q ∈ BigFppfOver.topology B S hS V) (P : Presieve V)
    (h : ∀ ⦃Y⦄ ⦃f : Y ⟶ V⦄, Q f → Sieve.generate (fun V' (e : V' ⟶ Y) =>
      IsAffineOver B S hS V' ∧ P (e ≫ f)) ∈ BigFppfOver.topology B S hS Y) :
    Sieve.generate P ∈ BigFppfOver.topology B S hS V := by
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    ((BigFppfOver.topology B S hS).bind_covering
      (R := fun Y f hf => Sieve.generate (fun V' (e : V' ⟶ Y) =>
        IsAffineOver B S hS V' ∧ P (e ≫ f))) hQ h)
  intro Z f hf
  obtain ⟨Y, g, h, _hg, hh, hfac⟩ := hf
  obtain ⟨Z', k, e, ⟨_, he⟩, hkfac⟩ := hh
  exact ⟨_, k, e ≫ h, he, by rw [← hfac, ← hkfac, Category.assoc]⟩

/-- A point of an algebraic space factors fppf locally through affine étale charts: the affine
objects over which the point factors through an affine étale chart generate a covering sieve. -/
theorem generate_affineChartPresieve_mem (F : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS}
    (a : F.1.obj (op V)) :
    Sieve.generate (affineChartPresieve B S hS F a) ∈ BigFppfOver.topology B S hS V := by
  let 𝒰 := (Stack.fibredCategory B S hS F.1).val
  have h𝒰 : 𝒰.p.IsFiberedInGroupoids := (Stack.fibredCategory B S hS F.1).property
  let y : 𝒰.obj := ⟨V, Discrete.mk a⟩
  have hcov := restrictionFunctor_coversTop B S hS F.1 𝒰.p F.2 h𝒰
    (DCAG.RepresentableFibered.EquivalenceOver.refl _) y
  have hpush := (Functor.mem_inheritedTopology_iff_functorPushforward 𝒰.p
    (BigFppfOver.baseOverTopology B S hS .etale) h𝒰 _).1 hcov
  have hpush' := BigFppfOver.baseOverTopology_le_fppf B S hS .etale _ hpush
  refine generate_mem_of_bind_affine B S hS hpush' _ ?_
  intro Y f hf
  obtain ⟨Z, g, h, ⟨A, ⟨b⟩⟩, rfl⟩ := hf
  have hga : Z.fiber.as = F.1.map g.base.op a := Discrete.eq_of_hom g.fiber
  have hba : Z.fiber.as = F.1.map b.base.op (yonedaEquiv A.obj.hom) := Discrete.eq_of_hom b.fiber
  obtain ⟨J, W, π, hW, hπ, hcovA, -⟩ := BigFppfOver.exists_affine_open_cover' B S hS
    ((SmallEtale.toOver B S hS F.1).obj A)
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (BigFppfOver.generate_affine_mem B S hS
      ((BigFppfOver.topology B S hS).pullback_stable (h ≫ b.base)
        (show Sieve.ofArrows W π ∈ _ from hcovA)))
  rintro V'' e ⟨V₃, e₁, e₂, ⟨he₂, hV₃⟩, rfl⟩
  obtain ⟨j, k, hk⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 he₂
  refine ⟨V₃, e₁, e₂, ⟨hV₃, ?_⟩, rfl⟩
  have hj : IsEtaleChart B S hS F.1 (CostructuredArrow.mk (yoneda.map (π j) ≫ A.obj.hom)) := by
    have := hπ j
    exact etale_comp_of_scheme B S hS (π j) A.obj.hom inferInstance A.property
  refine ⟨hV₃, ⟨_, hj⟩, hW j, k, ?_⟩
  have key : F.1.map (h ≫ g.base).op a = F.1.map (h ≫ b.base).op (yonedaEquiv A.obj.hom) := by
    have e1 := Functor.map_comp_apply F.1 g.base.op h.op a
    have e2 := Functor.map_comp_apply F.1 b.base.op h.op (yonedaEquiv A.obj.hom)
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg _ (hga.symm.trans hba)
  change F.1.map (e₂ ≫ h ≫ g.base).op a =
    F.1.map k.op (yonedaEquiv (yoneda.map (π j) ≫ A.obj.hom))
  rw [← yonedaEquiv_naturality]
  refine (Functor.map_comp_apply F.1 (h ≫ g.base).op e₂.op a).trans ?_
  rw [key]
  refine (Functor.map_comp_apply F.1 (h ≫ b.base).op e₂.op _).symm.trans ?_
  refine Eq.trans ?_ (Functor.map_comp_apply F.1 (π j).op k.op _)
  change F.1.map (e₂ ≫ h ≫ b.base).op _ = F.1.map (k ≫ π j).op _
  rw [hk]; rfl

end AlgebraicGeometry.Space

end

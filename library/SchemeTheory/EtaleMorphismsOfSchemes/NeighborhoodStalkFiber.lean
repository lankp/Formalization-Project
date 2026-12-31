/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/NeighborhoodStalkFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# The point over `x` in the base change to the local ring of an étale neighbourhood

Let `f : X ⟶ S` be a morphism of schemes, `x` a point of `X` and `U` an elementary étale
neighbourhood of `(S, f x)` with distinguished point `u`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.eq_of_specializes`: let `f` be locally quasi-finite; if `x₁`
  specializes to `x₂` and `f x₁ = f x₂`, then `x₁ = x₂`.
* `AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks`: a morphism that is
  surjective on stalks induces isomorphisms of residue fields.
* `AlgebraicGeometry.Scheme.eq_of_fromSpecStalk_eq`: let `g : U ⟶ S` be étale and `p` a point of
  `U`; the only point of `Spec 𝒪_{U, p}` over `g p` is the one over `p`.
* `AlgebraicGeometry.EtaleNeighborhood.exists_fromSpecStalk_eq_point`: the scheme `Spec 𝒪_{U, u}`
  has a point over the distinguished point `u` of an étale neighbourhood `U`.
* `AlgebraicGeometry.EtaleNeighborhood.exists_preimage_fst_eq_singleton`: for an elementary étale
  neighbourhood `U` of `(S, f x)` the fibre of `X ×_S Spec 𝒪_{U, u} ⟶ X` over `x` is a singleton.
* `AlgebraicGeometry.EtaleNeighborhood.preimage_fst_eq_singleton_of_apply_eq`: for an elementary
  étale neighbourhood `U` of `(S, f x)`, a point of `X ×_S Spec 𝒪_{U, u}` over `x` is the only one.

## References

* [Stacks Project, Tag 02LE](https://stacks.math.columbia.edu/tag/02LE)
* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

-- Makes `Unramified`, and the properties it implies, available from `Etale` by instance search.
attribute [instance] unramified_of_etale

/-- Let `f` be locally quasi-finite. If `x₁` specializes to `x₂` and `f x₁ = f x₂`, then
`x₁ = x₂`. -/
theorem Scheme.Hom.eq_of_specializes {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    {x₁ x₂ : X} (h : x₁ ⤳ x₂) (he : f x₁ = f x₂) : x₁ = x₂ :=
  (f.isDiscrete_preimage_singleton (f x₂)).eq_of_specializes h he rfl

/-- A morphism that is surjective on stalks induces isomorphisms of residue fields. -/
theorem Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y)
    [SurjectiveOnStalks f] (x : X) : IsIso (f.residueFieldMap x) := by
  have hsurj : Function.Surjective (f.residueFieldMap x).hom := by
    have h : Function.Surjective ((f.residueFieldMap x).hom ∘ (Y.residue (f x)).hom) := by
      rw [← RingHom.coe_comp, ← CommRingCat.hom_comp, Scheme.residue_residueFieldMap,
        CommRingCat.hom_comp, RingHom.coe_comp]
      exact (X.residue_surjective x).comp (f.stalkMap_surjective x)
    exact Function.Surjective.of_comp h
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(f.residueFieldMap x).hom.injective, hsurj⟩

/-- Let `g : U ⟶ S` be étale and `p` a point of `U`. The only point of `Spec 𝒪_{U, p}` over `g p` is
the one over `p`. -/
theorem Scheme.eq_of_fromSpecStalk_eq {U S : Scheme.{u}} (g : U ⟶ S) [Etale g] (p : U)
    {y z : ↥(Spec (U.presheaf.stalk p))} (hz : U.fromSpecStalk p z = p)
    (h : g (U.fromSpecStalk p y) = g p) : y = z := by
  have hspec : U.fromSpecStalk p y ⤳ p := by
    simpa [Scheme.range_fromSpecStalk] using Set.mem_range_self (f := U.fromSpecStalk p) y
  exact (U.fromSpecStalk p).isEmbedding.injective
    ((g.eq_of_specializes hspec h).trans hz.symm)

namespace EtaleNeighborhood

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- The scheme `Spec 𝒪_{U, u}` has a point over the distinguished point `u` of an étale
neighbourhood `U`. -/
theorem exists_fromSpecStalk_eq_point (U : EtaleNeighborhood S (f x)) :
    ∃ y : ↥(Spec (U.scheme.presheaf.stalk U.point)),
      U.scheme.fromSpecStalk U.point y = U.point :=
  ⟨closedPoint (U.scheme.presheaf.stalk U.point), Scheme.fromSpecStalk_closedPoint⟩

variable {U : EtaleNeighborhood S (f x)} {y : ↥(Spec (U.scheme.presheaf.stalk U.point))}
  (hy : U.scheme.fromSpecStalk U.point y = U.point)

include hy

/-- The point of `Spec 𝒪_{U, u}` lying over the distinguished point of `U` maps to `f x`. -/
private theorem fromSpecStalk_toBase_apply :
    (U.scheme.fromSpecStalk U.point ≫ U.toBase) y = f x := by
  rw [Scheme.Hom.comp_apply, hy, U.map_point]

/-- The point of `Spec 𝒪_{U, u}` over `u` is the only one over `f x`. -/
private theorem eq_of_fromSpecStalk_toBase_eq
    {z : ↥(Spec (U.scheme.presheaf.stalk U.point))}
    (h : (U.scheme.fromSpecStalk U.point ≫ U.toBase) z = f x) : z = y :=
  Scheme.eq_of_fromSpecStalk_eq U.toBase U.point hy (by rwa [U.map_point])

/-- For an elementary neighbourhood, `Spec 𝒪_{U, u} ⟶ S` induces an isomorphism of residue fields at
the point lying over the distinguished point of `U`. -/
private theorem isIso_fromSpecStalk_toBase_residueFieldMap (hU : U.IsElementary) :
    IsIso ((U.scheme.fromSpecStalk U.point ≫ U.toBase).residueFieldMap y) := by
  have h1 : IsIso (U.toBase.residueFieldMap (U.scheme.fromSpecStalk U.point y)) :=
    (U.toBase.isIso_residueFieldMap_congr hy).mpr ((isElementary_iff U).mp hU)
  have h2 := (U.scheme.fromSpecStalk U.point).isIso_residueFieldMap_of_surjectiveOnStalks y
  rw [Scheme.residueFieldMap_comp]
  exact IsIso.comp_isIso' h1 h2

open Scheme.Pullback in
/-- If `U` is an elementary étale neighbourhood of `(S, f x)`, then `X ×_S Spec 𝒪_{U, u}` has
exactly one point lying over `x`. -/
private theorem preimage_fst_eq_singleton_aux (hU : U.IsElementary) :
    ∃ v : ↑(pullback f (U.scheme.fromSpecStalk U.point ≫ U.toBase)),
      pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) ⁻¹' {x} = {v} := by
  let T : Triplet f (U.scheme.fromSpecStalk U.point ≫ U.toBase) :=
    ⟨x, y, f x, rfl, fromSpecStalk_toBase_apply f x hy⟩
  have hiso : IsIso ((S.residueFieldCongr T.hy).inv ≫
      (U.scheme.fromSpecStalk U.point ≫ U.toBase).residueFieldMap T.y) := by
    have := isIso_fromSpecStalk_toBase_residueFieldMap f x hy hU
    infer_instance
  have htl : IsIso T.tensorInl :=
    (IsPushout.of_hasPushout ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
      ((S.residueFieldCongr T.hy).inv ≫
        (U.scheme.fromSpecStalk U.point ≫ U.toBase).residueFieldMap T.y)).isIso_inl_of_isIso
  have hsub : Subsingleton ↑(Spec T.tensor) :=
    (PrimeSpectrum.comap_injective_of_surjective T.tensorInl.hom
      (ConcreteCategory.bijective_of_isIso T.tensorInl).2).subsingleton
  have hofPoint : ∀ t : ↑(pullback f (U.scheme.fromSpecStalk U.point ≫ U.toBase)),
      pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) t = x →
      Triplet.ofPoint t = T := by
    intro t ht
    refine Triplet.ext ht (eq_of_fromSpecStalk_toBase_eq f x hy ?_)
    have hcond : f (pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) t) =
        (U.scheme.fromSpecStalk U.point ≫ U.toBase)
          (pullback.snd f (U.scheme.fromSpecStalk U.point ≫ U.toBase) t) :=
      congr($(pullback.condition
        (f := f) (g := U.scheme.fromSpecStalk U.point ≫ U.toBase)) t)
    rw [Triplet.ofPoint_y, ← hcond, ht]
  obtain ⟨t, ht, -⟩ := T.exists_preimage
  refine ⟨t, Set.eq_singleton_iff_unique_mem.mpr ⟨ht, fun t' ht' ↦ ?_⟩⟩
  have hsub2 : Subsingleton ↑(Spec (Triplet.ofPoint t).tensor) := by rwa [hofPoint t ht]
  have hsub3 : Subsingleton ↑(Spec (carrierEquiv t).fst.tensor) := hsub2
  exact carrierEquiv.injective (carrierEquiv_eq_iff.mpr
    ⟨(hofPoint t' ht').trans (hofPoint t ht).symm, Subsingleton.elim _ _⟩)

omit hy

variable (U)

/-- For an elementary étale neighbourhood `U` of `(S, f x)` the fibre of `X ×_S Spec 𝒪_{U, u} ⟶ X`
over `x` is a singleton. -/
theorem exists_preimage_fst_eq_singleton (hU : U.IsElementary) :
    ∃ v : ↑(pullback f (U.scheme.fromSpecStalk U.point ≫ U.toBase)),
      pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) ⁻¹' {x} = {v} := by
  obtain ⟨y, hy⟩ := exists_fromSpecStalk_eq_point f x U
  exact preimage_fst_eq_singleton_aux f x hy hU

/-- For an elementary étale neighbourhood `U` of `(S, f x)`, a point of `X ×_S Spec 𝒪_{U, u}` over
`x` is the only one. -/
theorem preimage_fst_eq_singleton_of_apply_eq (hU : U.IsElementary)
    {v : ↑(pullback f (U.scheme.fromSpecStalk U.point ≫ U.toBase))}
    (hv : pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) v = x) :
    pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) ⁻¹' {x} = {v} := by
  obtain ⟨w, hw⟩ := exists_preimage_fst_eq_singleton f x U hU
  have hmem : v ∈ pullback.fst f (U.scheme.fromSpecStalk U.point ≫ U.toBase) ⁻¹' {x} := hv
  rw [hw, Set.mem_singleton_iff] at hmem
  rw [hw, hmem]

end EtaleNeighborhood

end AlgebraicGeometry

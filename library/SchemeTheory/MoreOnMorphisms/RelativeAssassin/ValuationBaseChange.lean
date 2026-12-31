/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/ValuationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Schemes.Valuative.Specialization

/-!
# Base change to a valuation ring through a component of a fibre

Let `f : X ⟶ S` be a morphism, `y` a point of `X`, and `Y` the reduced closed subscheme on the
closure of `y`.

## Main results

* `DCAG.RelativeAssassin.exists_valuation_base_change_generic_component`: for a generic point of a
  component of the fibre of `Y` over `s`, there is a base change to a valuation ring with the
  generic point over `f y` and the closed point over `s` in which these data come from the generic
  and the closed fibre.

## References

* [Stacks Project, Tag 0GSH](0GSH)
* [EGA IV, Proposition 12.1.1.5]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

universe u

namespace DCAG.RelativeAssassin

/-- A point of a quasi-sober space is a specialization of the generic point of a component. -/
private lemma exists_generic_point_of_component_specializing
    {T : Type*} [TopologicalSpace T] [QuasiSober T] (z : T) :
    ∃ η : T, closure ({η} : Set T) ∈ irreducibleComponents T ∧ η ⤳ z := by
  have hC := irreducibleComponent_mem_irreducibleComponents z
  have hCirr : IsIrreducible (irreducibleComponent z) := isIrreducible_irreducibleComponent
  have hCclosed := isClosed_of_mem_irreducibleComponents _ hC
  refine ⟨hCirr.genericPoint, ?_, ?_⟩
  · rwa [hCirr.closure_genericPoint hCclosed]
  · exact (hCirr.isGenericPoint_genericPoint hCclosed).specializes mem_irreducibleComponent

/-- The only generalization of the generic point of a component of a `T₀` space is the point itself.
-/
private lemma eq_of_component_generic_point_generalization
    {T : Type*} [TopologicalSpace T] [T0Space T] {x z : T}
    (hx : closure ({x} : Set T) ∈ irreducibleComponents T) (hzx : z ⤳ x) : z = x :=
  T0Space.t0 (hzx.antisymm (specializes_iff_closure_subset.mpr
    (hx.2 isIrreducible_singleton.closure (specializes_iff_closure_subset.mp hzx))))

/-- The reduced closed subscheme on the closure of a point is integral. -/
theorem isIntegral_subscheme_vanishingIdeal_closure {X : Scheme.{u}} (y : X) :
    IsIntegral
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))).subscheme := by
  have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal (Closeds.closure ({y} : Set X))
  have := Scheme.IdealSheafData.irreducibleSpace_subscheme X
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))) (by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact isIrreducible_singleton.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- If `a ≫ b = c`, then `b (a z) = c z`. -/
private lemma apply_comp_eq {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) (z : X) : b (a z) = c z := by
  rw [← h, Scheme.Hom.comp_apply]

/-- The points of a closed subscheme are in its support. -/
private lemma subschemeι_mem_support {X : Scheme.{u}} (Y : X.IdealSheafData) (z : Y.subscheme) :
    Y.subschemeι z ∈ (Y.support : Set X) := by
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨z, rfl⟩

/-- A point of `X` over `s` is a specialization of the generic point of a component of the fibre
over `s`. -/
lemma exists_fiber_component_generic_specializes {X S : Scheme.{u}} (w : X ⟶ S) {s : S}
    (t : X) (ht : w t = s) :
    ∃ η : w.fiber s, closure ({η} : Set (w.fiber s)) ∈ irreducibleComponents (w.fiber s) ∧
      w.fiberι s η ⤳ t := by
  obtain ⟨η, hη, hspec⟩ :=
    exists_generic_point_of_component_specializing ((w.fiberHomeo s).symm ⟨t, ht⟩)
  exact ⟨η, hη, by simpa only [w.fiberι_fiberHomeo_symm] using hspec.map (w.fiberι s).continuous⟩

/-- Let `m : W ⟶ V` lie over `g : S' ⟶ S`, and let `m` map a point over `s'` to a generic point `ξ`
of a component of the fibre of `V` over `g s'`.  Then `m` maps some generic point of a component of
the fibre of `W` over `s'` to `ξ`. -/
lemma exists_fiber_component_generic_map_eq {W V S' S : Scheme.{u}} {m : W ⟶ V} {v : W ⟶ S'}
    {h : V ⟶ S} {g : S' ⟶ S} (hcomm : m ≫ h = v ≫ g) {s' : S'} {s : S} (hs : g s' = s)
    {ξ : h.fiber s} (hξ : closure ({ξ} : Set (h.fiber s)) ∈ irreducibleComponents (h.fiber s))
    {t : W} (ht : v t = s') (htξ : m t = h.fiberι s ξ) :
    ∃ ζ : v.fiber s', closure ({ζ} : Set (v.fiber s')) ∈ irreducibleComponents (v.fiber s') ∧
      m (v.fiberι s' ζ) = h.fiberι s ξ := by
  obtain ⟨ζ, hζ, hspec⟩ := exists_fiber_component_generic_specializes v t ht
  refine ⟨ζ, hζ, ?_⟩
  have hbase : h (m (v.fiberι s' ζ)) = s := by
    simpa only [Scheme.Hom.comp_apply, Scheme.Hom.apply_fiberι, hs] using
      apply_comp_eq hcomm (v.fiberι s' ζ)
  have hζ' : h.fiberι s ((h.fiberHomeo s).symm ⟨m (v.fiberι s' ζ), hbase⟩) =
      m (v.fiberι s' ζ) := h.fiberι_fiberHomeo_symm s _
  have heq : (h.fiberHomeo s).symm ⟨m (v.fiberι s' ζ), hbase⟩ = ξ := by
    refine eq_of_component_generic_point_generalization hξ
      ((h.fiberι s).isEmbedding.isInducing.specializes_iff.mp ?_)
    rw [hζ', ← htξ]
    exact hspec.map m.continuous
  rw [← hζ', heq]

/-- Let `x'` over `s'` be a point of the inverse image of a closed subscheme `Y`.  Then `x'` is a
specialization of the generic point of a component of the fibre over `s'` of this inverse image. -/
lemma exists_fiber_component_generic_comap {X X' S' : Scheme.{u}} (Y : X.IdealSheafData)
    (p : X' ⟶ X) (q : X' ⟶ S') {x' : X'} (hx' : p x' ∈ (Y.support : Set X)) {s' : S'}
    (hs' : q x' = s') :
    ∃ η : ((Y.comap p).subschemeι ≫ q).fiber s',
      closure ({η} : Set (((Y.comap p).subschemeι ≫ q).fiber s')) ∈
        irreducibleComponents (((Y.comap p).subschemeι ≫ q).fiber s') ∧
      p ((Y.comap p).subschemeι (((Y.comap p).subschemeι ≫ q).fiberι s' η)) ∈
        (Y.support : Set X) ∧
      (Y.comap p).subschemeι (((Y.comap p).subschemeι ≫ q).fiberι s' η) ⤳ x' := by
  have hmem : ∀ w, p ((Y.comap p).subschemeι w) ∈ (Y.support : Set X) := fun w ↦ by
    have h := subschemeι_mem_support (Y.comap p) w
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage] at h
    exact h
  obtain ⟨t, ht⟩ : x' ∈ Set.range (Y.comap p).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage]
    exact hx'
  obtain ⟨η, hη, hspec⟩ := exists_fiber_component_generic_specializes
    ((Y.comap p).subschemeι ≫ q) t (by rw [Scheme.Hom.comp_apply, ht, hs'])
  refine ⟨η, hη, hmem _, ?_⟩
  rw [← ht]
  exact hspec.map (Y.comap p).subschemeι.continuous

/-- Let `p, q` form a square over `f, g`, and let `y' ⤳ x'` in `X'`.  Let `x'` lie over `s'` and map
to a generic point `ξ` of a component of the fibre of `Y` over `g s'`, and let `p` map the closure
of `y'` into `Y`.  Then the fibre over `s'` of the closure of `y'` has a generic point of a
component that maps to `ξ`. -/
lemma exists_fiber_component_closure_map_eq {X S X' S' : Scheme.{u}} {f : X ⟶ S}
    {Y : X.IdealSheafData} {s : S} {ξ : (Y.subschemeι ≫ f).fiber s}
    (hξ : closure ({ξ} : Set ((Y.subschemeι ≫ f).fiber s)) ∈
      irreducibleComponents ((Y.subschemeι ≫ f).fiber s))
    {p : X' ⟶ X} {q : X' ⟶ S'} {g : S' ⟶ S} (hpq : p ≫ f = q ≫ g) {s' : S'} (hs : g s' = s)
    {y' x' : X'} (hy'x' : y' ⤳ x') (hx' : q x' = s')
    (hpx' : p x' = Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ))
    (hY' : closure ({y'} : Set X') ⊆ p ⁻¹' (Y.support : Set X)) :
    let Y' : X'.IdealSheafData :=
      Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y'} : Set X'))
    ∃ ξ' : (Y'.subschemeι ≫ q).fiber s',
      closure ({ξ'} : Set ((Y'.subschemeι ≫ q).fiber s')) ∈
        irreducibleComponents ((Y'.subschemeι ≫ q).fiber s') ∧
      p (Y'.subschemeι ((Y'.subschemeι ≫ q).fiberι s' ξ')) =
        Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ) := by
  intro Y'
  obtain ⟨m, hm⟩ :=
    (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support Y
      (Y'.subschemeι ≫ p)).mpr (by
        rintro _ ⟨z, rfl⟩
        have hz := subschemeι_mem_support Y' z
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hz
        exact hY' hz)
  have hmx : ∀ w, Y.subschemeι (m w) = p (Y'.subschemeι w) := apply_comp_eq hm
  obtain ⟨t, ht⟩ : x' ∈ Set.range Y'.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.mp hy'x'
  have hcomm : m ≫ (Y.subschemeι ≫ f) = (Y'.subschemeι ≫ q) ≫ g := by
    simp only [Category.assoc]
    rw [reassoc_of% hm, hpq]
  obtain ⟨ζ, hζcomp, hζ⟩ := exists_fiber_component_generic_map_eq hcomm hs hξ (t := t)
    (by rw [Scheme.Hom.comp_apply, ht, hx'])
    (Y.subschemeι.isEmbedding.injective (by rw [hmx, ht, hpx']))
  exact ⟨ζ, hζcomp, by rw [← hmx, hζ]⟩

/-- Let `y ⤳ x` in `X`.  Then there are a valuation ring `A`, a morphism `g : Spec A ⟶ S`, and a
section of the base change of `X` along `g` that maps the generic point over `y` and the closed
point over `x`. -/
private lemma exists_valuationRing_section {X S : Scheme.{u}} (f : X ⟶ S) {y x : X} (h : y ⤳ x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (g : Spec (.of A) ⟶ S) (σ : Spec (.of A) ⟶ pullback f g),
      (∀ z, pullback.snd f g (σ z) = z) ∧
      pullback.fst f g (σ (genericPoint (Spec (.of A)))) = y ∧
      pullback.fst f g (σ (closedPoint A)) = x := by
  obtain ⟨A, _, _, _, F, _, hη, hc, _⟩ :=
    AlgebraicGeometry.exists_valuation_ring_of_specializes X h (X.residueField y) (Iso.refl _).hom
  let σ : Spec (.of A) ⟶ pullback f (F ≫ f) := pullback.lift F (𝟙 _) (by simp)
  have hσ := apply_comp_eq (pullback.lift_fst _ _ _ : σ ≫ pullback.fst f (F ≫ f) = F)
  exact ⟨A, _, ‹_›, ‹_›, F ≫ f, σ, fun z ↦ by
    simpa using apply_comp_eq (pullback.lift_snd _ _ _ : σ ≫ pullback.snd f (F ≫ f) = 𝟙 _) z,
    (hσ _).trans hη, (hσ _).trans hc⟩

/-- Let `Y` be the reduced closed subscheme on the closure of `y`, and `ξ` a generic point of a
component of the fibre of `Y` over `s`.  Then there are a valuation ring `A` and `g : Spec A ⟶ S`
with the generic point over `f y` and the closed point over `s`, such that the base change of `Y`
has a generic point `η` of a component of its generic fibre over `y`, and the closure of the image
of `η` has a generic point of a component of its closed fibre over the image of `ξ`. -/
@[stacks 0GSH]
theorem exists_valuation_base_change_generic_component
    {X S : Scheme.{u}} (f : X ⟶ S) (y : X)
    (Y : X.IdealSheafData)
    (hY : Y = Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({y} : Set X)))
    (s : S) (x : X)
    (ξ : (Y.subschemeι ≫ f).fiber s)
    (hξ : closure ({ξ} : Set ((Y.subschemeι ≫ f).fiber s)) ∈
      irreducibleComponents ((Y.subschemeι ≫ f).fiber s))
    (hx : Y.subschemeι ((Y.subschemeι ≫ f).fiberι s ξ) = x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (g : Spec (.of A) ⟶ S),
      g (genericPoint (Spec (.of A))) = f y ∧
      g (closedPoint A) = s ∧
      (let X' := (pullback f g : Scheme.{u})
       let p : X' ⟶ X := pullback.fst f g
       let q : X' ⟶ Spec (.of A) := pullback.snd f g
       let Z : X'.IdealSheafData := Y.comap p
       let j : Z.subscheme ⟶ X' := Z.subschemeι
       ∃ η : (j ≫ q).fiber (genericPoint (Spec (.of A))),
         closure ({η} : Set ((j ≫ q).fiber (genericPoint (Spec (.of A))))) ∈
           irreducibleComponents ((j ≫ q).fiber (genericPoint (Spec (.of A)))) ∧
         p (j ((j ≫ q).fiberι (genericPoint (Spec (.of A))) η)) = y ∧
         (let y' : X' := j ((j ≫ q).fiberι (genericPoint (Spec (.of A))) η)
          let Y' : X'.IdealSheafData :=
            Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y'} : Set X'))
          IsIntegral Y'.subscheme ∧
          ∃ ξ' : (Y'.subschemeι ≫ q).fiber (closedPoint A),
            closure ({ξ'} : Set ((Y'.subschemeι ≫ q).fiber (closedPoint A))) ∈
              irreducibleComponents ((Y'.subschemeι ≫ q).fiber (closedPoint A)) ∧
            p (Y'.subschemeι ((Y'.subschemeι ≫ q).fiberι (closedPoint A) ξ')) = x)) := by
  subst hx
  have hYc : (Y.support : Set X) = closure {y} := by
    rw [hY]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨A, _, _, _, g, σ, hσ, hση, hσc⟩ := exists_valuationRing_section f
    (specializes_iff_mem_closure.mpr
      (hYc ▸ subschemeι_mem_support Y ((Y.subschemeι ≫ f).fiberι s ξ)))
  have hg (z) : g z = f (pullback.fst f g (σ z)) := by
    rw [apply_comp_eq pullback.condition, Scheme.Hom.comp_apply, hσ]
  have hgs : g (closedPoint A) = s :=
    (hg _).trans ((congrArg f hσc).trans ((Y.subschemeι ≫ f).apply_fiberι s ξ))
  obtain ⟨η, hη, hηY, hησ⟩ := exists_fiber_component_generic_comap Y (pullback.fst f g)
    (pullback.snd f g) (hση ▸ hYc ▸ subset_closure rfl) (hσ (genericPoint (Spec (.of A))))
  have hηy : pullback.fst f g ((Y.comap (pullback.fst f g)).subschemeι
      (((Y.comap (pullback.fst f g)).subschemeι ≫ pullback.snd f g).fiberι _ η)) = y :=
    ((hση ▸ hησ.map (pullback.fst f g).continuous).antisymm
      (specializes_iff_mem_closure.mpr (hYc ▸ hηY))).eq
  obtain ⟨ζ, hζ, hζx⟩ := exists_fiber_component_closure_map_eq hξ pullback.condition hgs
    (hησ.trans ((genericPoint_specializes (closedPoint A)).map σ.continuous)) (hσ _) hσc
    (closure_minimal (Set.singleton_subset_iff.mpr hηY)
      (Y.support.isClosed.preimage (pullback.fst f g).continuous))
  exact ⟨A, _, ‹_›, ‹_›, g, (hg _).trans (congrArg f hση), hgs, η, hη, hηy,
    isIntegral_subscheme_vanishingIdeal_closure _, ζ, hζ, hζx⟩

end DCAG.RelativeAssassin

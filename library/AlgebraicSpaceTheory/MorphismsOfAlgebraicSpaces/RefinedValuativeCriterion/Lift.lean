/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RefinedValuativeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements, proofs and
docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartValuativeExtension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.SiteObjectSpecMap
public import Preliminaries.CommutativeAlgebra.Valuation.Composite

/-!
# Lifting a valuative square over a flat chart

Let `h : U ⟶ X` and `f : X ⟶ Y` be morphisms of presheaves on the big fppf site of a scheme `S`
which satisfy the refined valuative criterion: a valuative square for `f` whose generic point
factors through `U` has at most one lift, and one after a dominating extension.  Let `Spec A₀ ⟶ Y`
be a chart and `Spec P₀ ⟶ X` a chart over it.

A valuative square for `f` with valuation ring `R` need not have its generic point in `U`.
Suppose that this point, after an extension of its field, is the image in `X` of the closed point
of a valuation ring `V` whose generic point maps to `U`.  A valuation ring `W` of the residue
field of `V` which dominates `R` gives the composite of `V` and `W`, to which the criterion
applies.  The lift over a valuation ring `D` which dominates the composite restricts to the
quotient of `D` which dominates `W`, and by uniqueness it agrees there with the given generic
point.

## Main results

* `AlgebraicGeometry.Space.exists_lift_quotient_of_composite`: the lift over `D`.
* `AlgebraicGeometry.Space.exists_dominatingExtension_lift_of_chart`: the lift of the square for
  `R`.

## References

* [Stacks Project, Tag 088Z](https://stacks.math.columbia.edu/tag/088Z)
* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {h : U ⟶ X} {f : X ⟶ Y}

/-- Under the uniqueness part of the refined criterion, two morphisms from the spectrum of a
valuation ring to `X` are equal if they agree over `Y` and on the generic point, where they factor
through `U`. -/
theorem ext_of_refinedValuativeUniqueness
    (hunique : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    {A K : Type u} [CommRing A] [IsDomain A] [ValuationRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] {hA : B.Contains (Spec (.of A))} {hK : B.Contains (Spec (.of K))}
    {b : Spec (.of A) ⟶ S} {b' : Spec (.of K) ⟶ S}
    (hb : b' = Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ b)
    {s t : yoneda.obj (siteObject B S hS hA b) ⟶ X} (g : yoneda.obj (siteObject B S hS hK b') ⟶ U)
    (hs : yoneda.map (siteObjectSpecMap (algebraMap A K) hb) ≫ s = g ≫ h)
    (ht : yoneda.map (siteObjectSpecMap (algebraMap A K) hb) ≫ t = g ≫ h)
    (hst : s ≫ f = t ≫ f) : s = t := by
  subst hb
  let q : ValuativeSquare f :=
    { R := A, K := K, ring_mem := hA, field_mem := hK, base := b, generic := g ≫ h, special := s ≫ f
      comm := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hs)).symm }
  exact congrArg ValuativeSquare.Lift.map
    ((hunique q g rfl).elim (⟨s, hs, rfl⟩ : q.Lift) ⟨t, ht, hst.symm⟩)

variable {A₀ : Type u} [CommRing A₀] {hA₀ : B.Contains (Spec (.of A₀))} {b₀ : Spec (.of A₀) ⟶ S}
  {a : yoneda.obj (siteObject B S hS hA₀ b₀) ⟶ Y}

/-- Under the existence part of the refined criterion, let `C` be a valuation ring with fraction
field `L`, over a chart `Spec A₀` of `Y`, and `g` a morphism from `Spec L` to `U` over this chart.
There are a valuation ring `D` which dominates `C`, with fraction field `L'`, and a morphism `l`
from its spectrum to `X` over the chart, which agrees with `g` followed by `h` on `Spec L'`. -/
theorem exists_dominating_lift_of_ringHom
    (hexists : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → ∃ e : q.DominatingExtension, Nonempty e.square.Lift)
    {C L : Type u} [CommRing C] [IsDomain C] [ValuationRing C] [Field L] [Algebra C L]
    [IsFractionRing C L] (hC : B.Contains (Spec (.of C))) {hL : B.Contains (Spec (.of L))}
    (r : A₀ →+* C) {b : Spec (.of L) ⟶ S}
    (hb : b = Spec.map (CommRingCat.ofHom ((algebraMap C L).comp r)) ≫ b₀)
    (g : yoneda.obj (siteObject B S hS hL b) ⟶ U)
    (hg : g ≫ h ≫ f = yoneda.map (siteObjectSpecMap ((algebraMap C L).comp r) hb) ≫ a) :
    ∃ (D L' : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : ValuationRing D) (_ : Field L')
      (_ : Algebra D L') (_ : IsFractionRing D L') (hD : B.Contains (Spec (.of D)))
      (hL' : B.Contains (Spec (.of L'))) (i : C →+* D) (j : L →+* L') (b₁ : Spec (.of D) ⟶ S)
      (h₁ : b₁ = Spec.map (CommRingCat.ofHom (i.comp r)) ≫ b₀) (b₂ : Spec (.of L') ⟶ S)
      (h₂ : b₂ = Spec.map (CommRingCat.ofHom (algebraMap D L')) ≫ b₁)
      (h₃ : b₂ = Spec.map (CommRingCat.ofHom j) ≫ b)
      (l : yoneda.obj (siteObject B S hS hD b₁) ⟶ X),
      IsLocalHom i ∧ (algebraMap D L').comp i = j.comp (algebraMap C L) ∧
      l ≫ f = yoneda.map (siteObjectSpecMap (i.comp r) h₁) ≫ a ∧
      yoneda.map (siteObjectSpecMap (algebraMap D L') h₂) ≫ l =
        yoneda.map (siteObjectSpecMap (hA' := hL') j h₃) ≫ g ≫ h := by
  obtain rfl : Spec.map (CommRingCat.ofHom (algebraMap C L)) ≫
      Spec.map (CommRingCat.ofHom r) ≫ b₀ = b := (eq_specMap_comp rfl rfl rfl).trans hb.symm
  let q : ValuativeSquare f :=
    { R := C, K := L, ring_mem := hC, field_mem := hL
      base := Spec.map (CommRingCat.ofHom r) ≫ b₀, generic := g ≫ h
      special := yoneda.map (siteObjectSpecMap r rfl) ≫ a
      comm := by
        rw [Category.assoc, hg, ← siteObjectSpecMap_comp r (algebraMap C L) rfl rfl,
          yoneda.map_comp, Category.assoc]
        rfl }
  obtain ⟨e, ⟨l⟩⟩ := hexists q g rfl
  have hl := l.generic_comm'.trans e.generic_comm
  rw [e.genericOver_eq_siteObjectSpecMap] at hl
  refine ⟨e.square.R, e.square.K, _, inferInstance, inferInstance, _, _, inferInstance,
    e.square.ring_mem, e.square.field_mem, e.ringMap, e.fieldMap, e.square.base,
    eq_specMap_comp rfl rfl e.base_comm, _, rfl, _, l.map, e.isLocalHom, e.fraction_comm, ?_, hl⟩
  rw [l.special_comm, e.special_comm, e.specialOver_eq_siteObjectSpecMap]
  exact yoneda_map_siteObjectSpecMap_comp rfl _ _ _ a

/-! ### The lift over a flat chart -/

/-- Two homomorphisms from a ring `A` to a valuation ring `V₁` are equal if they are so in its
fraction field.  Here one is given over a homomorphism `j` of fields through `P`, the other through
`D`. -/
private theorem comp_eq_comp_of_subtype_comp_eq {A P C D L L' : Type*} [CommRing A] [CommRing P]
    [CommRing C] [CommRing D] [Field L] [Field L'] [Algebra C L] [Algebra D L']
    {V₁ : ValuationSubring L'} {d : D →+* V₁} {t : P →+* V₁} {i : C →+* D} {j : L →+* L'}
    {r : A →+* C} {p : A →+* P} {u : P →+* L} (hd : V₁.subtype.comp d = algebraMap D L')
    (ht : V₁.subtype.comp t = j.comp u) (hij : (algebraMap D L').comp i = j.comp (algebraMap C L))
    (hr : (algebraMap C L).comp r = u.comp p) : t.comp p = d.comp (i.comp r) :=
  RingHom.ext fun x ↦ Subtype.ext <| (DFunLike.congr_fun ht (p x)).trans <|
    (congrArg j (DFunLike.congr_fun hr x)).symm.trans <|
      (DFunLike.congr_fun hij (r x)).symm.trans (DFunLike.congr_fun hd (i (r x))).symm

variable {P₀ K₀ : Type u} [CommRing P₀] [Field K₀] {hP₀ : B.Contains (Spec (.of P₀))}
  {hK₀ : B.Contains (Spec (.of K₀))} {bP : Spec (.of P₀) ⟶ S}
  {c : yoneda.obj (siteObject B S hS hP₀ bP) ⟶ X} {p : A₀ →+* P₀}
  {hp : bP = Spec.map (CommRingCat.ofHom p) ≫ b₀}

/-- Let `D` be a valuation ring over the chart `Spec A₀` of `Y` with fraction field `L'`, and `l` a
morphism from its spectrum to `X`.  Let `V₁` be a valuation ring of `L'` which contains `D` and
receives `P₀`.  If `l` agrees on `Spec L'` with a morphism from `U` and with the chart `c`, then it
agrees with `c` on `Spec V₁`. -/
theorem map_comp_eq_of_refinedValuativeUniqueness
    (hunique : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hc : c ≫ f = yoneda.map (siteObjectSpecMap p hp) ≫ a)
    {D L' : Type u} [CommRing D] [Field L'] [Algebra D L'] {hD : B.Contains (Spec (.of D))}
    {hL' : B.Contains (Spec (.of L'))} {b₁ : Spec (.of D) ⟶ S} {r : A₀ →+* D}
    {h₁ : b₁ = Spec.map (CommRingCat.ofHom r) ≫ b₀} {b₂ : Spec (.of L') ⟶ S}
    (h₂ : b₂ = Spec.map (CommRingCat.ofHom (algebraMap D L')) ≫ b₁)
    {l : yoneda.obj (siteObject B S hS hD b₁) ⟶ X}
    (hl : l ≫ f = yoneda.map (siteObjectSpecMap r h₁) ≫ a) {V₁ : ValuationSubring L'}
    {hV : B.Contains (Spec (.of V₁))} (d : D →+* V₁) (hd : V₁.subtype.comp d = algebraMap D L')
    (t : P₀ →+* V₁) (ht : t.comp p = d.comp r)
    (h₃ : b₂ = Spec.map (CommRingCat.ofHom (V₁.subtype.comp t)) ≫ bP)
    (g : yoneda.obj (siteObject B S hS hL' b₂) ⟶ U)
    (hg : yoneda.map (siteObjectSpecMap (algebraMap D L') h₂) ≫ l = g ≫ h)
    (hg' : yoneda.map (siteObjectSpecMap (V₁.subtype.comp t) h₃) ≫ c = g ≫ h)
    {b₃ : Spec (.of V₁) ⟶ S} (h₄ : b₃ = Spec.map (CommRingCat.ofHom d) ≫ b₁)
    (h₅ : b₃ = Spec.map (CommRingCat.ofHom t) ≫ bP) :
    yoneda.map (siteObjectSpecMap (hA' := hV) d h₄) ≫ l =
      yoneda.map (siteObjectSpecMap t h₅) ≫ c := by
  have hb : b₂ = Spec.map (CommRingCat.ofHom (algebraMap V₁ L')) ≫ b₃ := by
    rw [h₂, h₄]
    exact (eq_specMap_comp hd rfl rfl).symm
  have h₆ : b₃ = Spec.map (CommRingCat.ofHom (d.comp r)) ≫ b₀ :=
    eq_specMap_comp rfl h₁ h₄
  refine ext_of_refinedValuativeUniqueness hunique hb g ?_ ?_ ?_
  · exact (yoneda_map_siteObjectSpecMap_comp hd _ _ h₂ l).trans hg
  · exact (yoneda_map_siteObjectSpecMap_comp rfl _ _ h₃ c).trans hg'
  · rw [Category.assoc, Category.assoc, hl, hc,
      yoneda_map_siteObjectSpecMap_comp rfl _ _ h₆, yoneda_map_siteObjectSpecMap_comp ht _ _ h₆]

/-- Let `c : Spec P₀ ⟶ X` be a chart over the chart `a : Spec A₀ ⟶ Y`, and let `V` be a valuation
ring with fraction field `L` which receives `P₀`, such that `Spec L` maps to `U` over `Spec P₀`.
Let `W` be a valuation ring of the residue field of `V`, and `r` a homomorphism from `A₀` to the
composite of `V` and `W` which is compatible with that from `P₀`.  There are a valuation ring `D`
which dominates the composite, a prime `P` of `D` and a morphism `l` from `Spec D` to `X` over the
chart of `Y`, such that `D ⧸ P` dominates `W`, and `l` agrees with `c` on the spectrum of the
fraction field of `D ⧸ P`. -/
theorem exists_lift_quotient_of_composite
    (hunique : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hexists : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → ∃ e : q.DominatingExtension, Nonempty e.square.Lift)
    (hc : c ≫ f = yoneda.map (siteObjectSpecMap p hp) ≫ a)
    {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [Algebra V L]
    [IsFractionRing V L] {hL : B.Contains (Spec (.of L))} {bL : Spec (.of L) ⟶ S}
    (s : P₀ →+* V) (hs : bL = Spec.map (CommRingCat.ofHom ((algebraMap V L).comp s)) ≫ bP)
    (g : yoneda.obj (siteObject B S hS hL bL) ⟶ U)
    (hg : g ≫ h = yoneda.map (siteObjectSpecMap ((algebraMap V L).comp s) hs) ≫ c)
    (W : ValuationSubring (ResidueField V)) (r : A₀ →+* W.composite)
    (hr : W.composite.subtype.comp r = s.comp p) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : ValuationRing D)
      (hD : B.Contains (Spec (.of D))) (i : W.composite →+* D) (P : Ideal D) (_ : P.IsPrime)
      (e : W →+* D ⧸ P) (k : ResidueField V →+* FractionRing (D ⧸ P))
      (l : yoneda.obj (siteObject B S hS hD (Spec.map (CommRingCat.ofHom (i.comp r)) ≫ b₀)) ⟶ X),
      IsLocalHom e ∧ (algebraMap (D ⧸ P) _).comp e = k.comp W.subtype ∧
      e.comp W.compositeResidue = (Ideal.Quotient.mk P).comp i ∧
      l ≫ f = yoneda.map (siteObjectSpecMap (i.comp r) rfl) ≫ a ∧
      ∀ (hE : B.Contains (Spec (.of (FractionRing (D ⧸ P))))) (b : Spec (.of _) ⟶ S)
        (h₁ : b = Spec.map (CommRingCat.ofHom ((algebraMap (D ⧸ P) _).comp (Ideal.Quotient.mk P))) ≫
          Spec.map (CommRingCat.ofHom (i.comp r)) ≫ b₀)
        (h₂ : b = Spec.map (CommRingCat.ofHom (k.comp ((residue V).comp s))) ≫ bP),
        yoneda.map (siteObjectSpecMap (hA' := hE) _ h₁) ≫ l =
          yoneda.map (siteObjectSpecMap _ h₂) ≫ c := by
  have hr' : (algebraMap W.composite L).comp r = ((algebraMap V L).comp s).comp p :=
    congrArg (algebraMap V L).comp hr
  have hbL : bL = Spec.map (CommRingCat.ofHom ((algebraMap W.composite L).comp r)) ≫ b₀ :=
    eq_specMap_comp hr'.symm hp hs
  obtain ⟨D, L', _, _, _, _, _, _, hD, hL', i, j, _, rfl, b₂, h₂, h₃, l, _, hij, hl, hg'⟩ :=
    exists_dominating_lift_of_ringHom (a := a) hexists
      (spec_mem_of_injective B hL _ (IsFractionRing.injective W.composite L)) r hbL g (by
        rw [← Category.assoc, hg, Category.assoc, hc,
          yoneda_map_siteObjectSpecMap_comp hr'.symm _ _ hbL])
  obtain ⟨P, _, e, k, V₁, d, v, ρ, he, hk, hei, hd, hv, hρd, hρv⟩ :=
    W.exists_extension_of_composite i j (DFunLike.congr_fun hij)
  have hj : V₁.subtype.comp (v.comp s) = j.comp ((algebraMap V L).comp s) :=
    congrArg (·.comp s) hv
  have ht : (v.comp s).comp p = d.comp (i.comp r) :=
    comp_eq_comp_of_subtype_comp_eq hd hj hij hr'
  have hV₁ : B.Contains (Spec (.of V₁)) := spec_mem_of_injective B hL' _ V₁.subtype_injective
  have h₅ : Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom (i.comp r)) ≫ b₀ =
      Spec.map (CommRingCat.ofHom (v.comp s)) ≫ bP :=
    (eq_specMap_comp ht.symm rfl rfl).trans (eq_specMap_comp rfl hp rfl).symm
  have key : yoneda.map (siteObjectSpecMap (hA' := hV₁) d rfl) ≫ l =
      yoneda.map (siteObjectSpecMap (v.comp s) h₅) ≫ c :=
    map_comp_eq_of_refinedValuativeUniqueness hunique hc h₂ hl d hd _ ht
      (eq_specMap_comp hj.symm hs h₃) (yoneda.map (siteObjectSpecMap j h₃) ≫ g)
      (hg'.trans (Category.assoc _ _ _).symm) (by
        rw [Category.assoc, hg, yoneda_map_siteObjectSpecMap_comp hj.symm]) rfl h₅
  refine ⟨D, _, inferInstance, inferInstance, hD, i, P, inferInstance, e, k, l, he, hk, hei, hl,
    fun hE b h₁' h₂' ↦ ?_⟩
  have hb := h₁'.trans (eq_specMap_comp hρd rfl rfl).symm
  rw [← yoneda_map_siteObjectSpecMap_comp hρd rfl hb, key]
  exact yoneda_map_siteObjectSpecMap_comp (congrArg (·.comp s) hρv) _ _ _ c

/-- Let `q` be a valuative square for `f` whose bottom edge factors through the chart `a : Spec A₀
⟶ Y`, and let `E` be a valuation ring with fraction field `L` which dominates that of `q`.  A
morphism `l` from the spectrum of a ring `D` to `X` over the chart, and a homomorphism from `D` to
`E`, give a lift of the dominating extension of `q` by `E`, if `l` agrees with the generic point
of `q` on `Spec L`. -/
theorem exists_dominatingExtension_lift_of_ringHom (q : ValuativeSquare f) {r₀ : A₀ →+* q.R}
    {hr₀ : q.base = Spec.map (CommRingCat.ofHom r₀) ≫ b₀}
    (hq : yoneda.map (siteObjectSpecMap r₀ hr₀) ≫ a = q.special)
    {E L : Type u} [CommRing E] [IsDomain E] [ValuationRing E] [Field L] [Algebra E L]
    [IsFractionRing E L] (hE : B.Contains (Spec (.of E))) (hL : B.Contains (Spec (.of L)))
    (w : q.R →+* E) [IsLocalHom w] (k : q.K →+* L)
    (hw : (algebraMap E L).comp w = k.comp (algebraMap q.R q.K))
    {D : Type u} [CommRing D] {hD : B.Contains (Spec (.of D))} {b₁ : Spec (.of D) ⟶ S}
    {r : A₀ →+* D} (h₁ : b₁ = Spec.map (CommRingCat.ofHom r) ≫ b₀)
    {l : yoneda.obj (siteObject B S hS hD b₁) ⟶ X}
    (hl : l ≫ f = yoneda.map (siteObjectSpecMap r h₁) ≫ a) (m : D →+* E)
    (hm : m.comp r = w.comp r₀)
    (hgen : ∀ (b : Spec (.of L) ⟶ S)
      (h₂ : b = Spec.map (CommRingCat.ofHom ((algebraMap E L).comp m)) ≫ b₁)
      (h₃ : b = Spec.map (CommRingCat.ofHom k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base),
      yoneda.map (siteObjectSpecMap (hA' := hL) _ h₂) ≫ l =
        yoneda.map (siteObjectSpecMap k h₃) ≫ q.generic) :
    ∃ e : q.DominatingExtension, Nonempty e.square.Lift := by
  let e := dominatingExtensionOfRingHom q hE hL w k ‹_› hw
  have hb : e.square.base = Spec.map (CommRingCat.ofHom m) ≫ b₁ :=
    (eq_specMap_comp hm.symm hr₀ rfl).trans (eq_specMap_comp rfl h₁ rfl).symm
  refine ⟨e, ⟨yoneda.map (siteObjectSpecMap m hb) ≫ l, ?_, ?_⟩⟩
  · exact (yoneda_map_siteObjectSpecMap_comp rfl hb rfl (eq_specMap_comp rfl hb rfl) l).trans
      (hgen _ _ ((eq_specMap_comp hw rfl rfl).trans (eq_specMap_comp rfl rfl rfl).symm))
  · have hr := eq_specMap_comp (χ := w.comp r₀) rfl hr₀ (rfl : e.square.base = _)
    refine (Category.assoc _ _ _).trans ((congrArg _ hl).trans ?_)
    exact (yoneda_map_siteObjectSpecMap_comp hm h₁ hb hr a).trans
      ((yoneda_map_siteObjectSpecMap_comp rfl hr₀ rfl hr a).symm.trans (congrArg _ hq))

/-- **Lifting over a flat chart.**  Let `q` be a valuative square for `f` whose bottom edge
factors through the chart `a : Spec A₀ ⟶ Y`, and `c : Spec P₀ ⟶ X` a chart over `a` through which
the generic point of `q` factors after an extension `K₀` of its field.  Suppose that the point of
`Spec P₀` given by `K₀` is the image of the closed point of a valuation ring `V` whose generic
point maps to `U` over `Spec P₀`.  Under the refined criterion, `q` has a dominating extension
with a lift. -/
theorem exists_dominatingExtension_lift_of_chart
    (hunique : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → Subsingleton q.Lift)
    (hexists : ∀ (q : ValuativeSquare f) (g : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U),
      g ≫ h = q.generic → ∃ e : q.DominatingExtension, Nonempty e.square.Lift)
    (hc : c ≫ f = yoneda.map (siteObjectSpecMap p hp) ≫ a)
    (q : ValuativeSquare f) {r₀ : A₀ →+* q.R} {hr₀ : q.base = Spec.map (CommRingCat.ofHom r₀) ≫ b₀}
    (hq : yoneda.map (siteObjectSpecMap r₀ hr₀) ≫ a = q.special)
    {bK : Spec (.of K₀) ⟶ S} {ev : P₀ →+* K₀} {hev : bK = Spec.map (CommRingCat.ofHom ev) ≫ bP}
    {k₀ : q.K →+* K₀} {hk₀ : bK = Spec.map (CommRingCat.ofHom k₀) ≫
      Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base}
    (hgen : yoneda.map (siteObjectSpecMap (hA' := hK₀) ev hev) ≫ c =
      yoneda.map (siteObjectSpecMap k₀ hk₀) ≫ q.generic)
    (hring : ev.comp p = (k₀.comp (algebraMap q.R q.K)).comp r₀)
    {V L : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [Algebra V L]
    [IsFractionRing V L] {hL : B.Contains (Spec (.of L))} {bL : Spec (.of L) ⟶ S}
    (s : P₀ →+* V) (hs : bL = Spec.map (CommRingCat.ofHom ((algebraMap V L).comp s)) ≫ bP)
    (g : yoneda.obj (siteObject B S hS hL bL) ⟶ U)
    (hg : g ≫ h = yoneda.map (siteObjectSpecMap ((algebraMap V L).comp s) hs) ≫ c)
    (φ : K₀ →+* ResidueField V) (hφ : φ.comp ev = (residue V).comp s) :
    ∃ e : q.DominatingExtension, Nonempty e.square.Lift := by
  have hφr : ((φ.comp k₀).comp (algebraMap q.R q.K)).comp r₀ = (residue V).comp (s.comp p) :=
    (congrArg φ.comp hring).symm.trans (congrArg (·.comp p) hφ)
  obtain ⟨W, w, r, _, hw, hrs, hr⟩ := ValuationSubring.exists_composite_of_comp_eq hφr
  obtain ⟨D, _, _, _, hD, i, P, _, e, k, l, _, hk, hei, hl, hgeneric⟩ :=
    exists_lift_quotient_of_composite hunique hexists hc s hs g hg W r hrs
  have hr' : (Ideal.Quotient.mk P).comp (i.comp r) = (e.comp w).comp r₀ := by
    rw [← RingHom.comp_assoc, ← hei, RingHom.comp_assoc, hr, RingHom.comp_assoc]
  have := valuationRing_quotient_of_prime P
  have hE := spec_mem_of_surjective B hD _ (Ideal.Quotient.mk_surjective (I := P))
  have hKE : B.Contains (Spec (.of (FractionRing (D ⧸ P)))) := spec_fractionRing_mem B hE
  have hfrac : (algebraMap (D ⧸ P) (FractionRing (D ⧸ P))).comp (e.comp w) =
      (k.comp (φ.comp k₀)).comp (algebraMap q.R q.K) := by
    rw [← RingHom.comp_assoc, hk, RingHom.comp_assoc, hw]; rfl
  refine exists_dominatingExtension_lift_of_ringHom q hq hE hKE (e.comp w) (k.comp (φ.comp k₀))
    hfrac rfl hl (Ideal.Quotient.mk P) hr' fun b h₁ h₂ ↦ ?_
  have hbK : b = Spec.map (CommRingCat.ofHom (k.comp φ)) ≫ bK :=
    h₂.trans (eq_specMap_comp (RingHom.comp_assoc k₀ φ k) hk₀ rfl).symm
  have hkφ : (k.comp φ).comp ev = k.comp ((residue V).comp s) := congrArg k.comp hφ
  have h₄ := eq_specMap_comp hkφ hev hbK
  rw [hgeneric hKE b h₁ h₄, ← yoneda_map_siteObjectSpecMap_comp hkφ hev hbK h₄ c, hgen]
  exact yoneda_map_siteObjectSpecMap_comp (RingHom.comp_assoc k₀ φ k) hk₀ hbK h₂ q.generic

end AlgebraicGeometry.Space

end

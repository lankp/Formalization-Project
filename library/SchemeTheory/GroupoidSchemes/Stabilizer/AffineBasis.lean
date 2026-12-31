/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/AffineBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.TensorProduct.Free
public import SchemeTheory.GroupoidSchemes.Basic

/-!
# A basis for an affine groupoid scheme

For an affine groupoid scheme, suppose that the coordinate ring of the arrow scheme is free
over the coordinate ring of the object scheme, with basis obtained by pulling back a family of
functions along the target map.  Then that family is a basis over the ring of invariant
functions, and the arrow ring is the tensor square of the object ring over the invariant ring.

## Main definitions

* `AlgebraicGeometry.sourceMap` and `AlgebraicGeometry.targetMap` are the maps on global
  functions induced by the source and target of a groupoid scheme.
* `AlgebraicGeometry.invariantRing` is the subring on which these two maps agree.

## Main results

* `AlgebraicGeometry.basis_over_invariantRing` gives the asserted basis over invariant
  functions.
* `AlgebraicGeometry.tensorProduct_equiv_arrowRing` identifies the tensor square with the arrow
  ring, including the formula characterizing the canonical isomorphism.

## References

* [Stacks Project, Tag 03C8](https://stacks.math.columbia.edu/tag/03C8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u v w z

/-- Two ring maps out of `A` which agree on `C` and have bases matching under them exhibit the
target as the tensor square `A ⊗[C] A`, by the canonical map `a ⊗ a' ↦ f a * g a'`. -/
private theorem tensorProduct_ringEquiv_of_bases
    {C : Type u} {A : Type v} {B : Type w} [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] (f g : A →+* B)
    (hfg : g.comp (algebraMap C A) = f.comp (algebraMap C A))
    {I : Type z} (bA : Module.Basis I C A)
    (bB : letI := f.toAlgebra; Module.Basis I A B)
    (hb : ∀ i, bB i = g (bA i)) :
    ∃ e : A ⊗[C] A ≃+* B, ∀ a a', e (a ⊗ₜ[C] a') = f a * g a' := by
  let : Algebra A B := f.toAlgebra
  let : Algebra C B := (f.comp (algebraMap C A)).toAlgebra
  have : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq' rfl
  let ga : A →ₐ[C] B := ⟨g, fun c ↦ congrArg (fun h : C →+* B ↦ h c) hfg⟩
  let φ : A ⊗[C] A →ₐ[A] B :=
    Algebra.TensorProduct.lift (Algebra.ofId A B) ga (fun _ _ ↦ Commute.all _ _)
  have hφ : ∀ i, φ (Algebra.TensorProduct.basis A bA i) = bB i := by
    intro i
    rw [Algebra.TensorProduct.basis_apply]
    simpa [φ, ga] using (hb i).symm
  have hbij : Function.Bijective φ := by
    let e := (Algebra.TensorProduct.basis A bA).equiv bB (Equiv.refl I)
    have he : φ.toLinearMap = e.toLinearMap := by
      refine (Algebra.TensorProduct.basis A bA).ext fun i ↦ ?_
      change φ ((Algebra.TensorProduct.basis A bA) i) =
        e ((Algebra.TensorProduct.basis A bA) i)
      rw [Module.Basis.equiv_apply]
      exact hφ i
    change Function.Bijective φ.toLinearMap
    rw [he]
    exact e.bijective
  exact ⟨RingEquiv.ofBijective φ.toRingHom hbij, fun _ _ ↦ rfl⟩

namespace AlgebraicGeometry

/-- Pullback of global functions along the source map of a groupoid scheme. -/
def sourceMap {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S) :
    Γ(G.objects.left, ⊤) →+* Γ(G.arrows.left, ⊤) :=
  (Scheme.Γ.map G.source.left.op).hom

/-- Pullback of global functions along the target map of a groupoid scheme. -/
def targetMap {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S) :
    Γ(G.objects.left, ⊤) →+* Γ(G.arrows.left, ⊤) :=
  (Scheme.Γ.map G.target.left.op).hom

/-- The ring of invariant global functions on the object scheme of a groupoid scheme. -/
def invariantRing {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S) :
    Subring Γ(G.objects.left, ⊤) :=
  (sourceMap G).eqLocus (targetMap G)

/-- The rings of functions on the composable pairs of an affine groupoid scheme are the pushout of
the source and the target map. -/
private theorem groupoidComposable_isPushout {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] :
    IsPushout (CommRingCat.ofHom ((Scheme.Γ.map G.source.left.op).hom))
      (CommRingCat.ofHom ((Scheme.Γ.map G.target.left.op).hom))
      (CommRingCat.ofHom ((Scheme.Γ.map (pullback.fst G.source G.target).left.op).hom))
      (CommRingCat.ofHom ((Scheme.Γ.map (pullback.snd G.source G.target).left.op).hom)) :=
  isPushout_appTop_of_isPullback
    ((IsPullback.of_hasPullback G.source G.target).map (Over.forget S))

section EqLocus

variable {A : Type u} {B : Type v} {D : Type w} {I : Type z} [CommRing A] [CommRing B] [CommRing D]
  (s t : A →+* B) (x : I → A) (bB : letI := s.toAlgebra; Module.Basis I A B)

/-- The expansion of `t a` in a basis of the form `t (x i)`. -/
private theorem eq_sum_repr (hbB : ∀ i, bB i = t (x i)) (a : A) :
    letI := s.toAlgebra
    t a = (bB.repr (t a)).sum fun i ai ↦ s ai * t (x i) := by
  let : Algebra A B := s.toAlgebra
  simpa [Finsupp.linearCombination_apply, hbB, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using
    (bB.linearCombination_repr (t a)).symm

/-- The coordinates of `t a` in a basis of the form `t (x i)` lie in the equalizer of `s` and `t`,
when `p₀`, `p₁` and `c` are the two projections and the composition of a groupoid. -/
private theorem repr_mem_eqLocus (p₀ p₁ c : B →+* D) (hst : p₀.comp s = p₁.comp t)
    (hcs : c.comp s = p₁.comp s) (hct : c.comp t = p₀.comp t) (hbB : ∀ i, bB i = t (x i))
    (bD : letI := p₁.toAlgebra; Module.Basis I B D) (hbD : ∀ i, bD i = p₀ (t (x i)))
    (a : A) (i : I) : letI := s.toAlgebra; bB.repr (t a) i ∈ s.eqLocus t := by
  classical
  let : Algebra A B := s.toAlgebra
  let : Algebra B D := p₁.toAlgebra
  have heq : c (t a) = p₀ (t a) := RingHom.congr_fun hct a
  rw [eq_sum_repr s t x bB hbB a] at heq
  have hc (r : A) : c (s r) = p₁ (s r) := RingHom.congr_fun hcs r
  have ht (r : A) : p₀ (s r) = p₁ (t r) := RingHom.congr_fun hst r
  have hct' (r : A) : c (t r) = p₀ (t r) := RingHom.congr_fun hct r
  have heq' : (bB.repr (t a)).sum (fun j r ↦ s r • bD j) =
      (bB.repr (t a)).sum (fun j r ↦ t r • bD j) := by
    simpa [Finsupp.sum, map_sum, hc, ht, hct', hbD, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra] using heq
  have hi := congrArg (fun d : D ↦ bD.repr d i) heq'
  change s (bB.repr (t a) i) = t (bB.repr (t a) i)
  by_cases hmem : i ∈ (bB.repr (t a)).support
  · simpa [Finsupp.sum, Module.Basis.repr_smul, Finsupp.single_apply, hmem] using hi
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero, map_zero]

/-- A family `x` in `A` whose images under `t` are a basis of `B` over `A` along `s` is a basis of
`A` over the equalizer of `s` and `t`, if `s` and `t` are the source and the target of a
groupoid. -/
private theorem basis_over_eqLocus_of_groupoid_bases (e : B →+* A) (p₀ p₁ c : B →+* D)
    (hes : e.comp s = RingHom.id A) (het : e.comp t = RingHom.id A)
    (hst : p₀.comp s = p₁.comp t) (hcs : c.comp s = p₁.comp s) (hct : c.comp t = p₀.comp t)
    (hbB : ∀ i, bB i = t (x i)) (bD : letI := p₁.toAlgebra; Module.Basis I B D)
    (hbD : ∀ i, bD i = p₀ (t (x i))) :
    ∃ b : Module.Basis I (s.eqLocus t) A, ∀ i, b i = x i := by
  let : Algebra A B := s.toAlgebra
  have hli : LinearIndependent (s.eqLocus t) x := by
    refine linearIndependent_iff'.2 fun F g hsum i hi ↦ Subtype.ext ?_
    refine linearIndependent_iff'.mp bB.linearIndependent F (fun j ↦ (g j).1) ?_ i hi
    have hst' (z : s.eqLocus t) : t z.1 = s z.1 := z.property.symm
    have hCA (z : s.eqLocus t) : algebraMap (s.eqLocus t) A z = z.1 := rfl
    simpa [map_sum, hbB, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hCA, hst', mul_comm]
      using congrArg t hsum
  have hsp : ⊤ ≤ Submodule.span (s.eqLocus t) (Set.range x) := by
    intro a _
    have hs (r : A) : e (s r) = r := RingHom.congr_fun hes r
    have ht (r : A) : e (t r) = r := RingHom.congr_fun het r
    have ha : a = (bB.repr (t a)).sum fun i ai ↦ ai * x i := by
      simpa [Finsupp.sum, map_sum, hs, ht] using congrArg e (eq_sum_repr s t x bB hbB a)
    rw [ha]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.smul_mem _
      (⟨_, repr_mem_eqLocus s t x bB p₀ p₁ c hst hcs hct hbB bD hbD a i⟩ : s.eqLocus t)
      (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨Module.Basis.mk hli hsp, Module.Basis.mk_apply hli hsp⟩

end EqLocus

/-- A basis transported across a pushout square of commutative rings. -/
private theorem basis_of_ring_pushout
    {A B C D : Type u}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (s : A →+* B) (t : A →+* C) (p : B →+* D) (q : C →+* D)
    (hsq : IsPushout (CommRingCat.ofHom t) (CommRingCat.ofHom s)
      (CommRingCat.ofHom q) (CommRingCat.ofHom p))
    {I : Type z} (b : letI := s.toAlgebra; Module.Basis I A B) :
    ∃ bD : (letI := q.toAlgebra; Module.Basis I C D),
      ∀ i, bD i = p (b i) := by
  let : Algebra A B := s.toAlgebra
  let : Algebra A C := t.toAlgebra
  let : Algebra B D := p.toAlgebra
  let : Algebra C D := q.toAlgebra
  let : Algebra A D := (q.comp t).toAlgebra
  have hcomm : q.comp t = p.comp s :=
    congrArg CommRingCat.Hom.hom hsq.w
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' hcomm
  have : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq' rfl
  have hp : Algebra.IsPushout A C B D :=
    (CommRingCat.isPushout_iff_isPushout).mp hsq
  let e : C ⊗[A] B ≃ₐ[C] D := Algebra.IsPushout.equiv A C B D
  refine ⟨(Algebra.TensorProduct.basis C b).map e.toLinearEquiv, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  refine (Algebra.IsPushout.equiv_tmul A C B D 1 (b i)).trans ?_
  rw [map_one, one_mul, RingHom.algebraMap_toAlgebra]

/-- A section of a morphism of schemes splits the induced map on global functions. -/
theorem appTop_comp_of_section {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : g ≫ f = 𝟙 Y) : g.appTop.hom.comp f.appTop.hom = RingHom.id Γ(Y, ⊤) := by
  ext x
  simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.hom_comp,
    CommRingCat.hom_id, RingHom.comp_apply, RingHom.id_apply] using
    congrArg (fun k : Y ⟶ Y ↦ k.appTop.hom x) h

/-- A commuting square in `Over S` induces a commuting square of global-function rings. -/
theorem over_appTop_comp_eq {S : Scheme.{u}} {X Y Y' Z : Over S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z)
    (h : f ≫ g = f' ≫ g') :
    (f.left.appTop.hom).comp g.left.appTop.hom =
      (f'.left.appTop.hom).comp g'.left.appTop.hom := by
  simpa only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
    congrArg (fun m : X.left ⟶ Z.left ↦ m.appTop.hom) (congrArg Over.Hom.left h)

/-- A family of functions on the objects whose pullbacks along the target are a basis of the arrow
ring over the object ring along the source is a basis of the object ring over the invariant ring. -/
@[stacks 03C8 "the basis over invariant functions"]
theorem basis_over_invariantRing {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    {I : Type v} (x : I → Γ(G.objects.left, ⊤))
    (h : letI := (sourceMap G).toAlgebra
      ∃ b : Module.Basis I Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤),
        ∀ i, b i = targetMap G (x i)) :
    ∃ b : Module.Basis I (invariantRing G) Γ(G.objects.left, ⊤), ∀ i, b i = x i := by
  obtain ⟨bB, hbB⟩ := h
  let e : Γ(G.arrows.left, ⊤) →+* Γ(G.objects.left, ⊤) :=
    (Scheme.Γ.map G.identity.left.op).hom
  let p0 : Γ(G.arrows.left, ⊤) →+*
      Γ((pullback G.source G.target).left, ⊤) :=
    (Scheme.Γ.map (pullback.fst G.source G.target).left.op).hom
  let p1 : Γ(G.arrows.left, ⊤) →+*
      Γ((pullback G.source G.target).left, ⊤) :=
    (Scheme.Γ.map (pullback.snd G.source G.target).left.op).hom
  let c : Γ(G.arrows.left, ⊤) →+*
      Γ((pullback G.source G.target).left, ⊤) :=
    (Scheme.Γ.map G.comp.left.op).hom
  obtain ⟨bD, hbD⟩ := basis_of_ring_pushout (sourceMap G) (targetMap G) p0 p1
    (groupoidComposable_isPushout G).flip bB
  exact basis_over_eqLocus_of_groupoid_bases (sourceMap G) (targetMap G) x bB e p0 p1 c
    (appTop_comp_of_section _ _ (DCAG.Groupoids.identity_left_comp_source_left G))
    (appTop_comp_of_section _ _ (DCAG.Groupoids.identity_left_comp_target_left G))
    (over_appTop_comp_eq _ _ _ _ pullback.condition)
    (over_appTop_comp_eq _ _ _ _ G.source_comp)
    (over_appTop_comp_eq _ _ _ _ G.target_comp)
    hbB bD (fun i ↦ by rw [hbD i, hbB i])

/-- If the pullbacks along the target of a family of functions on the objects are a basis of the
arrow ring over the object ring along the source, then `a ⊗ a' ↦ s(a) t(a')` is an isomorphism from
the tensor square of the object ring over the invariant ring to the arrow ring. -/
@[stacks 03C8 "the tensor-product description"]
theorem tensorProduct_equiv_arrowRing {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left]
    {I : Type v} (x : I → Γ(G.objects.left, ⊤))
    (h : letI := (sourceMap G).toAlgebra
      ∃ b : Module.Basis I Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤),
        ∀ i, b i = targetMap G (x i)) :
    let A := Γ(G.objects.left, ⊤)
    let B := Γ(G.arrows.left, ⊤)
    let C := invariantRing G
    ∃ e : RingEquiv (A ⊗[C] A) B,
      ∀ a a', e (a ⊗ₜ[C] a') = sourceMap G a * targetMap G a' := by
  obtain ⟨bA, hbA⟩ := basis_over_invariantRing G x h
  obtain ⟨bB, hbB⟩ := h
  exact tensorProduct_ringEquiv_of_bases (sourceMap G) (targetMap G)
    (RingHom.ext fun c ↦ c.property.symm)
    bA bB (fun i ↦ by rw [hbA i, hbB i])

end AlgebraicGeometry

end

end

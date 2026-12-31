/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/CompleteDevissageSpecTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissage
public import Preliminaries.MoreOnAlgebra.RingEquivTransport

/-!
# Transport of a complete dévissage along isomorphisms

Let `R ≅ R'` and `S ≅ S'` be compatible isomorphisms of rings and let `N ≅ N'` be a compatible
isomorphism of groups. A complete dévissage of `N/S/R` gives one of `N'/S'/R'`.

## Main definitions

* `Module.CompleteDevissage.ofRingEquiv`, `Module.NonemptyCompleteDevissageAt.ofRingEquiv`,
  `Module.CompleteDevissageAt.ofRingEquiv`: the transport.

## Main results

* `AlgebraicGeometry.GeometricallyIrreducible.postcomp`, `PurelyTranscendental.of_ringEquiv_base`,
  `Ideal.Fiber.equivOfRingEquiv`, `Module.support_eq_comap_preimage`,
  `Algebra.relativeDimension_eq_of_ringEquiv`: the conditions of a dévissage under a change of the
  base ring.

## Implementation notes

The stages and the maps between them stay the same; only their structures over `R'` are new.
`Module.CompleteDevissage.ofRingEquiv` is reducible, since instances are searched for on the stages
of its value.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace

universe u u' v v' w w'

/-! ### Finite type and geometric irreducibility under a change of base ring -/

/-- A morphism with geometrically irreducible fibres keeps this property after composition with an
isomorphism of the target. -/
theorem AlgebraicGeometry.GeometricallyIrreducible.postcomp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (e : Y ⟶ Z) [IsIso e] [GeometricallyIrreducible f] :
    GeometricallyIrreducible (f ≫ e) := by
  have h : @GeometricallyIrreducible = geometrically (IrreducibleSpace ·) :=
    GeometricallyIrreducible.eq_geometrically
  have hthis : geometrically (IrreducibleSpace ·) f := h ▸ ‹GeometricallyIrreducible f›
  exact h ▸ MorphismProperty.RespectsIso.postcomp
    (P := geometrically (IrreducibleSpace ·)) e f hthis

/-- For equal primes `I = J` of `B`, the base change of `α` to `κ(I)` is bijective if the one to
`κ(J)` is. -/
theorem bijective_baseChange_congr {B : Type u} [CommRing B] {M : Type w} [AddCommGroup M]
    [Module B M] {n : ℕ} {I J : Ideal B} (hIJ : I = J) (hI : I.IsPrime) (hJ : J.IsPrime)
    (α : (Fin n →₀ B) →ₗ[B] M)
    (h : Function.Bijective (α.baseChange (@Ideal.ResidueField B _ J hJ))) :
    Function.Bijective (α.baseChange (@Ideal.ResidueField B _ I hI)) := by
  subst hIJ
  exact h

/-! ### Pure transcendence under a change of base field -/

/-- Let `ψ : K ≃+* K'` be compatible with maps to a field `L`. If `L` is purely transcendental over
`K`, then it is over `K'`. -/
theorem PurelyTranscendental.of_ringEquiv_base {K : Type u} {K' : Type u'} {L : Type v}
    [Field K] [Field K'] [Field L] [Algebra K L] [Algebra K' L] (psi : K ≃+* K')
    (hpsi : ∀ x : K, algebraMap K' L (psi x) = algebraMap K L x)
    [PurelyTranscendental K L] : PurelyTranscendental K' L := by
  obtain ⟨s, hsi, hsa⟩ := PurelyTranscendental.exists_basis K L
  have hcomp : (algebraMap K' L).comp (psi : K →+* K') = algebraMap K L := RingHom.ext hpsi
  have hrange : Set.range (algebraMap K L) = Set.range (algebraMap K' L) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨psi x, hpsi x⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨psi.symm y, by rw [← hpsi (psi.symm y), psi.apply_symm_apply]⟩
  refine ⟨s, ?_, ?_⟩
  · replace hsi := algebraicIndependent_iff.mp hsi
    refine algebraicIndependent_iff.mpr ?_
    intro q hq
    obtain ⟨p, rfl⟩ := (MvPolynomial.mapEquiv (↥s) psi).surjective q
    rw [MvPolynomial.mapEquiv_apply] at hq ⊢
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← MvPolynomial.aeval_def] at hq
    rw [hsi p hq, map_zero]
  · apply SetLike.coe_injective
    rw [IntermediateField.coe_top, ← IntermediateField.coe_toSubfield,
      IntermediateField.adjoin_toSubfield, ← hrange, ← IntermediateField.adjoin_toSubfield,
      IntermediateField.coe_toSubfield, hsa, IntermediateField.coe_top]

/-! ### The residue field and the fibre ring under a change of base ring -/

/-- The isomorphism of residue fields induced by an isomorphism `eR : R ≃+* R'` of the ambient
rings carrying a prime `p` of `R` to a prime `p'` of `R'`. It is Mathlib's
`Ideal.ResidueField.map`, which is bijective here because `eR` is surjective on stalks. -/
noncomputable def Ideal.residueFieldRingEquivOfRingEquiv {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] (eR : R ≃+* R') (p : Ideal R) [p.IsPrime]
    (p' : Ideal R') [p'.IsPrime] (hp : p = p'.comap eR.toRingHom) :
    p.ResidueField ≃+* p'.ResidueField :=
  RingEquiv.ofBijective (Ideal.ResidueField.map p p' eR.toRingHom hp)
    (eR.surjectiveOnStalks.residueFieldMap_bijective p p' hp)

/-- `Ideal.residueFieldRingEquivOfRingEquiv` commutes with the two structure maps. -/
@[simp]
lemma Ideal.residueFieldRingEquivOfRingEquiv_algebraMap {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] (eR : R ≃+* R') (p : Ideal R) [p.IsPrime]
    (p' : Ideal R') [p'.IsPrime] (hp : p = p'.comap eR.toRingHom) (r : R) :
    Ideal.residueFieldRingEquivOfRingEquiv eR p p' hp (algebraMap R p.ResidueField r)
      = algebraMap R' p'.ResidueField (eR r) :=
  Ideal.ResidueField.map_algebraMap p p' eR.toRingHom hp r

/-- The isomorphism `κ(p) ⊗[R] B ≃ κ(p') ⊗[R'] B` for an isomorphism `R ≃+* R'` that is compatible
with the maps to `B` and carries `p` to `p'`. -/
noncomputable def Ideal.Fiber.equivOfRingEquiv {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ r : R, algebraMap R' B (eR r) = algebraMap R B r)
    (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] (hp : p = p'.comap eR.toRingHom) :
    p.Fiber B ≃+* p'.Fiber B :=
  letI : Algebra R R' := eR.toRingHom.toAlgebra
  haveI : IsScalarTower R R' B := .of_algebraMap_eq fun r ↦ (hmap r).symm
  haveI : TensorProduct.CompatibleSMul R R' p'.ResidueField B :=
    .of_algebraMap_surjective _ _ eR.surjective
  let e : p.ResidueField ≃ₐ[R] p'.ResidueField :=
    .ofRingEquiv (f := Ideal.residueFieldRingEquivOfRingEquiv eR p p' hp)
      (Ideal.residueFieldRingEquivOfRingEquiv_algebraMap eR p p' hp)
  (Algebra.TensorProduct.congr e .refl).toRingEquiv.trans
    (Algebra.TensorProduct.equivOfCompatibleSMul R' R R p'.ResidueField B).toRingEquiv

/-- `Ideal.Fiber.equivOfRingEquiv` on a generator. -/
@[simp]
lemma Ideal.Fiber.equivOfRingEquiv_tmul {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ r : R, algebraMap R' B (eR r) = algebraMap R B r)
    (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] (hp : p = p'.comap eR.toRingHom)
    (x : p.ResidueField) (b : B) :
    Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp (x ⊗ₜ[R] b)
      = (Ideal.residueFieldRingEquivOfRingEquiv eR p p' hp x) ⊗ₜ[R'] b :=
  rfl

/-- `Ideal.Fiber.equivOfRingEquiv` is the identity on the image of the algebra, so it is an
isomorphism of `B`-algebras for the `Algebra.TensorProduct.rightAlgebra` structures. -/
lemma Ideal.Fiber.equivOfRingEquiv_includeRight {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ r : R, algebraMap R' B (eR r) = algebraMap R B r)
    (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] (hp : p = p'.comap eR.toRingHom)
    (b : B) :
    Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp
        (Algebra.TensorProduct.includeRight (R := R) (A := p.ResidueField) b)
      = Algebra.TensorProduct.includeRight (R := R') (A := p'.ResidueField) b := by
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    Ideal.Fiber.equivOfRingEquiv_tmul, map_one]

/-! ### The fibre module under a change of base ring -/

/-- An isomorphism of `B`-algebras, presented as a ring isomorphism commuting with the two
structure maps, read as a `B`-linear equivalence. -/
noncomputable def RingEquiv.toLinearEquivOfAlgebraMap {B : Type u} [CommRing B]
    {T : Type v} [CommRing T] [Algebra B T] {T' : Type v'} [CommRing T'] [Algebra B T']
    (Φ : T ≃+* T') (hΦ : ∀ b : B, Φ (algebraMap B T b) = algebraMap B T' b) : T ≃ₗ[B] T' :=
  AddEquiv.toLinearEquiv Φ.toAddEquiv fun b t ↦ by
    change Φ (b • t) = b • Φ t
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hΦ]

/-- Tensoring an isomorphism of `B`-algebras with a `B`-module. This is how the fibre module of a
complete dévissage, `κ(p) ⊗[R] B ⊗[B] M`, follows the fibre ring across a change of base ring. -/
noncomputable def TensorProduct.congrRingEquiv {B : Type u} [CommRing B] {T : Type v}
    [CommRing T] [Algebra B T] {T' : Type v'} [CommRing T'] [Algebra B T'] (Φ : T ≃+* T')
    (hΦ : ∀ b : B, Φ (algebraMap B T b) = algebraMap B T' b) (M : Type w) [AddCommGroup M]
    [Module B M] : TensorProduct B T M ≃+ TensorProduct B T' M :=
  (TensorProduct.congr (Φ.toLinearEquivOfAlgebraMap hΦ) (LinearEquiv.refl B M)).toAddEquiv

/-- `TensorProduct.congrRingEquiv` on a generator. -/
@[simp]
lemma TensorProduct.congrRingEquiv_tmul {B : Type u} [CommRing B] {T : Type v}
    [CommRing T] [Algebra B T] {T' : Type v'} [CommRing T'] [Algebra B T'] (Φ : T ≃+* T')
    (hΦ : ∀ b : B, Φ (algebraMap B T b) = algebraMap B T' b) (M : Type w) [AddCommGroup M]
    [Module B M] (t : T) (m : M) :
    TensorProduct.congrRingEquiv Φ hΦ M (t ⊗ₜ[B] m) = Φ t ⊗ₜ[B] m := rfl

/-- `TensorProduct.congrRingEquiv` is semilinear over `Φ`: this is the compatibility that
`Module.support_eq_comap_preimage` and `topologicalKrullDimAt_support_eq` consume, and which
neither `TensorProduct.congr` nor `LinearEquiv` states, both being linear over `B` alone. -/
lemma TensorProduct.congrRingEquiv_smul {B : Type u} [CommRing B] {T : Type v}
    [CommRing T] [Algebra B T] {T' : Type v'} [CommRing T'] [Algebra B T'] (Φ : T ≃+* T')
    (hΦ : ∀ b : B, Φ (algebraMap B T b) = algebraMap B T' b) (M : Type w) [AddCommGroup M]
    [Module B M] (t : T) (x : TensorProduct B T M) :
    TensorProduct.congrRingEquiv Φ hΦ M (t • x)
      = Φ t • TensorProduct.congrRingEquiv Φ hΦ M x := by
  induction x using TensorProduct.inductionOn with
  | tmul t₀ m =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congrRingEquiv_tmul,
        TensorProduct.congrRingEquiv_tmul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-! ### Support and local dimension under a change of base ring -/

/-- The Krull dimension of a subspace at a point does not depend on which of two equal
descriptions of the subspace is used. -/
theorem topologicalKrullDimAt_congr_set {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s = t) (x : X) (hs : x ∈ s) (ht : x ∈ t) :
    topologicalKrullDimAt ↥s ⟨x, hs⟩ = topologicalKrullDimAt ↥t ⟨x, ht⟩ := by
  subst h
  rfl

/-- Let `e : T ≃+* T'` and `g : M ≃+ M'` satisfy `g (t • m) = e t • g m`. Then the support of `M'`
is the preimage of the support of `M`. -/
theorem Module.support_eq_comap_preimage {T : Type u} [CommRing T] {T' : Type u'}
    [CommRing T'] (e : T ≃+* T') {M : Type v} [AddCommGroup M] [Module T M] {M' : Type v'}
    [AddCommGroup M'] [Module T' M'] (g : M ≃+ M')
    (hg : ∀ (t : T) (m : M), g (t • m) = e t • g m) :
    Module.support T' M' = PrimeSpectrum.comap e.toRingHom ⁻¹' Module.support T M := by
  ext p'
  rw [Set.mem_preimage, ← not_iff_not, Module.notMem_support_iff', Module.notMem_support_iff']
  have hiff : ∀ t : T, t ∈ (PrimeSpectrum.comap e.toRingHom p').asIdeal ↔ e t ∈ p'.asIdeal :=
    fun _ ↦ Iff.rfl
  constructor
  · intro h m
    obtain ⟨t', ht', hm⟩ := h (g m)
    refine ⟨e.symm t', fun hmem ↦ ht' ?_, g.injective ?_⟩
    · rwa [hiff, e.apply_symm_apply] at hmem
    · rw [hg, e.apply_symm_apply, hm, map_zero]
  · intro h m'
    obtain ⟨t, ht, hm⟩ := h (g.symm m')
    refine ⟨e t, fun hmem ↦ ht ((hiff t).mpr hmem), ?_⟩
    have hz := congrArg g hm
    rwa [hg, g.apply_symm_apply, map_zero] at hz

/-- `PrimeSpectrum.homeomorphOfRingEquiv` restricts to a homeomorphism of the two supports by
`Module.support_eq_comap_preimage`, and the dimension at a point is a homeomorphism invariant. -/
theorem topologicalKrullDimAt_support_eq {T : Type u} [CommRing T] {T' : Type u'}
    [CommRing T'] (e : T ≃+* T') {M : Type v} [AddCommGroup M] [Module T M] {M' : Type v'}
    [AddCommGroup M'] [Module T' M'] (g : M ≃+ M')
    (hg : ∀ (t : T) (m : M), g (t • m) = e t • g m)
    {p : PrimeSpectrum T} (hp : p ∈ Module.support T M)
    {p' : PrimeSpectrum T'} (hp' : p' ∈ Module.support T' M')
    (hpp' : PrimeSpectrum.comap e.toRingHom p' = p) :
    topologicalKrullDimAt ↥(Module.support T M) ⟨p, hp⟩
      = topologicalKrullDimAt ↥(Module.support T' M') ⟨p', hp'⟩ := by
  have hset := Module.support_eq_comap_preimage e g hg
  have hcancel : ∀ x : PrimeSpectrum T,
      PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap e.symm.toRingHom x) = x :=
    fun x ↦ (PrimeSpectrum.homeomorphOfRingEquiv e).symm_apply_apply x
  have hcond : ∀ x : PrimeSpectrum T,
      x ∈ Module.support T M ↔
        (PrimeSpectrum.homeomorphOfRingEquiv e x) ∈ Module.support T' M' := by
    intro x
    rw [hset, Set.mem_preimage]
    exact (iff_of_eq (congrArg _ (hcancel x))).symm
  have hpt : PrimeSpectrum.homeomorphOfRingEquiv e p = p' := by
    have hinj : Function.Injective (PrimeSpectrum.comap e.toRingHom) :=
      (PrimeSpectrum.homeomorphOfRingEquiv e).symm.injective
    exact hinj ((hcancel p).trans hpp'.symm)
  rw [topologicalKrullDimAt_eq_of_homeomorph
    (Homeomorph.subtype (PrimeSpectrum.homeomorphOfRingEquiv e) hcond) ⟨p, hp⟩]
  congr 1
  exact Subtype.ext hpt

/-! ### Relative dimension under a change of base ring -/

/-- The fibre of `Spec B → Spec R'` over `p'` is the fibre of `Spec B → Spec R` over the
contracted prime. -/
private theorem preimage_singleton_comap_eq {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ x : R, algebraMap R' B (eR x) = algebraMap R B x)
    (p' : PrimeSpectrum R') :
    PrimeSpectrum.comap (algebraMap R' B) ⁻¹' {p'}
      = PrimeSpectrum.comap (algebraMap R B) ⁻¹' {PrimeSpectrum.comap eR.toRingHom p'} := by
  have h1 : (algebraMap R' B).comp eR.toRingHom = algebraMap R B := RingHom.ext hmap
  have hinj := PrimeSpectrum.comap_injective_of_surjective eR.toRingHom eR.surjective
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← h1, PrimeSpectrum.comap_comp_apply]
  exact ⟨fun h ↦ congrArg _ h, fun h ↦ hinj h⟩

/-- The relative dimension of `B` at a prime does not change when the base ring is replaced by an
isomorphic one. -/
theorem Algebra.relativeDimensionAt_eq_of_ringEquiv {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ x : R, algebraMap R' B (eR x) = algebraMap R B x)
    (q : Ideal B) [q.IsPrime] :
    Algebra.relativeDimensionAt R' q = Algebra.relativeDimensionAt R q := by
  have hset := preimage_singleton_comap_eq eR hmap
    (PrimeSpectrum.comap (algebraMap R' B) ⟨q, ‹_›⟩)
  rw [← PrimeSpectrum.comap_comp_apply, (RingHom.ext hmap : (algebraMap R' B).comp eR.toRingHom
    = algebraMap R B)] at hset
  exact topologicalKrullDimAt_congr_set hset _ rfl rfl

/-- The relative dimension is unchanged by a change of base ring along an isomorphism, being the
supremum of `Algebra.relativeDimensionAt R' q` over the primes `q` of `B`, which does not move. -/
theorem Algebra.relativeDimension_eq_of_ringEquiv {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ x : R, algebraMap R' B (eR x) = algebraMap R B x) :
    Algebra.relativeDimension R' B = Algebra.relativeDimension R B :=
  iSup_congr fun Q ↦ Algebra.relativeDimensionAt_eq_of_ringEquiv eR hmap Q.asIdeal

/-! ### The fibre support of a complete dévissage under a change of base ring -/

section Fiber

variable {R : Type u} [CommRing R] {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B]
  [Algebra R B] [Algebra R' B] (eR : R ≃+* R')
  (hmap : ∀ x : R, algebraMap R' B (eR x) = algebraMap R B x)
  (p : Ideal R) [p.IsPrime] (p' : Ideal R') [p'.IsPrime] (hp : p = p'.comap eR.toRingHom)

/-- The isomorphism `Ideal.Fiber.equivOfRingEquiv` of the fibre rings carries the point of a
prime `lp` of `B` to the point of `lp`. -/
theorem PrimeSpectrum.comap_fiberEquivOfRingEquiv (lp : Ideal B) (hlp : lp ∈ p.primesOver B)
    (hlp' : lp ∈ p'.primesOver B) :
    PrimeSpectrum.comap (Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp).toRingHom
        (PrimeSpectrum.primesOverOrderIsoFiber R' B p' ⟨lp, hlp'⟩)
      = PrimeSpectrum.primesOverOrderIsoFiber R B p ⟨lp, hlp⟩ := by
  set Φ := Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp with hΦdef
  set iso := PrimeSpectrum.primesOverOrderIsoFiber R B p with hiso
  set iso' := PrimeSpectrum.primesOverOrderIsoFiber R' B p' with hiso'
  have key : ((iso.symm (PrimeSpectrum.comap Φ.toRingHom (iso' ⟨lp, hlp'⟩))) : Ideal B) = lp := by
    have hrhs : ((iso'.symm (iso' ⟨lp, hlp'⟩)) : Ideal B) = lp := by
      rw [iso'.symm_apply_apply]
    refine Eq.trans (Ideal.ext fun x ↦ ?_) hrhs
    change Φ (Algebra.TensorProduct.includeRight x) ∈ (iso' ⟨lp, hlp'⟩).asIdeal ↔ _
    rw [hΦdef, Ideal.Fiber.equivOfRingEquiv_includeRight]
    exact Iff.rfl
  have hsub : iso.symm (PrimeSpectrum.comap Φ.toRingHom (iso' ⟨lp, hlp'⟩)) = ⟨lp, hlp⟩ :=
    Subtype.ext key
  have hmain := congrArg iso hsub
  rwa [iso.apply_symm_apply] at hmain

include eR hmap hp in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The point of the fibre belongs to the support of the fibre module for `p` if and only if it does
for `p'`, by `Module.support_eq_comap_preimage` along `Ideal.Fiber.equivOfRingEquiv`. -/
theorem mem_support_fiber_iff (M : Type w) [AddCommGroup M] [Module B M] (lp : Ideal B)
    (hlp : lp ∈ p.primesOver B) (hlp' : lp ∈ p'.primesOver B) :
    PrimeSpectrum.primesOverOrderIsoFiber R B p ⟨lp, hlp⟩ ∈
        Module.support (p.Fiber B) (TensorProduct B (p.Fiber B) M) ↔
      PrimeSpectrum.primesOverOrderIsoFiber R' B p' ⟨lp, hlp'⟩ ∈
        Module.support (p'.Fiber B) (TensorProduct B (p'.Fiber B) M) := by
  have hΦ : ∀ b : B, Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp
      (algebraMap B (p.Fiber B) b) = algebraMap B (p'.Fiber B) b := fun b ↦
    Ideal.Fiber.equivOfRingEquiv_includeRight eR hmap p p' hp b
  rw [Module.support_eq_comap_preimage (Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp)
      (TensorProduct.congrRingEquiv _ hΦ M) (TensorProduct.congrRingEquiv_smul _ hΦ M),
    Set.mem_preimage, PrimeSpectrum.comap_fiberEquivOfRingEquiv eR hmap p p' hp lp hlp hlp']

include eR hmap hp in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The local dimension of the support of the fibre module at the point of the fibre is the same for
`p` and for `p'`. -/
theorem topologicalKrullDimAt_support_fiber_eq (M : Type w) [AddCommGroup M] [Module B M]
    (lp : Ideal B) (hlp : lp ∈ p.primesOver B) (hlp' : lp ∈ p'.primesOver B)
    (hmem : PrimeSpectrum.primesOverOrderIsoFiber R B p ⟨lp, hlp⟩ ∈
      Module.support (p.Fiber B) (TensorProduct B (p.Fiber B) M))
    (hmem' : PrimeSpectrum.primesOverOrderIsoFiber R' B p' ⟨lp, hlp'⟩ ∈
      Module.support (p'.Fiber B) (TensorProduct B (p'.Fiber B) M)) :
    topologicalKrullDimAt ↥(Module.support (p.Fiber B) (TensorProduct B (p.Fiber B) M))
        ⟨PrimeSpectrum.primesOverOrderIsoFiber R B p ⟨lp, hlp⟩, hmem⟩
      = topologicalKrullDimAt ↥(Module.support (p'.Fiber B) (TensorProduct B (p'.Fiber B) M))
        ⟨PrimeSpectrum.primesOverOrderIsoFiber R' B p' ⟨lp, hlp'⟩, hmem'⟩ := by
  have hΦ : ∀ b : B, Ideal.Fiber.equivOfRingEquiv eR hmap p p' hp
      (algebraMap B (p.Fiber B) b) = algebraMap B (p'.Fiber B) b := fun b ↦
    Ideal.Fiber.equivOfRingEquiv_includeRight eR hmap p p' hp b
  exact topologicalKrullDimAt_support_eq _ (TensorProduct.congrRingEquiv _ hΦ M)
    (TensorProduct.congrRingEquiv_smul _ hΦ M) hmem hmem'
    (PrimeSpectrum.comap_fiberEquivOfRingEquiv eR hmap p p' hp lp hlp hlp')

end Fiber

/-! ### The transport of a complete dévissage -/

/-- The fibres of `Spec` of a ring map stay geometrically irreducible after composition with an
isomorphism onto its source. -/
theorem AlgebraicGeometry.GeometricallyIrreducible.spec_comp_ringEquiv {R R' B : Type u}
    [CommRing R] [CommRing R'] [CommRing B] (e : R' ≃+* R) (f : R →+* B)
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom f))] :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (f.comp e.toRingHom))) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  exact GeometricallyIrreducible.postcomp _ _

/-- The inverse of an isomorphism of modules that is semilinear over a ring isomorphism is
semilinear over the inverse. -/
theorem AddEquiv.symm_smul_of_smul {S S' N N' : Type*} [CommRing S] [CommRing S'] [AddCommGroup N]
    [Module S N] [AddCommGroup N'] [Module S' N'] (eN : N ≃+ N') (eS : S ≃+* S')
    (h : ∀ (s : S) (n : N), eN (s • n) = eS s • eN n) (c : S') (x : N') :
    eN.symm (c • x) = eS.symm c • eN.symm x :=
  eN.injective (by rw [h, eN.apply_symm_apply, eN.apply_symm_apply, eS.apply_symm_apply])

/-- The inverses of compatible ring isomorphisms are compatible. -/
theorem RingEquiv.symm_algebraMap {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing S'] [Algebra R S] [Algebra R' S'] (eS : S ≃+* S') (eR : R ≃+* R')
    (h : ∀ x : R, algebraMap R' S' (eR x) = eS (algebraMap R S x)) (y : R') :
    eS.symm (algebraMap R' S' y) = algebraMap R S (eR.symm y) := by
  rw [eS.symm_apply_eq, ← h, eR.apply_symm_apply]

/-- Pulling an ideal back along an isomorphism and its inverse gives the ideal. -/
theorem Ideal.comap_symm_comap {S S' : Type*} [CommRing S] [CommRing S'] (e : S ≃+* S')
    (I : Ideal S') : (I.comap e.toRingHom).comap e.symm.toRingHom = I :=
  (Ideal.comap_symm e).trans (Ideal.map_comap_eq_self_of_equiv e I)

/-- Primes that correspond under compatible isomorphisms lie over corresponding primes. -/
theorem Ideal.under_eq_comap_of_ringEquiv {R R' S S' : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S'] (eR : R ≃+* R') (eS : S ≃+* S')
    (h : ∀ x : R, algebraMap R' S' (eR x) = eS (algebraMap R S x)) {q : Ideal S} {q' : Ideal S'}
    (hq : q = q'.comap eS.toRingHom) : q.under R = (q'.under R').comap eR.toRingHom := by
  rw [hq, Ideal.under, Ideal.under, Ideal.comap_comap, Ideal.comap_comap]
  exact congrArg q'.comap (RingHom.ext h).symm

/-- A prime of `B` over `p` lies over the prime `p'` that corresponds to `p`. -/
theorem Ideal.LiesOver.of_ringEquiv {R : Type u} [CommRing R] {R' : Type u'} [CommRing R']
    {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B] (eR : R ≃+* R')
    (hmap : ∀ x : R, algebraMap R' B (eR x) = algebraMap R B x) {p : Ideal R} {p' : Ideal R'}
    (hp : p = p'.comap eR.toRingHom) (P : Ideal B) [P.LiesOver p] : P.LiesOver p' := by
  refine ⟨Ideal.comap_injective_of_surjective eR.toRingHom eR.surjective ?_⟩
  rw [← hp, P.over_def p, Ideal.under, Ideal.under, Ideal.comap_comap]
  exact congrArg P.comap (RingHom.ext hmap).symm

/-- If `κ(P)` is purely transcendental over `κ(p)`, then it is over `κ(p')`. -/
theorem PurelyTranscendental.residueField_of_ringEquiv {R : Type u} [CommRing R]
    {R' : Type u'} [CommRing R'] {B : Type v} [CommRing B] [Algebra R B] [Algebra R' B]
    (eR : R ≃+* R') (hmap : ∀ x : R, algebraMap R' B (eR x) = algebraMap R B x) {p : Ideal R}
    [p.IsPrime] {p' : Ideal R'} [p'.IsPrime] (hp : p = p'.comap eR.toRingHom) (P : Ideal B)
    [P.IsPrime] (h : p = P.comap (Algebra.ofId R B)) (h' : p' = P.comap (Algebra.ofId R' B))
    (H : letI := (Ideal.ResidueField.mapₐ p P (Algebra.ofId R B) h).toRingHom.toAlgebra
      PurelyTranscendental p.ResidueField P.ResidueField) :
    letI := (Ideal.ResidueField.mapₐ p' P (Algebra.ofId R' B) h').toRingHom.toAlgebra
    PurelyTranscendental p'.ResidueField P.ResidueField := by
  let f := (Ideal.ResidueField.mapₐ p P (Algebra.ofId R B) h).toRingHom
  let f' := (Ideal.ResidueField.mapₐ p' P (Algebra.ofId R' B) h').toRingHom
  let e := Ideal.residueFieldRingEquivOfRingEquiv eR p p' hp
  have hf : f'.comp e.toRingHom = f := by
    refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun y ↦ ?_)
    refine (congrArg f' (Ideal.residueFieldRingEquivOfRingEquiv_algebraMap eR p p' hp y)).trans ?_
    refine (Ideal.ResidueField.map_algebraMap p' P (Algebra.ofId R' B).toRingHom h' (eR y)).trans ?_
    exact (congrArg (algebraMap B P.ResidueField) (hmap y)).trans
      (Ideal.ResidueField.map_algebraMap p P (Algebra.ofId R B).toRingHom h y).symm
  let := f.toAlgebra
  let := f'.toAlgebra
  exact .of_ringEquiv_base e (RingHom.congr_fun hf)

namespace Module

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {R' : Type u} {S' : Type v} {N' : Type w} [CommRing R'] [CommRing S'] [Algebra R' S']
  [Algebra.FiniteType R' S'] [AddCommGroup N'] [Module S' N'] [Module.Finite S' N']

/-- Let `eR : R ≃+* R'`, `eS : S ≃+* S'` and `eN : N ≃+ N'` be compatible and let `r'` correspond to
`r`. A complete dévissage of `N/S/R` over `r` gives one of `N'/S'/R'` over `r'` with the same
stages. -/
@[reducible] noncomputable def CompleteDevissage.ofRingEquiv
    (eR : R ≃+* R') (eS : S ≃+* S') (eN : N ≃+ N')
    (halg : ∀ x : R, algebraMap R' S' (eR x) = eS (algebraMap R S x))
    (hsmul : ∀ (s : S) (n : N), eN (s • n) = eS s • eN n)
    {r : Ideal R} [r.IsPrime] {r' : Ideal R'} [r'.IsPrime]
    (hr : r = Ideal.comap eR.toRingHom r')
    (D : CompleteDevissage R S N r) : CompleteDevissage R' S' N' r' := by
  letI instA (i) : Algebra R' (D.A i) := ((algebraMap R (D.A i)).comp eR.symm.toRingHom).toAlgebra
  letI instB (i) : Algebra R' (D.B i) := ((algebraMap R (D.B i)).comp eR.symm.toRingHom).toAlgebra
  letI modB (i) : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
  let toA₀' : S' →ₐ[R'] D.A 0 := AlgHom.mk (D.toA₀.toRingHom.comp eS.symm.toRingHom) fun y ↦
    (congrArg D.toA₀ (eS.symm_algebraMap eR halg y)).trans (D.toA₀.commutes _)
  letI : Module S (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom
  letI : Module S' (D.M 0) := Module.compHom (D.M 0) toA₀'.toRingHom
  have hmapr (i) : Ideal.map (algebraMap R' (D.B i)) r' = Ideal.map (algebraMap R (D.B i)) r :=
    (Ideal.map_map _ _).symm.trans (congrArg _ ((Ideal.map_symm eR).trans hr.symm))
  exact
    { D with
      algebraRA := instA
      algebraRB := instB
      toA₀ := toA₀'
      toLeft := fun i ↦ AlgHom.mk (D.toLeft i).toRingHom fun y ↦ (D.toLeft i).commutes _
      toRight := fun i ↦ AlgHom.mk (D.toRight i).toRingHom fun y ↦ (D.toRight i).commutes _
      initial_surjective := D.initial_surjective.comp eS.symm.surjective
      initial_finitePresentation :=
        RingHom.FinitePresentation.comp D.initial_finitePresentation eS.symm.finitePresentation
      smooth := fun i ↦ RingHom.smooth_algebraMap.mp <|
        RingHom.Smooth.comp (RingHom.Smooth.of_bijective eR.symm.bijective)
          (RingHom.smooth_algebraMap.mpr (D.smooth i))
      geometricallyIrreducibleFibers := fun i ↦
        GeometricallyIrreducible.spec_comp_ringEquiv eR.symm (algebraMap R (D.B i))
      initialEquiv := AddEquiv.toLinearEquiv (eN.symm.trans D.initialEquiv.toAddEquiv) fun c x ↦
        (congrArg D.initialEquiv (eN.symm_smul_of_smul eS hsmul c x)).trans
          (D.initialEquiv.map_smul _ _)
      map_isPrime := fun i ↦ (hmapr i).symm ▸ D.map_isPrime i
      fiber_bijective := fun i ↦ bijective_baseChange_congr (hmapr i) _ (D.map_isPrime i) _
        (D.fiber_bijective i) }

/-- Let `eR : R ≃+* R'`, `eS : S ≃+* S'` and `eN : N ≃+ N'` be compatible and let `q'` correspond to
`q`. A nonempty complete dévissage of `N/S/R` at `q` gives one of `N'/S'/R'` at `q'` with the same
stages and primes. -/
noncomputable def NonemptyCompleteDevissageAt.ofRingEquiv
    (eR : R ≃+* R') (eS : S ≃+* S') (eN : N ≃+ N')
    (halg : ∀ x : R, algebraMap R' S' (eR x) = eS (algebraMap R S x))
    (hsmul : ∀ (s : S) (n : N), eN (s • n) = eS s • eN n)
    {q : Ideal S} [q.IsPrime] {q' : Ideal S'} [q'.IsPrime]
    (hq : q = Ideal.comap eS.toRingHom q')
    (D : NonemptyCompleteDevissageAt R S N q) :
    NonemptyCompleteDevissageAt R' S' N' q' := by
  have hr : q.under R = Ideal.comap eR.toRingHom (q'.under R') :=
    Ideal.under_eq_comap_of_ringEquiv eR eS halg hq
  let C := D.toCompleteDevissage
  let Dc := C.ofRingEquiv eR eS eN halg hsmul hr
  letI modB (i : Fin (C.stepCount + 1)) : Module (C.B i) (C.M i) :=
    Module.compHom (C.M i) (C.toLeft i).toRingHom
  letI algR' (i : Fin (C.stepCount + 1)) : Algebra R' (C.B i) :=
    inferInstanceAs (Algebra R' (Dc.B i))
  have hBmap (i) (x : R) : algebraMap R' (C.B i) (eR x) = algebraMap R (C.B i) x :=
    congrArg (algebraMap R (C.B i)) (eR.symm_apply_apply x)
  have hover (i) : (D.lowerPrime i).LiesOver (q'.under R') :=
    have := D.lowerPrime_liesOver i
    Ideal.LiesOver.of_ringEquiv eR (hBmap i) hr _
  have hp (i) := D.lowerPrime_isPrime i
  exact
    { D with
      toCompleteDevissage := Dc
      lowerPrime_liesOver := hover
      residueField_purelyTranscendental := fun i ↦
        PurelyTranscendental.residueField_of_ringEquiv eR (hBmap i) hr (D.lowerPrime i)
          (D.lowerPrime_liesOver i).over (hover i).over (D.residueField_purelyTranscendental i)
      initial_under := (Ideal.comap_comap _ _).symm.trans <| (congrArg (Ideal.comap _)
        (D.initial_under.trans hq)).trans (Ideal.comap_symm_comap eS q')
      lowerPrime_mem_fiberSupport := fun i ↦ (mem_support_fiber_iff eR (hBmap i) _ _ hr (C.M i) _
        ⟨hp i, D.lowerPrime_liesOver i⟩ ⟨hp i, hover i⟩).mp (D.lowerPrime_mem_fiberSupport i)
      relativeDimension_eq_support := fun i ↦
        ((Algebra.relativeDimension_eq_of_ringEquiv eR (hBmap i)).trans
          (D.relativeDimension_eq_support i)).trans
        (topologicalKrullDimAt_support_fiber_eq eR (hBmap i) _ _ hr (C.M i) _
          ⟨hp i, D.lowerPrime_liesOver i⟩ ⟨hp i, hover i⟩ _ _) }

/-- The empty dévissage transports because `eN` carries a zero module to a zero module; the nonempty
one is `Module.NonemptyCompleteDevissageAt.ofRingEquiv`. -/
noncomputable def CompleteDevissageAt.ofRingEquiv
    (eR : R ≃+* R') (eS : S ≃+* S') (eN : N ≃+ N')
    (halg : ∀ x : R, algebraMap R' S' (eR x) = eS (algebraMap R S x))
    (hsmul : ∀ (s : S) (n : N), eN (s • n) = eS s • eN n)
    {q : Ideal S} [q.IsPrime] {q' : Ideal S'} [q'.IsPrime]
    (hq : q = Ideal.comap eS.toRingHom q')
    (D : CompleteDevissageAt R S N q) : CompleteDevissageAt R' S' N' q' :=
  match D with
  | .empty hz => .empty (by have := hz; exact Function.Injective.subsingleton eN.symm.injective)
  | .nonempty data => .nonempty (data.ofRingEquiv eR eS eN halg hsmul hq)

/-- The existence of a complete dévissage at a prime is invariant under isomorphisms of `R`, `S` and
`N`. -/
theorem nonempty_completeDevissageAt_ofRingEquiv
    (eR : R ≃+* R') (eS : S ≃+* S') (eN : N ≃+ N')
    (halg : ∀ x : R, algebraMap R' S' (eR x) = eS (algebraMap R S x))
    (hsmul : ∀ (s : S) (n : N), eN (s • n) = eS s • eN n)
    {q : Ideal S} [q.IsPrime] {q' : Ideal S'} [q'.IsPrime]
    (hq : q = Ideal.comap eS.toRingHom q')
    (h : Nonempty (CompleteDevissageAt R S N q)) :
    Nonempty (CompleteDevissageAt R' S' N' q') :=
  h.elim fun D ↦ ⟨D.ofRingEquiv eR eS eN halg hsmul hq⟩

end Module

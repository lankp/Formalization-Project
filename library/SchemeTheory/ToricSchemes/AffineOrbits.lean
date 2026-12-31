/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.GroupoidSchemes.ProductOfPoints.Defs
public import SchemeTheory.ToricSchemes.LimitPoint
public import SchemeTheory.ToricSchemes.RayGenerator
import Mathlib.RingTheory.PowerSeries.Order
import Preliminaries.CommutativeAlgebra.PowerSeries.Point
import SchemeTheory.ToricSchemes.DualConeRing
import SchemeTheory.ToricSchemes.MonoidRing

/-!
# The orbits of an affine toric variety

Let `σ` be a rational cone and `k` an algebraically closed field.  Every orbit of the torus on the
affine toric variety of `σ` contains exactly one point of the form $λ_a(0)$ with a lattice point `a`
of `σ`.  So the orbits correspond to the faces of `σ`, and an orbit lies in the closure of another
exactly if its face contains the other face.

## Main definitions

* `DCAG.Toric.faceOrbit`: the orbit of a face.

## Main results

* `DCAG.Toric.existsUnique_limitPoint_mem`: the point $λ_a(0)$ of an orbit.
* `DCAG.Toric.bijOn_faceOrbit`: the orbits are those of the faces.
* `DCAG.Toric.le_iff_faceOrbit_subset_closure`: the closures of the orbits.
* `DCAG.Toric.exists_apply_ne_zero_iff_orbit_subset_closure`: the points whose orbit has a given
  orbit in its closure are those where a character does not vanish.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1.

## Tags

toric variety, orbit, face, one-parameter subgroup
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct Polynomial PowerSeries

universe u v

namespace DCAG.Toric

section Extension

variable {M : Type*} [AddCommGroup M] {S : AddSubmonoid M} {G : Type*} [AddCommGroup G]

/-- A homomorphism from a submonoid `S` of `M` to a group extends to `M` if every element of `M` is
a difference of elements of `S`. -/
private theorem exists_addMonoidHom_eq (hS : ∀ m : M, ∃ a ∈ S, m + a ∈ S) (f : S →+ G) :
    ∃ F : M →+ G, ∀ s : S, F s = f s := by
  choose a ha hb using hS
  have key (m : M) (c d : S) (h : (d : M) = m + c) : f ⟨_, hb m⟩ - f ⟨_, ha m⟩ = f d - f c := by
    rw [sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]
    refine congrArg f (Subtype.ext ?_)
    simp only [AddSubmonoid.coe_add, h]
    abel
  refine ⟨AddMonoidHom.mk' (fun m ↦ f ⟨_, hb m⟩ - f ⟨_, ha m⟩) fun m n ↦ ?_, fun s ↦ ?_⟩
  · rw [key (m + n) (⟨_, ha m⟩ + ⟨_, ha n⟩) (⟨_, hb m⟩ + ⟨_, hb n⟩)
      (by simp only [AddMemClass.mk_add_mk]; abel), map_add, map_add]
    abel
  · exact (key s 0 s (by simp)).trans (by simp)

end Extension

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} {a b : Module.Dual ℤ M}

variable (k σ) in
/-- The action of the split torus on the affine toric variety of the cone `σ`. -/
noncomputable abbrev coneAction : ModObj (splitTorus k M) (monoidScheme k (dualMonoid σ)) :=
  monoidSchemeAction k (dualMonoid σ).subtype

attribute [local instance] coneAction

/-- A homomorphism from a monoid `S` to the nonzero power series is a product of $t^{n(m)}$ and
units `u_m`.  The exponents and the constant terms of the units are homomorphisms. -/
private theorem exists_constantCoeff_eq_mul_zero_pow {S : Type*} [AddCommMonoid S]
    (f : Multiplicative S →* k⟦X⟧)
    (hf : ∀ m, f m ≠ 0) : ∃ (n : S →+ ℕ) (c : S →+ Additive kˣ), ∀ m,
      PowerSeries.constantCoeff (f (.ofAdd m)) =
        ((c m).toMul : k) * 0 ^ n m := by
  have hc (m) : PowerSeries.constantCoeff (f m).divXPowOrder ≠ 0 := by
    simpa [PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff] using hf m
  let c : Multiplicative S →* k :=
    (PowerSeries.constantCoeff.toMonoidHom.comp PowerSeries.divXPowOrderHom).comp f
  refine ⟨{ toFun m := (f (.ofAdd m)).order.toNat, map_zero' := by simp, map_add' m n := ?_ },
    MonoidHom.toAdditiveRight (Units.liftRight c (fun m ↦ Units.mk0 _ (hc m)) fun m ↦ rfl),
    fun m ↦ ?_⟩
  · have h1 (m) : (f m).order ≠ ⊤ := PowerSeries.order_eq_top.not.2 (hf m)
    rw [ofAdd_add, map_mul, PowerSeries.order_mul, ENat.toNat_add (h1 _) (h1 _)]
  · change _ = PowerSeries.constantCoeff (f (.ofAdd m)).divXPowOrder *
      0 ^ (f (.ofAdd m)).order.toNat
    conv_lhs => rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f (.ofAdd m))]
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, mul_comm]

/-- Every orbit of the torus contains a point $λ_a(0)$.  For a point `x` there is a morphism from
$\mathrm{Spec}\,k[[t]]$ that maps the closed point to `x` and the generic point to the generic
point; there $χ^m = t^{⟨m, a⟩} u_m$ with units $u_m$, and $x = u(0) λ_a(0)$. -/
theorem exists_mem_orbit_limitPoint [IsAlgClosed k] [Archimedean K] [Module.Free ℤ M]
    [Module.Finite ℤ M] (hσ : IsRationalCone σ)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ)) :
    ∃ (a : Module.Dual ℤ M) (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ),
      x ∈ MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (limitPoint k h) := by
  obtain ⟨s, rfl⟩ := monoidPoint_surjective x
  have := isDomain_addMonoidAlgebra_addSubmonoid (k := k) (dualMonoid σ)
  obtain ⟨t, ht⟩ := hσ.exists_family
  have := finiteType_addMonoidAlgebra k ht
  obtain ⟨τ, hτ, hτs⟩ := (AddMonoidAlgebra.lift k k (dualMonoid σ) s).exists_injective_powerSeries
  obtain ⟨n, c, h⟩ := exists_constantCoeff_eq_mul_zero_pow
    ((τ : _ →* k⟦X⟧).comp (AddMonoidAlgebra.of k (dualMonoid σ))) fun m ↦ by
      exact (map_ne_zero_iff τ hτ).2 (by simp [AddMonoidAlgebra.of])
  have hS (m : M) : ∃ a ∈ dualMonoid σ, m + a ∈ dualMonoid σ := by
    obtain ⟨u, hu⟩ := hσ.nonempty_positiveCharacters
    obtain ⟨b, hb⟩ := hσ.exists_add_nsmul_mem_dualMonoid hu m
    exact ⟨_, nsmul_mem (positiveCharacters_subset_dualMonoid hσ hu) b, hb⟩
  obtain ⟨a, ha⟩ := exists_addMonoidHom_eq hS ((Nat.castAddMonoidHom ℤ).comp n)
  obtain ⟨ν, hν⟩ := exists_addMonoidHom_eq hS c
  have hmem : (1 : K) ⊗ₜ[ℤ] a.toIntLinearMap ∈ σ := hσ.mem_iff.2 fun m hm ↦ by
    simp [show a m = n ⟨m, hm⟩ from ha ⟨m, hm⟩]
  refine ⟨a.toIntLinearMap, hmem,
    torusPoint ((Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft ν)), ?_⟩
  refine (torusPoint_smul_monoidPoint _ _ _).trans (congrArg _ (MonoidHom.ext fun m ↦ ?_))
  have h1 : s (.ofAdd m.toAdd) = _ := (by simpa using hτs (.single m.toAdd 1) :
    PowerSeries.constantCoeff (τ (.single m.toAdd 1)) = s m).symm.trans (h m.toAdd)
  have h2 : (a (m.toAdd : M)).toNat = n m.toAdd := by rw [ha]; exact Int.toNat_natCast _
  refine Eq.trans ?_ h1.symm
  change ((ν (m.toAdd : M)).toMul : k) * 0 ^ (a (m.toAdd : M)).toNat = _
  rw [h2, hν]

/-- The characters `m` that do not vanish at a point of the orbit of $λ_a(0)$ are those with
$⟨m, a⟩ = 0$. -/
theorem apply_ne_zero_iff_of_mem_orbit (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ)
    {s : Multiplicative (dualMonoid σ) →* k} (hs : monoidPoint s ∈
      MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (limitPoint k h))
    (m : dualMonoid σ) : s (.ofAdd m) ≠ 0 ↔ a m = 0 := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨t, rfl⟩ := torusPoint_surjective p
  obtain rfl := monoidPoint_injective ((torusPoint_smul_monoidPoint _ _ _).symm.trans hp)
  have h1 : t (.ofAdd (m : M)) ≠ 0 := (t.toHomUnits (.ofAdd (m : M))).ne_zero
  change t (.ofAdd (m : M)) * limitCharacter k a _ (.ofAdd m) ≠ 0 ↔ _
  rw [limitCharacter_apply]
  by_cases h2 : a m = 0 <;> simp [h1, h2]

/-- An orbit contains at most one point of the form $λ_a(0)$. -/
theorem limitPoint_eq_of_mem_orbit (ha : (1 : K) ⊗ₜ[ℤ] a ∈ σ) (hb : (1 : K) ⊗ₜ[ℤ] b ∈ σ)
    (h : limitPoint k ha ∈
      MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (limitPoint k hb)) :
    limitPoint k ha = limitPoint k hb := by
  let s := limitCharacter k a (nonneg_of_one_tmul_mem ha)
  exact (limitPoint_eq_iff_forall ha hb).2 fun m hm ↦
    (apply_ne_zero_iff_of_mem_orbit (s := s) ha (MulAction.mem_orbit_self _) ⟨m, hm⟩).symm.trans
      (apply_ne_zero_iff_of_mem_orbit (s := s) hb h ⟨m, hm⟩)

variable (k σ) in
/-- The orbit $O^τ$ of a face `τ` of the cone `σ`: the orbit of the point $λ_a(0)$ for the lattice
points `a` in the interior of `τ`. -/
def faceOrbit (τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) :
    Set (𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ)) :=
  {x | ∃ (a : Module.Dual ℤ M) (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ), (1 : K) ⊗ₜ[ℤ] a ∈ relInterior τ ∧
    x ∈ MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (limitPoint k h)}

variable [Module.Free ℤ M] [Module.Finite ℤ M] {τ τ' : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- The orbit of a face is the orbit of $λ_a(0)$ for every lattice point `a` in its interior. -/
theorem faceOrbit_eq_orbit (hσ : IsRationalCone σ) (hτ : τ.IsFaceOf σ)
    (h : (1 : K) ⊗ₜ[ℤ] a ∈ relInterior τ) : faceOrbit k σ τ =
      MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)
        (limitPoint k (hτ.le h.1)) := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨a, _, h, hx⟩
  rintro x ⟨b, hb, hb', hx⟩
  rwa [(limitPoint_eq_iff hσ (hτ.le h.1) hb).2 ⟨τ, hτ, h, hb'⟩]

/-- Every orbit of the torus on the affine toric variety of a rational cone `σ` contains exactly one
point of the form $λ_a(0)$ with a lattice point `a` of `σ`
([KKMS73, Ch. I, §1, Theorem 2 (b)]). -/
theorem existsUnique_limitPoint_mem [IsAlgClosed k] [Archimedean K] (hσ : IsRationalCone σ)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ)) :
    ∃! y, (∃ (a : Module.Dual ℤ M) (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ), limitPoint k h = y) ∧
      y ∈ MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) x := by
  obtain ⟨a, ha, h⟩ := exists_mem_orbit_limitPoint hσ x
  refine ⟨_, ⟨⟨a, ha, rfl⟩, MulAction.mem_orbit_symm.1 h⟩, ?_⟩
  rintro _ ⟨⟨b, hb, rfl⟩, h'⟩
  exact limitPoint_eq_of_mem_orbit hb ha (MulAction.orbit_eq_iff.2 h ▸ h')

/-- The orbits of the torus on the affine toric variety of a rational cone `σ` correspond to the
faces of `σ`: the orbit $O^τ$ of a face `τ` contains $λ_a(0)$ for the lattice points `a` in the
interior of `τ` ([KKMS73, Ch. I, §1, Theorem 2 (c)]). -/
theorem bijOn_faceOrbit [IsAlgClosed k] [Archimedean K] (hσ : IsRationalCone σ) :
    Set.BijOn (faceOrbit k σ) {τ | τ.IsFaceOf σ}
      (Set.range (MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M))) := by
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ τ' hτ' h ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (hσ.of_isFaceOf hτ).exists_one_tmul_mem_relInterior
    exact ⟨_, (faceOrbit_eq_orbit hσ hτ ha).symm⟩
  · obtain ⟨a, ha⟩ := (hσ.of_isFaceOf hτ).exists_one_tmul_mem_relInterior
    obtain ⟨b, hb⟩ := (hσ.of_isFaceOf hτ').exists_one_tmul_mem_relInterior
    rw [faceOrbit_eq_orbit hσ hτ ha, faceOrbit_eq_orbit hσ hτ' hb] at h
    have h1 := (limitPoint_eq_iff_forall _ _).1
      (limitPoint_eq_of_mem_orbit _ _ (h ▸ MulAction.mem_orbit_self (limitPoint k _)))
    have h2 := ((hσ.one_tmul_mem_relInterior_iff hτ).1 ha).2
    have h3 := ((hσ.one_tmul_mem_relInterior_iff hτ').1 hb).2
    exact le_antisymm
      ((hσ.face_le_face_iff hτ' hτ).2 fun m hm h ↦ (h2 m hm).1 ((h1 m hm).2 ((h3 m hm).2 h)))
      ((hσ.face_le_face_iff hτ hτ').2 fun m hm h ↦ (h3 m hm).1 ((h1 m hm).1 ((h2 m hm).2 h)))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, h⟩ := exists_mem_orbit_limitPoint hσ x
    obtain ⟨τ, hτ, haτ⟩ := hσ.exists_mem_relInterior ha
    exact ⟨τ, hτ, (faceOrbit_eq_orbit hσ hτ haτ).trans (MulAction.orbit_eq_iff.2 h).symm⟩

/-! ### Closures of orbits -/

variable (M) in
/-- The orbit of the point `x` with values in `k` of a scheme `Z` with an action of the split torus,
as a set of closed points of `Z`. -/
def orbitSet {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ Z) : Set Z.left :=
  Over.imagePoint '' MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) x

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem imagePoint_smul_mem_orbitSet {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (x : 𝟙_ (Over (Spec (.of k))) ⟶ Z) :
    Over.imagePoint (t • x) ∈ orbitSet M x :=
  ⟨_, ⟨t, rfl⟩, rfl⟩

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- A morphism that commutes with the action of the points of the torus maps orbits to orbits. -/
theorem orbitSet_comp {Y Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Y]
    [ModObj (splitTorus k M) Z] {j : Y ⟶ Z} {x : 𝟙_ (Over (Spec (.of k))) ⟶ Y}
    (h : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M, (t • x) ≫ j = t • (x ≫ j)) :
    orbitSet M (x ≫ j) = j.left '' orbitSet M x := by
  rw [orbitSet, orbitSet, MulAction.orbit, MulAction.orbit, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp]
  exact congrArg Set.range (funext fun t ↦ congrArg Over.imagePoint (h t).symm)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem image_faceOrbit_eq_orbitSet {x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ)}
    (h : faceOrbit k σ τ = MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) x) :
    Over.imagePoint '' faceOrbit k σ τ = orbitSet M x :=
  congrArg (Over.imagePoint '' ·) h

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- A function on an affine monoid scheme vanishes at the image of a point if its value at the point
is zero. -/
theorem mem_asIdeal_imagePoint {S : Type u} [AddCommMonoid S] {s : Multiplicative S →* k}
    {f : AddMonoidAlgebra k S} :
    f ∈ (Over.imagePoint (monoidPoint s) : PrimeSpectrum (AddMonoidAlgebra k S)).asIdeal ↔
      AddMonoidAlgebra.lift k k S s f = 0 := by
  change AddMonoidAlgebra.lift k k S s f ∈ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

/-- A point of a prime spectrum lies in the closure of a set if every element that vanishes on the
set vanishes at it. -/
private theorem mem_closure_iff_forall {R : Type*} [CommRing R] {x : PrimeSpectrum R}
    {Y : Set (PrimeSpectrum R)} :
    x ∈ closure Y ↔ ∀ f, (∀ y ∈ Y, f ∈ y.asIdeal) → f ∈ x.asIdeal := by
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, PrimeSpectrum.mem_zeroLocus]
  exact forall_congr' fun f ↦ imp_congr_left (PrimeSpectrum.mem_vanishingIdeal _ _)

/-- A point lies in the closure of a set of points if every function that vanishes on the set
vanishes at it. -/
private theorem imagePoint_mem_closure_iff {S : Type u} [AddCommMonoid S]
    {s : Multiplicative S →* k} {Y : Set (𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k S)} :
    Over.imagePoint (monoidPoint s) ∈ closure (Over.imagePoint '' Y) ↔ ∀ f : AddMonoidAlgebra k S,
      (∀ t, monoidPoint t ∈ Y → AddMonoidAlgebra.lift k k S t f = 0) →
        AddMonoidAlgebra.lift k k S s f = 0 := by
  refine (mem_closure_iff_forall (R := AddMonoidAlgebra k S)).trans
    (forall_congr' fun f ↦ imp_congr ?_ mem_asIdeal_imagePoint)
  refine ⟨fun h t ht ↦ mem_asIdeal_imagePoint.1 (h _ ⟨_, ht, rfl⟩), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩
  obtain ⟨t, rfl⟩ := monoidPoint_surjective x
  exact mem_asIdeal_imagePoint.2 (h t hx)

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The morphism $t ↦ λ_a(t) y$ from the affine line to the spectrum of $k[S]$ for a point `y`, in
terms of rings. -/
private theorem exists_eval_eq_lift {S : AddSubmonoid M} (h : ∀ m ∈ S, 0 ≤ a m)
    (y : Multiplicative S →* k) (f : AddMonoidAlgebra k S) : ∃ p : k[X],
      ∀ (z : k) (s : Multiplicative S →* k), (∀ m : S, s (.ofAdd m) =
        y (.ofAdd m) * z ^ (a m).toNat) → p.eval z = AddMonoidAlgebra.lift k k S s f := by
  let P : AddMonoidAlgebra k S →ₐ[k] k[X] := AddMonoidAlgebra.lift k k[X] _
    { toFun m := .C (y m) * .X ^ (a (m.toAdd : M)).toNat
      map_one' := by simp
      map_mul' m n := by
        simp only [map_mul, toAdd_mul, AddSubmonoid.coe_add, map_add]
        rw [Int.toNat_add (h _ m.toAdd.2) (h _ n.toAdd.2), pow_add]
        ring }
  refine ⟨P f, fun z s hs ↦ ?_⟩
  refine congr($(show (Polynomial.aeval z).comp P = AddMonoidAlgebra.lift k k S s from ?_) f)
  ext m
  simp [P, hs]

/-- A power with nonnegative exponent of a nonzero element. -/
private theorem val_mk0_zpow {z : k} (hz : z ≠ 0) {n : ℤ} (hn : 0 ≤ n) :
    ((Units.mk0 z hz ^ n : kˣ) : k) = z ^ n.toNat := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg hn]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Let $⟨m, b⟩ = 0$ for all `m` in $σ^∨ ∩ M$ with $⟨m, a⟩ = 0$.  Then
$\lim_{t → 0} λ_a(t) λ_b(0) = λ_a(0)$, so the orbit of $λ_a(0)$ lies in the closure of the orbit of
$λ_b(0)$. -/
theorem imagePoint_mem_closure_of_forall [Infinite k] (ha : (1 : K) ⊗ₜ[ℤ] a ∈ σ)
    (hb : (1 : K) ⊗ₜ[ℤ] b ∈ σ) (h : ∀ m ∈ dualMonoid σ, a m = 0 → b m = 0)
    {x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ)}
    (hx : x ∈ MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) (limitPoint k ha)) :
    Over.imagePoint x ∈ closure (orbitSet M (limitPoint k hb)) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := torusPoint_surjective p
  have h0 : torusPoint t • limitPoint k ha = monoidPoint _ := torusPoint_smul_monoidPoint _ _ _
  change Over.imagePoint (torusPoint t • limitPoint k ha) ∈ _
  rw [h0, orbitSet, imagePoint_mem_closure_iff]
  intro f hf
  obtain ⟨p, hp⟩ := exists_eval_eq_lift (nonneg_of_one_tmul_mem ha)
    (t.comp (dualMonoid σ).subtype.toMultiplicative *
      limitCharacter k b (nonneg_of_one_tmul_mem hb)) f
  have h1 (z : k) (hz : z ≠ 0) : p.eval z = 0 := by
    let c : Multiplicative M →* k := (Units.coeHom k).comp
      ((zpowersHom kˣ (Units.mk0 z hz)).comp a.toAddMonoidHom.toMultiplicative)
    refine (hp z ((t * c).comp (dualMonoid σ).subtype.toMultiplicative *
      limitCharacter k b (nonneg_of_one_tmul_mem hb)) fun m ↦ ?_).trans
        (hf _ ⟨torusPoint (t * c), torusPoint_smul_monoidPoint _ _ _⟩)
    have h3 : c (.ofAdd (m : M)) = z ^ (a m).toNat :=
      val_mk0_zpow hz (nonneg_of_one_tmul_mem ha m m.2)
    change t (.ofAdd (m : M)) * c (.ofAdd (m : M)) * _ = t (.ofAdd (m : M)) * _ * _
    rw [h3, mul_right_comm]
  have h2 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.finite_singleton (0 : k)).infinite_compl.mono fun z hz ↦ h1 z hz)
  refine (hp 0 _ fun m ↦ ?_).symm.trans (by rw [h2, Polynomial.eval_zero])
  change t (.ofAdd (m : M)) * limitCharacter k a _ (.ofAdd m) =
    t (.ofAdd (m : M)) * limitCharacter k b _ (.ofAdd m) * _
  rw [_root_.mul_assoc, limitCharacter_apply, limitCharacter_apply]
  by_cases h3 : a m = 0
  · simp [h3, h m m.2 h3]
  · have := nonneg_of_one_tmul_mem ha m m.2
    rw [ite_eq_right h3, zero_pow (by lia), MulZeroClass.mul_zero, MulZeroClass.mul_zero,
      MulZeroClass.mul_zero]

/-- For faces `τ` and `τ'` of a rational cone, $O^τ$ lies in the closure of $O^{τ'}$ exactly if `τ'`
is contained in `τ` ([KKMS73, Ch. I, §1, Theorem 2 (d)]). -/
theorem le_iff_faceOrbit_subset_closure [Infinite k] (hσ : IsRationalCone σ) (hτ : τ.IsFaceOf σ)
    (hτ' : τ'.IsFaceOf σ) : τ' ≤ τ ↔
      Over.imagePoint '' faceOrbit k σ τ ⊆ closure (Over.imagePoint '' faceOrbit k σ τ') := by
  obtain ⟨a, ha⟩ := (hσ.of_isFaceOf hτ).exists_one_tmul_mem_relInterior
  obtain ⟨b, hb⟩ := (hσ.of_isFaceOf hτ').exists_one_tmul_mem_relInterior
  have h2 := ((hσ.one_tmul_mem_relInterior_iff hτ).1 ha).2
  have h3 := ((hσ.one_tmul_mem_relInterior_iff hτ').1 hb).2
  rw [faceOrbit_eq_orbit hσ hτ ha, faceOrbit_eq_orbit hσ hτ' hb, hσ.face_le_face_iff hτ hτ']
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact imagePoint_mem_closure_of_forall _ _
      (fun m hm h0 ↦ (h3 m hm).2 (h m hm ((h2 m hm).1 h0))) hx
  · intro h m hm h0
    let s := limitCharacter k a (nonneg_of_one_tmul_mem (hτ.le ha.1))
    have h4 := imagePoint_mem_closure_iff.1 (h ⟨_, MulAction.mem_orbit_self (limitPoint k _), rfl⟩)
      (.single ⟨m, hm⟩ 1)
    refine (h3 m hm).1 ?_
    by_contra h5
    have h6 : s (.ofAdd ⟨m, hm⟩) = 0 := by
      have h7 (t : Multiplicative (dualMonoid σ) →* k) :
          AddMonoidAlgebra.lift k k _ t (.single ⟨m, hm⟩ 1) = t (.ofAdd ⟨m, hm⟩) := by simp
      rw [← h7]
      refine h4 fun t ht ↦ (h7 t).trans ?_
      by_contra h8
      exact h5 ((apply_ne_zero_iff_of_mem_orbit _ ht ⟨m, hm⟩).1 h8)
    exact (apply_ne_zero_iff_of_mem_orbit (s := s) (hτ.le ha.1) (MulAction.mem_orbit_self _)
      ⟨m, hm⟩).2 ((h2 m hm).2 h0) h6

/-- The orbit of the face `σ` of the rational cone `σ` lies in the closure of every orbit. -/
theorem exists_forall_orbit_subset_closure [IsAlgClosed k] [Archimedean K]
    (hσ : IsRationalCone σ) : ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ), ∀ y,
      orbitSet M x ⊆ closure (orbitSet M y) := by
  obtain ⟨x, hx⟩ := (bijOn_faceOrbit (k := k) hσ).mapsTo (.refl σ)
  refine ⟨x, fun y ↦ ?_⟩
  obtain ⟨τ, hτ, hy⟩ := (bijOn_faceOrbit (k := k) hσ).surjOn ⟨y, rfl⟩
  rw [← image_faceOrbit_eq_orbitSet hx.symm, ← image_faceOrbit_eq_orbitSet hy]
  exact (le_iff_faceOrbit_subset_closure hσ (.refl σ) hτ).1 hτ.le

/-- For every orbit `O` there is a character `m` in $σ^∨ ∩ M$ that does not vanish exactly at the
points whose orbit has `O` in its closure: if `O` is the orbit of the face `τ`, then `τ` consists of
the elements of `σ` on which `m` vanishes. -/
theorem exists_apply_ne_zero_iff_orbit_subset_closure [IsAlgClosed k] [Archimedean K]
    (hσ : IsRationalCone σ) (x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ)) :
    ∃ m : dualMonoid σ, ∀ s : Multiplicative (dualMonoid σ) →* k, s (.ofAdd m) ≠ 0 ↔
      orbitSet M x ⊆ closure (orbitSet M (monoidPoint s)) := by
  obtain ⟨τ, hτ, hx⟩ := (bijOn_faceOrbit (k := k) hσ).surjOn ⟨x, rfl⟩
  obtain ⟨m, hm, hmτ⟩ := hσ.exists_mem_dualMonoid_forall_mem_iff hτ
  refine ⟨⟨m, hm⟩, fun s ↦ ?_⟩
  obtain ⟨τ', hτ', hy⟩ := (bijOn_faceOrbit (k := k) hσ).surjOn ⟨monoidPoint s, rfl⟩
  rw [← image_faceOrbit_eq_orbitSet hx, ← image_faceOrbit_eq_orbitSet hy,
    ← le_iff_faceOrbit_subset_closure hσ hτ hτ']
  obtain ⟨b, hb⟩ := (hσ.of_isFaceOf hτ').exists_one_tmul_mem_relInterior
  have h1 : monoidPoint s ∈ MulAction.orbit (𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)
      (limitPoint k (hτ'.le hb.1)) := by
    rw [← faceOrbit_eq_orbit hσ hτ' hb, hy]
    exact MulAction.mem_orbit_self _
  refine (apply_ne_zero_iff_of_mem_orbit (hτ'.le hb.1) h1 ⟨m, hm⟩).trans ?_
  rw [((hσ.one_tmul_mem_relInterior_iff hτ').1 hb).2 m hm]
  exact ⟨fun h v hv ↦ (hmτ v).2 ⟨hτ'.le hv, h v hv⟩, fun h v hv ↦ ((hmτ v).1 (h hv)).2⟩

end DCAG.Toric

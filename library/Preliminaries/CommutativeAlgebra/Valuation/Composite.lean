/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RefinedValuativeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.CommutativeAlgebra.Valuation.Constructions

/-!
# Extensions of composite valuation rings

Let `B` be a valuation ring with fraction field `L` and `W` a valuation ring of its residue field.
The elements of `B` with residue in `W` form a valuation ring `C` with fraction field `L`, which
maps onto `W`, and `B` is the localization of `C` at the kernel.  Let `D` be a valuation ring
which dominates `C`, with fraction field `L'`.  There is a prime `P` of `D` over this kernel; then
`D ⧸ P` dominates `W`, and the localization of `D` at `P` receives `B`.

## Main definitions

* `ValuationSubring.composite`: the ring `C`, and `ValuationSubring.compositeResidue` its map onto
  `W`.

## Main results

* `ValuationSubring.exists_prime_quotient_of_composite`: the prime `P`.
* `ValuationSubring.exists_extension_of_composite`: the localization, as a valuation ring of `L'`,
  with its maps from `D`, from `B`, and to the fraction field of `D ⧸ P`.
* `ValuationSubring.exists_factorization_isLocalHom`: a homomorphism from a local ring to a field
  factors through a valuation ring by a local homomorphism.
-/

@[expose] public section

open IsLocalRing

namespace ValuationSubring

variable {B L : Type*} [CommRing B] [IsDomain B] [ValuationRing B] [Field L] [Algebra B L]
  [IsFractionRing B L] (W : ValuationSubring (ResidueField B))

/-- The composite of a valuation ring `B` and a valuation ring `W` of its residue field: the
elements of `B` with residue in `W`. -/
def composite : Subring B :=
  W.toSubring.comap (residue B)

/-- The residue map from the composite of `B` and `W` to `W`. -/
noncomputable def compositeResidue : W.composite →+* W :=
  ((residue B).comp W.composite.subtype).codRestrict W.toSubring fun x ↦ x.2

/-- For a valuation ring `V` of a field, the composite of `V` and `W` is that of
`compResidueSubring`. -/
theorem map_subtype_composite (V : ValuationSubring L) (W : ValuationSubring (ResidueField V)) :
    W.composite.map V.subtype = compResidueSubring V W :=
  rfl

/-- An element of `B` lies in the composite if and only if its residue lies in `W`. -/
theorem mem_composite {b : B} : b ∈ W.composite ↔ residue B b ∈ W :=
  Iff.rfl

/-- The residue map of the composite is the residue map of `B`. -/
@[simp]
theorem coe_compositeResidue (x : W.composite) :
    (W.compositeResidue x : ResidueField B) = residue B x :=
  rfl

/-- The residue map from the composite of `B` and `W` to `W` is surjective. -/
theorem compositeResidue_surjective : Function.Surjective W.compositeResidue := fun w ↦ by
  obtain ⟨b, hb⟩ := residue_surjective (w : ResidueField B)
  exact ⟨⟨b, W.mem_composite.2 (hb ▸ w.2)⟩, Subtype.ext hb⟩

/-- An element of `B` lies in the composite, or it is a unit of `B` with inverse in the composite.
-/
theorem mem_composite_or_exists_mul_eq_one (b : B) :
    b ∈ W.composite ∨ ∃ y : W.composite, b * y = 1 := by
  refine or_iff_not_imp_left.2 fun hb ↦ ?_
  have h0 : residue B b ≠ 0 := fun h ↦ hb (W.mem_composite.2 (h ▸ W.zero_mem))
  obtain ⟨b', hb'⟩ := ((residue_ne_zero_iff_isUnit b).1 h0).exists_right_inv
  have hr : residue B b' = (residue B b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hb', map_one])
  exact ⟨⟨b', W.mem_composite.2 (hr ▸ (W.mem_or_inv_mem (residue B b)).resolve_left hb)⟩, hb'⟩

/-- The valuation ring `B` is a localization of the composite of `B` and `W`: every element is a
quotient of elements of the composite with a denominator of nonzero residue. -/
theorem exists_mul_eq_of_composite (b : B) :
    ∃ x y : W.composite, W.compositeResidue y ≠ 0 ∧ b * y = x := by
  obtain hb | ⟨y, hy⟩ := W.mem_composite_or_exists_mul_eq_one b
  · exact ⟨⟨b, hb⟩, 1, by simp, by simp⟩
  · refine ⟨1, y, fun h ↦ one_ne_zero (α := ResidueField B) ?_, hy⟩
    rw [← map_one (residue B), ← hy, map_mul, ← W.coe_compositeResidue y, h, ZeroMemClass.coe_zero,
      mul_zero]

/-- The composite of two valuation rings is a valuation ring [Stacks Project, Tag 088Z]. -/
instance instValuationRingComposite : ValuationRing W.composite where
  cond' x y := by
    have h (x y : W.composite) (z : B) (hz : (x : B) * z = y) :
        ∃ c, x * c = y ∨ y * c = x := by
      obtain hW | ⟨c, hc⟩ := W.mem_composite_or_exists_mul_eq_one z
      · exact ⟨⟨z, hW⟩, Or.inl (Subtype.ext hz)⟩
      · exact ⟨c, Or.inr (Subtype.ext (by simp [← hz, mul_assoc, hc]))⟩
    obtain ⟨z, hz | hz⟩ := ValuationRing.cond (x : B) y
    · exact h x y z hz
    · obtain ⟨c, hc⟩ := h y x z hz
      exact ⟨c, hc.symm⟩

/-- The composite of `B` and `W` has the same fraction field as `B`. -/
instance instIsFractionRingComposite : IsFractionRing W.composite L := by
  have hinj : Function.Injective (algebraMap W.composite L) :=
    (IsFractionRing.injective B L).comp Subtype.val_injective
  have : FaithfulSMul W.composite L := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨b, b', hb', rfl⟩ := IsFractionRing.div_surjective (A := B) z
  obtain ⟨x, y, hy, h⟩ := W.exists_mul_eq_of_composite b
  obtain ⟨x', y', hy', h'⟩ := W.exists_mul_eq_of_composite b'
  have hne {y : W.composite} (hy : W.compositeResidue y ≠ 0) : algebraMap B L y ≠ 0 := fun h ↦
    hy (by rw [hinj (h.trans (map_zero (algebraMap W.composite L)).symm), map_zero])
  refine ⟨x * y', y * x', ?_⟩
  change algebraMap B L b / algebraMap B L b' = algebraMap B L (x * y') / algebraMap B L (y * x')
  rw [← h, ← h', map_mul, map_mul, map_mul, map_mul]
  field_simp [hne hy, hne hy']

/-! ### Extensions -/

variable {D L' : Type*} [CommRing D] [IsDomain D] [ValuationRing D] [Field L'] [Algebra D L']
  [IsFractionRing D L']

/-- For a valuation ring `D` which dominates a valuation ring `A`, every prime of `A` is the inverse
image of a prime of `D`. -/
private theorem exists_prime_comap_eq {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    (i : A →+* D) (hi : Function.Injective i) [IsLocalHom i] (p : Ideal A) [p.IsPrime] :
    ∃ P : Ideal D, P.IsPrime ∧ P.comap i = p := by
  let := i.toAlgebra
  have : Module.IsTorsionFree A D := Module.IsTorsionFree.comap i
    (fun r hr ↦ isRegular_iff_ne_zero.mpr (by
      simpa only [map_zero] using hi.ne (isRegular_iff_ne_zero.mp hr))) (fun _ _ ↦ rfl)
  have : Module.Flat A D := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have : Module.FaithfullyFlat A D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := D) p
  exact ⟨P, hP, hPp.over.symm⟩

/-- If a valuation ring `D` dominates the composite of `B` and `W`, then a quotient of `D` by a
prime dominates `W`. -/
theorem exists_prime_quotient_of_composite (i : W.composite →+* D) (hi : Function.Injective i)
    [IsLocalHom i] :
    ∃ (P : Ideal D) (_ : P.IsPrime) (e : W →+* D ⧸ P), Function.Injective e ∧ IsLocalHom e ∧
      e.comp W.compositeResidue = (Ideal.Quotient.mk P).comp i ∧
      P.comap i = RingHom.ker W.compositeResidue := by
  have : (RingHom.ker W.compositeResidue).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hPi⟩ := exists_prime_comap_eq i hi (RingHom.ker W.compositeResidue)
  have hker : RingHom.ker ((Ideal.Quotient.mk P).comp i) = RingHom.ker W.compositeResidue := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, hPi]
  let e := W.compositeResidue.liftOfSurjective W.compositeResidue_surjective ⟨_, hker.ge⟩
  have he : e.comp W.compositeResidue = (Ideal.Quotient.mk P).comp i :=
    RingHom.liftOfSurjective_comp _ _ _
  refine ⟨P, hP, e, (injective_iff_map_eq_zero e).2 fun w hw ↦ ?_, ⟨fun w hw ↦ ?_⟩, he, hPi⟩
  · obtain ⟨x, rfl⟩ := W.compositeResidue_surjective w
    exact hker.le ((DFunLike.congr_fun he x).symm.trans hw)
  · obtain ⟨x, rfl⟩ := W.compositeResidue_surjective w
    have : IsLocalHom (Ideal.Quotient.mk P) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    exact (isUnit_of_map_unit ((Ideal.Quotient.mk P).comp i) x
      (DFunLike.congr_fun he x ▸ hw)).map _

/-- The localization of a valuation ring `D` at a prime `P`, as a valuation ring `V` of the fraction
field `L'`, with its maps from `D` and to the fraction field of `D ⧸ P`. -/
theorem exists_localization (L' : Type*) [Field L'] [Algebra D L'] [IsFractionRing D L']
    (P : Ideal D) [P.IsPrime] :
    ∃ (V : ValuationSubring L') (d : D →+* V) (ρ : V →+* FractionRing (D ⧸ P)),
      V.subtype.comp d = algebraMap D L' ∧
      ρ.comp d = (algebraMap (D ⧸ P) (FractionRing (D ⧸ P))).comp (Ideal.Quotient.mk P) ∧
      ∀ x ∉ P, IsUnit (d x) := by
  let D' := (ValuationRing.valuation D L').valuationSubring
  let e : D ≃+* D' := ValuationRing.equivInteger D L'
  let P' : Ideal D' := P.comap e.symm.toRingHom
  let g : D' →+* FractionRing (D ⧸ P) :=
    ((algebraMap (D ⧸ P) _).comp (Ideal.Quotient.mk P)).comp e.symm.toRingHom
  have hg (x : P'.primeCompl) : IsUnit (g x) := isUnit_iff_ne_zero.2 fun h ↦ x.2 <|
    Ideal.mem_comap.2 <| Ideal.Quotient.eq_zero_iff_mem.1 <|
      IsFractionRing.injective (D ⧸ P) (FractionRing (D ⧸ P)) (h.trans (map_zero _).symm)
  have he (x : D) : e.symm (e x) = x := e.symm_apply_apply x
  refine ⟨D'.ofPrime P', (algebraMap D' (D'.ofPrime P')).comp e.toRingHom,
    IsLocalization.lift (M := P'.primeCompl) hg, rfl, ?_, fun x hx ↦ ?_⟩
  · rw [← RingHom.comp_assoc, IsLocalization.lift_comp]
    ext x
    exact congrArg ((algebraMap (D ⧸ P) (FractionRing (D ⧸ P))).comp (Ideal.Quotient.mk P)) (he x)
  · exact IsLocalization.map_units (D'.ofPrime P')
      (⟨e x, fun h ↦ hx (he x ▸ h)⟩ : P'.primeCompl)

omit [IsFractionRing B L] in
/-- Let `V` be a valuation ring and `d` a homomorphism from the composite of `B` and `W` to `V` such
that the elements of nonzero residue become units.  Then `B` maps to `V`, compatibly with given
homomorphisms of the fraction fields and to a field `K`. -/
theorem exists_ringHom_of_composite {K : Type*} [Field K] (V : ValuationSubring L')
    (d : W.composite →+* V) (ρ : V →+* K) (j : L →+* L') (k : ResidueField B →+* K)
    (hd : ∀ x, (d x : L') = j (algebraMap B L x)) (hρ : ∀ x, ρ (d x) = k (residue B x))
    (hu : ∀ y, W.compositeResidue y ≠ 0 → IsUnit (d y)) :
    ∃ v : B →+* V, V.subtype.comp v = j.comp (algebraMap B L) ∧ ρ.comp v = k.comp (residue B) := by
  have hmem (b : B) : j (algebraMap B L b) ∈ V := by
    obtain ⟨x, y, hy, h⟩ := W.exists_mul_eq_of_composite b
    obtain ⟨u, hu⟩ := (hu y hy).exists_right_inv
    have : j (algebraMap B L b) = (d x * u : V) := by
      rw [MulMemClass.coe_mul, hd, ← h, map_mul, map_mul, mul_assoc, ← hd, ← MulMemClass.coe_mul,
        hu, OneMemClass.coe_one, mul_one]
    exact this ▸ (d x * u : V).2
  refine ⟨(j.comp (algebraMap B L)).codRestrict V.toSubring hmem, rfl, RingHom.ext fun b ↦ ?_⟩
  obtain ⟨x, y, hy, h⟩ := W.exists_mul_eq_of_composite b
  have hv : (j.comp (algebraMap B L)).codRestrict V.toSubring hmem b * d y = d x := Subtype.ext (by
    rw [MulMemClass.coe_mul, hd, hd, ← h, map_mul, map_mul]; rfl)
  refine mul_right_cancel₀ ((hu y hy).map ρ).ne_zero ?_
  rw [RingHom.comp_apply, ← map_mul, hv, hρ, hρ, RingHom.comp_apply, ← map_mul, ← map_mul, h]

/-- **Extensions of a composite valuation ring.**  Let `D` be a valuation ring with fraction field
`L'` which dominates the composite of `B` and `W`, compatibly with `j : L ⟶ L'`.  There are a
prime `P` of `D`, a local homomorphism `e : W ⟶ D ⧸ P`, a homomorphism `k` from the residue field
of `B` to the fraction field of `D ⧸ P`, and a valuation ring `V` of `L'` which contains `D` and
`B`, with a homomorphism `ρ` to the fraction field of `D ⧸ P`, such that all these are compatible.
-/
theorem exists_extension_of_composite (i : W.composite →+* D) [IsLocalHom i] (j : L →+* L')
    (hij : ∀ x, algebraMap D L' (i x) = j (algebraMap B L x)) :
    ∃ (P : Ideal D) (_ : P.IsPrime) (e : W →+* D ⧸ P)
      (k : ResidueField B →+* FractionRing (D ⧸ P)) (V : ValuationSubring L') (d : D →+* V)
      (v : B →+* V) (ρ : V →+* FractionRing (D ⧸ P)),
      IsLocalHom e ∧ (algebraMap (D ⧸ P) _).comp e = k.comp W.subtype ∧
      e.comp W.compositeResidue = (Ideal.Quotient.mk P).comp i ∧
      V.subtype.comp d = algebraMap D L' ∧ V.subtype.comp v = j.comp (algebraMap B L) ∧
      ρ.comp d = (algebraMap (D ⧸ P) _).comp (Ideal.Quotient.mk P) ∧
      ρ.comp v = k.comp (residue B) := by
  have hi : Function.Injective i := fun x y h ↦ Subtype.ext <| IsFractionRing.injective B L <|
    j.injective <| by rw [← hij, ← hij, h]
  obtain ⟨P, hP, e, heinj, heloc, he, hPi⟩ := W.exists_prime_quotient_of_composite i hi
  obtain ⟨V, d, ρ, hd, hρ, hunit⟩ := exists_localization L' P
  have hinj : Function.Injective ((algebraMap (D ⧸ P) (FractionRing (D ⧸ P))).comp e) :=
    (IsFractionRing.injective (D ⧸ P) (FractionRing (D ⧸ P))).comp heinj
  have hk (w : W) : IsFractionRing.lift (K := ResidueField B) hinj w = algebraMap (D ⧸ P) _ (e w) :=
    IsFractionRing.lift_algebraMap hinj w
  obtain ⟨v, hv, hρv⟩ := W.exists_ringHom_of_composite V (d.comp i) ρ j (IsFractionRing.lift hinj)
    (fun x ↦ (DFunLike.congr_fun hd (i x)).trans (hij x))
    (fun x ↦ (DFunLike.congr_fun hρ (i x)).trans
      ((congrArg _ (DFunLike.congr_fun he x).symm).trans (hk (W.compositeResidue x)).symm))
    fun y hy ↦ hunit _ fun h ↦ hy (hPi.le h)
  exact ⟨P, hP, e, _, V, d, v, ρ, heloc, RingHom.ext fun w ↦ (hk w).symm, he, hd, hv, hρ, hρv⟩

/-- A homomorphism from a local ring to a field factors through a valuation ring of the field by a
local homomorphism. -/
theorem exists_factorization_isLocalHom {A K : Type*} [CommRing A] [IsLocalRing A] [Field K]
    (φ : A →+* K) : ∃ (V : ValuationSubring K) (ψ : A →+* V), V.subtype.comp ψ = φ ∧
      IsLocalHom ψ := by
  obtain ⟨V, hV⟩ := (LocalSubring.range φ).exists_le_valuationSubring
  obtain ⟨hsub, hlocal⟩ := LocalSubring.le_def.mp hV
  have : IsLocalHom φ.rangeRestrict := IsLocalHom.of_surjective _ φ.rangeRestrict_surjective
  exact ⟨V, (Subring.inclusion hsub).comp φ.rangeRestrict, rfl, ⟨fun x hx ↦
    isUnit_of_map_unit φ.rangeRestrict x (hlocal.map_nonunit _ hx)⟩⟩

/-- Let `φ` be a homomorphism from a local ring `R` to the residue field of `B`, and let a ring
`A` map to `R` and to `B`, compatibly with `φ`.  Then `φ` factors through a valuation ring `W` by
a local homomorphism, and `A` maps to the composite of `B` and `W`, compatibly with all these. -/
theorem exists_composite_of_comp_eq {A R : Type*} [CommRing A] [CommRing R]
    [IsLocalRing R] {φ : R →+* ResidueField B} {r₀ : A →+* R} {t : A →+* B}
    (h : φ.comp r₀ = (residue B).comp t) :
    ∃ (W : ValuationSubring (ResidueField B)) (w : R →+* W) (r : A →+* W.composite),
      IsLocalHom w ∧ W.subtype.comp w = φ ∧ W.composite.subtype.comp r = t ∧
      W.compositeResidue.comp r = w.comp r₀ := by
  obtain ⟨W, w, hw, hloc⟩ := exists_factorization_isLocalHom φ
  have ht (x : A) : residue B (t x) = w (r₀ x) :=
    (DFunLike.congr_fun h x).symm.trans (DFunLike.congr_fun hw (r₀ x)).symm
  exact ⟨W, w, t.codRestrict _ fun x ↦ W.mem_composite.2 ((ht x).symm ▸ (w (r₀ x)).2), hloc, hw,
    rfl, RingHom.ext fun x ↦ Subtype.ext (ht x)⟩

end ValuationSubring

end

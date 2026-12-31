/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GRing/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.FormalFibres.Localization
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.MoreOnAlgebra.Regularity
public import Preliminaries.MoreOnAlgebra.ZariskiPair

/-!
# G-rings, completion and henselization

The G-ring property of a Noetherian ring can be checked at its maximal ideals, the canonical map
from a G-ring to any of its adic completions is regular, and G-rings are preserved by
henselization along an ideal and, for local rings, by henselization and strict henselization.

## Main results

* `isGRing_iff_isRegularRingHom_adicCompletion_at_maximal`: a Noetherian ring is a G-ring if and
  only if the completion map of its localization at every maximal ideal is regular.
* `isRegularRingHom_algebraMap_adicCompletion`: the canonical map from a G-ring to its
  completion with respect to any ideal is regular.
* `isGRing_iff_isRegularRingHom_completion`: a Noetherian local ring is a G-ring if and only if
  the map to its completion at the maximal ideal is regular.
* `isGRing_henselization_and_strictHenselization`: the henselization and strict henselization of
  a local G-ring are G-rings.

## References

* [H. Matsumura, *Commutative Algebra*, Theorem 79][MatCA]
* [S. Greco, *Two theorems on excellent rings*, Theorem 5.3(i)][Greco]
* [Stacks Project, Tag 07PT](https://stacks.math.columbia.edu/tag/07PT)
* [Stacks Project, Tag 0AH2](https://stacks.math.columbia.edu/tag/0AH2)
* [Stacks Project, Tag 0AH3](https://stacks.math.columbia.edu/tag/0AH3)
* [Stacks Project, Tag 07QR](https://stacks.math.columbia.edu/tag/07QR)
-/

@[expose] public section

/-! ### Detecting G-rings at maximal ideals -/

section

open scoped TensorProduct

universe u v

/-- The property used for formal fibres is geometric regularity. -/
private lemma geometricallyRegularProperty_holds_iff
    {k A : Type u} [Field k] [CommRing A] [Algebra k A] :
    geometricallyRegularProperty.Holds.{u, u, u, u} (algebraMap k A) ↔
      Algebra.IsGeometricallyRegular k A := by
  rw [RingMapProperty.geometricallyRegular_holds_iff, toAlgebra_algebraMap]

/-- A flat ring map whose fibres are geometrically regular over the residue fields of the source
is a regular ring homomorphism. -/
lemma isRegularRingHom_algebraMap_of_geometricallyRegular_fibers
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B]
    (h : ∀ p : PrimeSpectrum A,
      Algebra.IsGeometricallyRegular p.asIdeal.ResidueField (p.asIdeal.Fiber B)) :
    RingHom.IsRegular (algebraMap A B) := by
  rw [RingHom.isRegular_algebraMap_iff]
  refine ⟨?_, fun p _ ↦ ⟨(h ⟨p, inferInstance⟩).isNoetherianRing,
    h ⟨p, inferInstance⟩⟩⟩
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- For flat maps `A → B → C`, if the fibres of `A → B` and of `B → C` are geometrically regular,
then so are those of `A → C`. -/
private lemma geometricallyRegular_fibers_comp
    (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsNoetherianRing C] [Module.Flat A B] [Module.Flat B C]
    (hAB : ∀ p : PrimeSpectrum A,
      geometricallyRegularProperty.Holds.{u, u, u, u}
        (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber B)))
    (hBC : ∀ q : PrimeSpectrum B,
      Algebra.IsGeometricallyRegular q.asIdeal.ResidueField (q.asIdeal.Fiber C)) :
    ∀ p : PrimeSpectrum A,
      geometricallyRegularProperty.Holds.{u, u, u, u}
        (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber C)) := by
  have hf := isRegularRingHom_algebraMap_of_geometricallyRegular_fibers
    (fun p ↦ geometricallyRegularProperty_holds_iff.mp (hAB p))
  have hg := isRegularRingHom_algebraMap_of_geometricallyRegular_fibers hBC
  have h := RingHom.IsRegular.comp (algebraMap A B) (algebraMap B C) hf hg
    (by
      intro p _
      rw [← IsScalarTower.algebraMap_eq A B C, toAlgebra_algebraMap]
      exact p.isNoetherianRing_fiber _)
  rw [← IsScalarTower.algebraMap_eq A B C,
    RingHom.isRegular_algebraMap_iff] at h
  intro p
  exact geometricallyRegularProperty_holds_iff.mpr (h.2 p.asIdeal |>.2)

/-- For a flat map `A → B` and a faithfully flat map `B → C`, if the fibres of `A → C` are
geometrically regular, then so are those of `A → B`. -/
private lemma geometricallyRegular_fibers_of_comp
    (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.Flat A B] [Module.FaithfullyFlat B C]
    (hAC : ∀ p : PrimeSpectrum A,
      geometricallyRegularProperty.Holds.{u, u, u, u}
        (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber C))) :
    ∀ p : PrimeSpectrum A,
      geometricallyRegularProperty.Holds.{u, u, u, u}
        (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber B)) := by
  have : Module.Flat A C := Module.Flat.trans A B C
  have hgf := isRegularRingHom_algebraMap_of_geometricallyRegular_fibers
    (fun p ↦ geometricallyRegularProperty_holds_iff.mp (hAC p))
  rw [IsScalarTower.algebraMap_eq A B C] at hgf
  have h := RingHom.isRegular_of_comp_of_flat_of_surjectiveOnSpec
    (algebraMap A B) (algebraMap B C) hgf
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
  rw [RingHom.isRegular_algebraMap_iff] at h
  intro p
  exact geometricallyRegularProperty_holds_iff.mpr (h.2 p.asIdeal |>.2)

namespace DCAG.GRing

/-- For a Noetherian local ring `A`, the formal fibres of `A` being geometrically regular is the
same as the map from `A` to its completion at the maximal ideal being a regular ring
homomorphism, for any choice of the two auxiliary universes of `FormalFibersHaveAt`. -/
lemma formalFibersHaveAt_iff_isRegularRingHom
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    FormalFibersHaveAt.{u, v, v}
      (RingMapProperty.geometricallyRegular :
        RingMapProperty.{max u v, max u v}) A ↔
      RingHom.IsRegular
        (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) := by
  let C := AdicCompletion (IsLocalRing.maximalIdeal A) A
  change (∀ q : PrimeSpectrum A,
    RingMapProperty.geometricallyRegular.Holds.{u, u, v, v}
      (Algebra.TensorProduct.includeRight (R := A) (A := C)
        (B := q.asIdeal.ResidueField)).toRingHom) ↔ _
  constructor
  · refine fun h ↦ isRegularRingHom_algebraMap_of_geometricallyRegular_fibers fun q ↦ ?_
    let : Algebra q.asIdeal.ResidueField (C ⊗[A] q.asIdeal.ResidueField) :=
      Algebra.TensorProduct.rightAlgebra
    exact @Algebra.IsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _
      ((RingMapProperty.geometricallyRegular_holds_iff _).mp (h q))
      (Algebra.TensorProduct.commRight A q.asIdeal.ResidueField C).symm
  · intro h q
    rw [RingHom.isRegular_algebraMap_iff] at h
    let : Algebra q.asIdeal.ResidueField (C ⊗[A] q.asIdeal.ResidueField) :=
      Algebra.TensorProduct.rightAlgebra
    exact (RingMapProperty.geometricallyRegular_holds_iff _).mpr <|
      @Algebra.IsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _ (h.2 q.asIdeal |>.2)
      (Algebra.TensorProduct.commRight A q.asIdeal.ResidueField C)

end DCAG.GRing

/-- A G-ring is a Noetherian ring with geometrically regular formal fibres. -/
private lemma isGRing_iff_isPRingAt_geometricallyRegular
    (R : Type u) [CommRing R] :
    IsGRing R ↔
      IsPRingAt.{u, u, u} geometricallyRegularProperty R := by
  constructor
  · rintro ⟨hN, h⟩
    have := hN
    exact ⟨hN, fun p ↦
      (DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom _).mpr (h p.asIdeal)⟩
  · rintro ⟨hN, h⟩
    have := hN
    exact ⟨hN, fun p _ ↦
      (DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom _).mp (h ⟨p, inferInstance⟩)⟩

/-- A Noetherian ring is a G-ring if and only if the completion map of its localization at every
maximal ideal is regular. -/
@[stacks 07PT]
theorem isGRing_iff_isRegularRingHom_adicCompletion_at_maximal
    (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsGRing R ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        RingHom.IsRegular
          (algebraMap (Localization.AtPrime m)
            (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m))
              (Localization.AtPrime m))) := by
  rw [isGRing_iff_isPRingAt_geometricallyRegular,
    isPRing_iff_formalFibersHave_localization_maximal
      geometricallyRegularProperty
      (fun A B C _ _ _ _ _ _ _ _ _ _ _ _ ↦ geometricallyRegular_fibers_comp A B C)
      (fun A B C _ _ _ _ _ _ _ _ _ _ _ _ ↦ geometricallyRegular_fibers_of_comp A B C)]
  exact forall_congr' fun m ↦ forall_congr' fun _ ↦
    DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom (Localization.AtPrime m)

end

/-! ### Completions of G-rings -/

section

open IsLocalRing
open scoped TensorProduct

universe u

/-- The canonical map from a G-ring to its completion with respect to any ideal is regular. -/
@[stacks 0AH2]
theorem isRegularRingHom_algebraMap_adicCompletion
    {A : Type u} [CommRing A] (hA : IsGRing A) (I : Ideal A) :
    RingHom.IsRegular (algebraMap A (AdicCompletion I A)) := by
  have : IsNoetherianRing A := hA.1
  refine ((RingHom.isRegular_tfae_localizations (algebraMap A (AdicCompletion I A))).out 3 1).mp ?_
  rintro _ _ q _ rfl
  let R := Localization.AtPrime (q.under A)
  let S := Localization.AtPrime q
  let : Algebra R S := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  obtain ⟨_, hmax, hres⟩ := DCAG.FormalFibres.flat_localization_adicCompletion I q
  obtain ⟨e, he⟩ := exists_adicCompletion_ringEquiv_of_flat
    (A := R) (B := S) (maximalIdeal R).fg_of_isNoetherianRing hmax hres
  let T := AdicCompletion (maximalIdeal S) S
  have hT : RingHom.IsRegular ((algebraMap S T).comp (algebraMap R S)) := by
    convert (hA.2 (q.under A)).comp_ringEquiv e using 1
    exact RingHom.ext fun r ↦ (he r).symm
  have : Module.FaithfullyFlat S T := AdicCompletion.faithfullyFlat_of_le_ringJacobson
    (maximalIdeal S) (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge
  exact RingHom.isRegular_of_comp_of_flat_of_surjectiveOnSpec (algebraMap R S) (algebraMap S T) hT
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
    PrimeSpectrum.comap_surjective_of_faithfullyFlat

end

/-! ### Regularity over a ring with semisimple fibres -/

section

universe u v w x y

open IsLocalRing
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A quotient of a semisimple commutative ring is a localization of it at one element. -/
private theorem exists_isLocalization_away_of_surjective
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsSemisimpleRing R]
    (h : Function.Surjective (algebraMap R S)) :
    ∃ e : R, IsLocalization.Away e S := by
  obtain ⟨e, he, hker⟩ := IsSemisimpleRing.ideal_eq_span_idempotent
    (RingHom.ker (algebraMap R S))
  exact ⟨1 - e, IsLocalization.away_of_isIdempotentElem he.one_sub
    (by simpa only [sub_sub_cancel] using hker) h⟩

/-- If the fibre over `q.under A` decomposes as a finite product of residue fields as in
`Algebra.IsFilteredColimitEtale.exists_fiber_algEquiv_pi_residueField`, then it is semisimple and
the
residue field extension at `q` is separable. -/
private theorem semisimple_fiber_and_isSeparable_of_decomposition
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (q : Ideal B) [q.IsPrime]
    (h : ∃ (n : ℕ) (qs : Fin n → Ideal B) (hqs : ∀ i, (qs i).IsPrime)
        (hlo : ∀ i, (qs i).LiesOver (q.under A)),
      (letI : ∀ i, (qs i).IsPrime := hqs
       letI : ∀ i, Algebra (q.under A).ResidueField (qs i).ResidueField := fun i ↦
         (Ideal.ResidueField.map (q.under A) (qs i) (algebraMap A B) (hlo i).over).toAlgebra
       Nonempty (TensorProduct A (q.under A).ResidueField B ≃ₐ[(q.under A).ResidueField]
           (∀ i, (qs i).ResidueField)) ∧
         (∀ i, Algebra.IsSeparable (q.under A).ResidueField (qs i).ResidueField) ∧
         (∀ i, Algebra.IsAlgebraic (q.under A).ResidueField (qs i).ResidueField)) ∧
      Function.Injective qs ∧
      (∀ q' : Ideal B, ∀ _ : q'.IsPrime, q'.LiesOver (q.under A) ↔ ∃ i, qs i = q')) :
    let p := q.under A
    let : Algebra p.ResidueField q.ResidueField :=
      (Ideal.ResidueField.map p q (algebraMap A B) rfl).toAlgebra
    IsSemisimpleRing (p.Fiber B) ∧ Algebra.IsSeparable p.ResidueField q.ResidueField := by
  dsimp only
  obtain ⟨n, qs, hqs, hlo, hdecomp, _, hall⟩ := h
  let : ∀ i, (qs i).IsPrime := hqs
  let : ∀ i, Algebra (q.under A).ResidueField (qs i).ResidueField := fun i ↦
    (Ideal.ResidueField.map (q.under A) (qs i) (algebraMap A B) (hlo i).over).toAlgebra
  obtain ⟨⟨e⟩, hsep, _⟩ := hdecomp
  refine ⟨e.symm.toRingEquiv.isSemisimpleRing, ?_⟩
  obtain ⟨i, hi⟩ := (hall q inferInstance).mp (inferInstance : q.LiesOver (q.under A))
  cases hi
  exact hsep i

/-- If the fibre of `A → B` at the prime below `q` is semisimple, then it maps onto the residue
field of `q`. -/
private theorem surjective_algHom_fiber_residueField
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal A) [p.IsPrime]
    (q : Ideal B) [q.IsPrime] [IsSemisimpleRing (p.Fiber B)] (f : p.Fiber B →ₐ[B] q.ResidueField) :
    Function.Surjective f := by
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker f).IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal _).mp inferInstance
  intro z
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B ⧸ q) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hb : algebraMap B q.ResidueField b ≠ 0 := by
    rw [Ne, Ideal.algebraMap_residueField_eq_zero, ← Ideal.Quotient.eq_zero_iff_mem]
    exact nonZeroDivisors.ne_zero hy
  obtain ⟨t, i, hi, hti⟩ := Ideal.IsMaximal.exists_inv
    (x := algebraMap B _ b) ‹(RingHom.ker f).IsMaximal› (by rwa [RingHom.mem_ker, AlgHom.commutes])
  have ht : f t * algebraMap B q.ResidueField b = 1 := by
    simpa [RingHom.mem_ker.mp hi] using congrArg f hti
  refine ⟨algebraMap B _ a * t, ?_⟩
  exact (by rw [map_mul, AlgHom.commutes, eq_one_div_of_mul_eq_one_left ht, mul_one_div] :
    f (algebraMap B _ a * t) = algebraMap B q.ResidueField a / algebraMap B q.ResidueField b)

/-- Let `L` be a localization of the `B`-algebra `T`, and let `k` be a field over which `T` is an
algebra. If `T ⊗[B] C` is geometrically regular over `k`, then so is `L ⊗[B] C`. -/
private theorem isGeometricallyRegular_tensorProduct_of_isLocalization
    {k T L B C : Type*} [Field k] [CommRing T] [CommRing L] [CommRing B] [CommRing C]
    [Algebra k T] [Algebra k L] [Algebra B T] [Algebra B L] [Algebra T L] [IsScalarTower k T L]
    [IsScalarTower B T L] [Algebra B C] (M : Submonoid T) [IsLocalization M L]
    [Algebra.IsGeometricallyRegular k (T ⊗[B] C)] :
    Algebra.IsGeometricallyRegular k (L ⊗[B] C) := by
  let g : T ⊗[B] C →ₐ[T] L ⊗[B] C :=
    Algebra.TensorProduct.map (Algebra.ofId T L) (AlgHom.id B C)
  let := g.toRingHom.toAlgebra
  have : IsScalarTower T (T ⊗[B] C) (L ⊗[B] C) :=
    .of_algebraMap_eq fun t ↦ (g.commutes t).symm
  have : IsScalarTower k (T ⊗[B] C) (L ⊗[B] C) := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k T (T ⊗[B] C), IsScalarTower.algebraMap_apply k T]
    exact (g.commutes _).symm
  have := IsLocalization.tensorProduct_tensorProduct B C M L
    (RingHom.ext fun c ↦ show g (1 ⊗ₜ c) = 1 ⊗ₜ c by simp [g])
  exact .of_isLocalization (Algebra.algebraMapSubmonoid (T ⊗[B] C) M)

/-- Let `A → B → C` be ring maps and let `q` be a prime of `B` over `p`. Suppose that the fibre of
`B` at `p` is semisimple, that `κ(q)` is separable over `κ(p)`, and that the fibre of `C` at `p` is
geometrically regular. Then the fibre of `C` at `q` is geometrically regular. -/
private theorem isGeometricallyRegular_fiber_of_isSemisimpleRing
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    [Algebra p.ResidueField q.ResidueField] [IsScalarTower A p.ResidueField q.ResidueField]
    [IsSemisimpleRing (p.Fiber B)]
    [Algebra.IsSeparable p.ResidueField q.ResidueField]
    [Algebra.IsGeometricallyRegular p.ResidueField (p.Fiber C)] :
    Algebra.IsGeometricallyRegular q.ResidueField (q.Fiber C) := by
  let f : p.Fiber B →ₐ[p.ResidueField] q.ResidueField := Algebra.TensorProduct.lift
    (Algebra.ofId _ _) (IsScalarTower.toAlgHom A B q.ResidueField) fun _ _ ↦ Commute.all _ _
  have hf (b : B) : f (algebraMap B _ b) = algebraMap B q.ResidueField b := by
    simp [f, Algebra.TensorProduct.right_algebraMap_apply]
  let := f.toRingHom.toAlgebra
  have : IsScalarTower p.ResidueField (p.Fiber B) q.ResidueField :=
    .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : IsScalarTower B (p.Fiber B) q.ResidueField := .of_algebraMap_eq fun b ↦ (hf b).symm
  obtain ⟨a, _⟩ := exists_isLocalization_away_of_surjective
    (surjective_algHom_fiber_residueField p q (IsScalarTower.toAlgHom B (p.Fiber B) _))
  have : Algebra.IsGeometricallyRegular p.ResidueField (p.Fiber B ⊗[B] C) :=
    .of_algEquiv (Algebra.IsPushout.cancelBaseChangeAlg A p.ResidueField B (p.Fiber B) C).symm
  have := isGeometricallyRegular_tensorProduct_of_isLocalization (k := p.ResidueField)
    (T := p.Fiber B) (L := q.ResidueField) (B := B) (C := C) (.powers a)
  exact (Algebra.isGeometricallyRegular_iff_tower_top_of_isSeparable p.ResidueField _ _).mp this

/-- Let `A → B → C` be ring maps with `B → C` flat. If the fibres of `A → B` are semisimple with
separable residue field extensions and `A → C` is regular, then `B → C` is regular. -/
private theorem isRegularRingHom_of_semisimple_fibers
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] [IsNoetherianRing C] [Module.Flat B C]
    (hB : ∀ (q : Ideal B) [q.IsPrime],
      let p := q.under A
      let : Algebra p.ResidueField q.ResidueField :=
        (Ideal.ResidueField.map p q (algebraMap A B) rfl).toAlgebra
      IsSemisimpleRing (p.Fiber B) ∧ Algebra.IsSeparable p.ResidueField q.ResidueField)
    (hC : RingHom.IsRegular (algebraMap A C)) :
    RingHom.IsRegular (algebraMap B C) := by
  rw [RingHom.isRegular_algebraMap_iff] at hC ⊢
  refine ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, fun q _ ↦
    ⟨q.isNoetherianRing_fiber _, ?_⟩⟩
  obtain ⟨_, _⟩ := hB q
  let := (Ideal.ResidueField.map (q.under A) q (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A (q.under A).ResidueField q.ResidueField :=
    .of_algebraMap_eq fun a ↦ (IsScalarTower.algebraMap_apply A B q.ResidueField a).trans
      (Ideal.ResidueField.map_algebraMap _ _ _ _ a).symm
  have := (hC.2 (q.under A)).2
  exact isGeometricallyRegular_fiber_of_isSemisimpleRing (q.under A) q

end

/-! ### G-rings and henselizations of local rings -/

section

open IsLocalRing
open scoped TensorProduct

universe u v w x

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A Noetherian local ring is a G-ring if and only if the map to its completion at the maximal
ideal is regular. -/
theorem isGRing_iff_isRegularRingHom_completion
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    IsGRing R ↔ RingHom.IsRegular
      (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
  let e : Localization.AtPrime (maximalIdeal R) ≃ₐ[R] R :=
    (IsLocalization.atUnits R (maximalIdeal R).primeCompl
      (fun _ hx ↦ not_not.mp hx)).symm
  constructor
  · intro h
    let : Algebra (Localization.AtPrime (maximalIdeal R))
        (AdicCompletion (maximalIdeal (Localization.AtPrime (maximalIdeal R)))
          (Localization.AtPrime (maximalIdeal R))) := inferInstance
    exact DCAG.RegularRingHom.isRegularRingHom_of_ringEquiv e.toRingEquiv
      (DCAG.FormalFibres.completionRingEquiv e.toRingEquiv)
      (DCAG.FormalFibres.completionRingEquiv_algebraMap e.toRingEquiv)
      (h.2 (maximalIdeal R))
  · refine fun h ↦
      (isGRing_iff_isRegularRingHom_adicCompletion_at_maximal R).mpr fun m hm ↦ ?_
    obtain rfl := IsLocalRing.eq_maximalIdeal hm
    exact DCAG.RegularRingHom.isRegularRingHom_of_ringEquiv e.symm.toRingEquiv
      (DCAG.FormalFibres.completionRingEquiv e.symm.toRingEquiv)
      (DCAG.FormalFibres.completionRingEquiv_algebraMap e.symm.toRingEquiv) h

/-- The residue map of an ordinary henselization is surjective. -/
private theorem residueFieldMap_surjective_of_isHenselization
    (R Rh : Type u) [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh]
    [IsLocalHom (algebraMap R Rh)] :
    Function.Surjective (ResidueField.map (algebraMap R Rh)) := by
  obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv
    (R := R) (L := ResidueField R) (Rh := Rh)
  have heq : ResidueField.map (algebraMap R Rh) = e.toRingHom := RingHom.ext fun z ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective z
    simpa using (he r).symm
  rw [heq]
  exact e.surjective

/-- A local homomorphism from a complete Noetherian local ring to the completion of a Noetherian
local ring is regular if it is formally smooth for the adic topologies. Here it is the map
`R^ → S^` induced by a local map `R → S`. -/
private lemma isRegularRingHom_adicCompletion_of_formallySmoothNAdic
    {R S : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (f : AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal S) S)
    (hf : ∀ x, f (algebraMap R _ x) = algebraMap S _ (algebraMap R S x))
    (hfs : RingHom.FormallySmoothNAdic.{u} f (maximalIdeal (AdicCompletion (maximalIdeal S) S))) :
    RingHom.IsRegular f := by
  have : IsLocalHom f := by
    refine ((IsLocalRing.local_hom_TFAE f).out 3 1).mp ?_
    have hcomp : f.comp (algebraMap R _) = (algebraMap S _).comp (algebraMap R S) := RingHom.ext hf
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hcomp, ← Ideal.map_map]
    exact (Ideal.map_mono (map_maximalIdeal_le (algebraMap R S))).trans
      (AdicCompletion.maximalIdeal_eq_map (R := S)).ge
  exact ((isRegularRingHom_tfae_of_isAdicComplete f).out 4 1).mp hfs

section

variable (R Rh Rsh : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
  (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep] [IsSepClosure (ResidueField R) κsep]
  [IsHenselization R (ResidueField R) Rh] [IsHenselization R κsep Rsh]

include κsep

omit [IsNoetherianRing R] [IsSepClosure (ResidueField R) κsep] in
/-- A local ring maps to its strict henselization through its henselization. -/
private lemma exists_algebra_isScalarTower_isLocalHom_of_isHenselization :
    ∃ _ : Algebra Rh Rsh, IsScalarTower R Rh Rsh ∧ IsLocalHom (algebraMap Rh Rsh) := by
  have : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  have : IsLocalHom (algebraMap R Rsh) := IsHenselization.isLocalHom (L := κsep)
  have : HenselianLocalRing Rsh := IsHenselization.henselian (R := R) (L := κsep)
  have hind := IsHenselization.ind_etale (R := R) (L := ResidueField R) (Rh := Rh)
  have hsurj := residueFieldMap_surjective_of_isHenselization R Rh
  let j : Rh →ₐ[R] Rsh := HenselianLocalRing.indEtaleAlgHom (Sh := Rsh) hind hsurj
  have hj : IsLocalHom j := HenselianLocalRing.isLocalHom_indEtaleAlgHom (Sh := Rsh) hind hsurj
  let := j.toRingHom.toAlgebra
  exact ⟨inferInstance, .of_algebraMap_eq fun r ↦ (j.commutes r).symm, ⟨hj.map_nonunit⟩⟩

/-- For a local G-ring `R`, the maps from `R` to the completions of its henselization and of its
strict henselization are regular. -/
private lemma isRegularRingHom_completion_henselizations (hR : IsGRing R) :
    RingHom.IsRegular (algebraMap R (AdicCompletion (maximalIdeal Rh) Rh)) ∧
      RingHom.IsRegular (algebraMap R (AdicCompletion (maximalIdeal Rsh) Rsh)) := by
  have : IsLocalHom (algebraMap R Rsh) := IsHenselization.isLocalHom (L := κsep)
  obtain ⟨_, _, _⟩ := exists_algebra_isScalarTower_isLocalHom_of_isHenselization R Rh Rsh κsep
  obtain ⟨hn, hc⟩ :=
    isNoetherianRing_iff_henselizations_and_completion_properties.{u, v, u} R Rh Rsh κsep
  have : IsNoetherianRing Rsh := hn.2.mp inferInstance
  obtain ⟨_, _, _, _, _, _, _, e, he, _, _, ⟨f, hf, hfs⟩, _⟩ := hc inferInstance
  have hRC := (isGRing_iff_isRegularRingHom_completion R).mp hR
  refine ⟨?_, ?_⟩
  · convert hRC.comp_ringEquiv e using 1
    exact RingHom.ext fun r ↦ (he r).symm
  · have hreg := isRegularRingHom_adicCompletion_of_formallySmoothNAdic f hf
      (DCAG.Henselization.Shared.formallySmoothNAdic_of_isFormallySmooth f _ _ hfs)
    convert RingHom.IsRegular.comp (algebraMap R _) f hRC hreg (fun p _ ↦ by
      let := (f.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))).toAlgebra
      exact p.isNoetherianRing_fiber _) using 1
    exact RingHom.ext fun r ↦ (hf r).symm

/-- The henselization and the strict henselization of a Noetherian local G-ring, both in the
universe of the ring, are G-rings. -/
private lemma isGRing_henselizations_sameUniverse (hR : IsGRing R) :
    IsGRing Rh ∧ IsGRing Rsh := by
  have hn := isNoetherianRing_iff_henselizations R Rh Rsh κsep
  have : IsNoetherianRing Rh := hn.1.mp inferInstance
  have : IsNoetherianRing Rsh := hn.2.mp inferInstance
  have hreg := isRegularRingHom_completion_henselizations R Rh Rsh κsep hR
  have hfib (p : Ideal R) [p.IsPrime] := henselization_fibres_equiv_pi_residueFields R Rh Rsh κsep p
  exact ⟨(isGRing_iff_isRegularRingHom_completion Rh).mpr (isRegularRingHom_of_semisimple_fibers
      (fun q _ ↦ semisimple_fiber_and_isSeparable_of_decomposition (A := R) q (hfib _).1) hreg.1),
    (isGRing_iff_isRegularRingHom_completion Rsh).mpr (isRegularRingHom_of_semisimple_fibers
      (fun q _ ↦ semisimple_fiber_and_isSeparable_of_decomposition (A := R) q (hfib _).2) hreg.2)⟩

end

/-- A local ring isomorphic to a G-ring is a G-ring. -/
private theorem isGRing_of_local_ringEquiv
    {R : Type u} {S : Type w} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) (h : IsGRing R) :
    IsGRing S := by
  have : IsNoetherianRing R := h.1
  have : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  exact (isGRing_iff_isRegularRingHom_completion S).mpr <|
    DCAG.RegularRingHom.isRegularRingHom_of_ringEquiv e
    (DCAG.FormalFibres.completionRingEquiv e)
    (DCAG.FormalFibres.completionRingEquiv_algebraMap e)
    ((isGRing_iff_isRegularRingHom_completion R).mp h)

/-- The henselization of a local G-ring is a G-ring. -/
private theorem isGRing_henselization
    (R : Type u) (H : Type w)
    [CommRing R] [IsLocalRing R]
    [CommRing H] [IsLocalRing H] [Algebra R H]
    [IsHenselization R (ResidueField R) H]
    (hR : IsGRing R) :
    IsGRing H := by
  let R' := ULift.{w} R
  let H' := ULift.{u} H
  let eR : R' ≃+* R := ULift.ringEquiv
  let eH : H' ≃+* H := ULift.ringEquiv
  have : IsLocalRing R' := eR.symm.isLocalRing
  have : IsLocalRing H' := eH.symm.isLocalRing
  have hR' : IsGRing R' := isGRing_of_local_ringEquiv eR.symm hR
  have : IsNoetherianRing R' := hR'.1
  let : Algebra R' H' := ((algebraMap R H').comp eR.toRingHom).toAlgebra
  let : Algebra (ResidueField R') (ResidueField R) :=
    (ResidueField.mapEquiv eR).toRingHom.toAlgebra
  have : IsHenselization R' (ResidueField R) H' :=
    DCAG.Henselization.Shared.isHenselization_ulift R (ResidueField R) H
  have : IsHenselization R' (ResidueField R') H' :=
    DCAG.Henselization.Shared.isHenselization_of_residueFieldEquiv R' (ResidueField R)
      (ResidueField R') H' (ResidueField.mapEquiv eR) (fun _ ↦ rfl)
  have : IsLocalHom (algebraMap R' H') := IsHenselization.isLocalHom (L := ResidueField R')
  obtain ⟨Hsh, _, _, _, _, _, _, hh, _, hi, _, hr⟩ :=
    exists_strictHenselization R' H'
      (IsHenselization.ind_etale_of_universe_le.{max u w, max u w, 0}
        (R := R') (ResidueField R') (Rh := H'))
      (residueFieldMap_surjective_of_isHenselization R' H')
      (SeparableClosure (ResidueField R'))
  have : IsHenselization R' (SeparableClosure (ResidueField R')) Hsh :=
    IsHenselization.of_ind_etale.{max u w, max u w, 0} hh hi hr
  exact isGRing_of_local_ringEquiv eH
    (isGRing_henselizations_sameUniverse R' H' Hsh (SeparableClosure (ResidueField R')) hR').1

/-- The strict henselization of a local G-ring is a G-ring. -/
private theorem isGRing_strictHenselization
    (R : Type u) (L : Type v) (H : Type w)
    [CommRing R] [IsLocalRing R] [Field L] [Algebra (ResidueField R) L]
    [IsSepClosure (ResidueField R) L]
    [CommRing H] [IsLocalRing H] [Algebra R H] [IsHenselization R L H]
    (hR : IsGRing R) : IsGRing H := by
  let R' := ULift.{w} R
  let H' := ULift.{u} H
  let eR : R' ≃+* R := ULift.ringEquiv
  let eH : H' ≃+* H := ULift.ringEquiv
  have : IsLocalRing R' := eR.symm.isLocalRing
  have : IsLocalRing H' := eH.symm.isLocalRing
  have hR' : IsGRing R' := isGRing_of_local_ringEquiv eR.symm hR
  have : IsNoetherianRing R' := hR'.1
  let : Algebra R' H' := ((algebraMap R H').comp eR.toRingHom).toAlgebra
  let : Algebra (ResidueField R') L :=
    ((algebraMap (ResidueField R) L).comp (ResidueField.mapEquiv eR).toRingHom).toAlgebra
  have : IsHenselization R' L H' := DCAG.Henselization.Shared.isHenselization_ulift R L H
  have : IsSepClosure (ResidueField R') L :=
    { sep_closed := IsSepClosure.sep_closed (ResidueField R)
      separable := Algebra.IsSeparable.of_equiv_equiv
        (ResidueField.mapEquiv eR).symm (RingEquiv.refl L) (by
          ext a
          change algebraMap (ResidueField R) L
            ((ResidueField.mapEquiv eR) ((ResidueField.mapEquiv eR).symm a)) = _
          rw [RingEquiv.apply_symm_apply]
          rfl) }
  obtain ⟨Rh, _, _, _, hh⟩ := IsLocalRing.exists_isHenselization_residueField R'
  have := hh
  exact isGRing_of_local_ringEquiv eH
    (isGRing_henselizations_sameUniverse R' Rh H' L hR').2

/-- The henselization and strict henselization of a local G-ring are G-rings. -/
@[stacks 07QR]
theorem isGRing_henselization_and_strictHenselization
    (R : Type u) (Rh : Type w) (Rsh : Type x)
    [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R (ResidueField R) Rh]
    [IsHenselization R κsep Rsh]
    (hR : IsGRing R) :
    IsGRing Rh ∧ IsGRing Rsh :=
  ⟨isGRing_henselization R Rh hR, isGRing_strictHenselization R κsep Rsh hR⟩

end

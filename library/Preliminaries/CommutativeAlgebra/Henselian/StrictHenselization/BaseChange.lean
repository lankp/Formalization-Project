/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselization/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
import Mathlib.Algebra.Colimit.Ring
import Mathlib.RingTheory.RingHom.QuasiFinite
import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan

/-!
# The strict henselization as a base change of the henselization

## Main results

* `HenselianLocalRing.of_ringEquiv`, `HenselianLocalRing.of_isIntegral`: a ring isomorphic to a
  henselian local ring, or a local ring integral over one, is henselian.
* `IsLocalRing.IsHenselization.exists_algEquiv_tensorProduct_strictHenselization`: let `q` be a
  prime of `S` over the prime `p` of `R` with `κ(p) = κ(q)`. Then
  `(S_q)^{sh} = (S_q)^h ⊗_{(R_p)^h} (R_p)^{sh}`.

## References

* [StacksProject 0C2Z](https://stacks.math.columbia.edu/tag/0C2Z)
-/

@[expose] public section

open IsLocalRing DCAG.Henselization.Shared

universe u v w x y z t

/-- Let `A` be a local, ind-étale `R`-algebra and `B` a henselian local `R`-algebra. A map of the
residue fields over `R` lifts to a unique map of `R`-algebras `A → B`. -/
private theorem existsUnique_lift_of_ind_etale {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [IsLocalRing A] [HenselianLocalRing B]
    [Algebra R A] [Algebra R B]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v} (CommAlgCat.of R (ULift.{u} A)))
    (φ : ResidueField A →+* ResidueField B)
    (hφ : ∀ r, φ (residue A (algebraMap R A r)) = residue B (algebraMap R B r)) :
    ∃! f : A →ₐ[R] B, ∀ a, residue B (f a) = φ (residue A a) :=
  HenselianLocalRing.existsUnique_algHom_residue_of_ind_etale hind
    { toRingHom := φ.comp (residue A), commutes' := hφ }

/-- Two maps from an ind-étale algebra to a henselian local ring that agree in the residue field are
equal. -/
private theorem algHom_ext_of_residue {R : Type u} {A : Type v} {B : Type w} [CommRing R]
    [CommRing A] [CommRing B] [HenselianLocalRing B] [Algebra R A] [Algebra R B]
    (hind : (CommAlgCat.etale.{max u v} R).ind.{max u v} (CommAlgCat.of R (ULift.{u} A)))
    (f g : A →ₐ[R] B) (h : ∀ a, residue B (f a) = residue B (g a)) : f = g :=
  (HenselianLocalRing.existsUnique_algHom_residue_of_ind_etale hind
    ((IsScalarTower.toAlgHom R B (ResidueField B)).comp f)).unique (fun _ ↦ rfl) fun a ↦ (h a).symm

/-- Uniqueness of the henselization, with independent universes. Two henselian ind-étale
`R`-algebras whose residue fields are identified with a common field `K`, compatibly with the
structure maps from `R`, are isomorphic over `R` by an isomorphism inducing the identity of `K`. -/
@[stacks 08HT "existence"]
theorem IsLocalRing.IsHenselization.exists_algEquiv_of_residueFieldEquiv
    {R : Type u} {A : Type v} {B : Type w}
    {K : Type x} [CommRing R] [CommRing A] [CommRing B] [Field K] [HenselianLocalRing A]
    [HenselianLocalRing B] [Algebra R A] [Algebra R B]
    (hA : (CommAlgCat.etale.{max u v} R).ind.{max u v} (CommAlgCat.of R (ULift.{u} A)))
    (hB : (CommAlgCat.etale.{max u w} R).ind.{max u w} (CommAlgCat.of R (ULift.{u} B)))
    (eA : K ≃+* ResidueField A) (eB : K ≃+* ResidueField B)
    (he : ∀ r, eA.symm (residue A (algebraMap R A r)) = eB.symm (residue B (algebraMap R B r))) :
    ∃ e : A ≃ₐ[R] B, ∀ a, eB.symm (residue B (e a)) = eA.symm (residue A a) := by
  obtain ⟨f, hf, -⟩ := existsUnique_lift_of_ind_etale hA (eA.symm.trans eB).toRingHom fun r ↦ by
    change eB (eA.symm (residue A (algebraMap R A r))) = _
    rw [he, eB.apply_symm_apply]
  obtain ⟨g, hg, -⟩ := existsUnique_lift_of_ind_etale hB (eB.symm.trans eA).toRingHom fun r ↦ by
    change eA (eB.symm (residue B (algebraMap R B r))) = _
    rw [← he, eA.apply_symm_apply]
  have hfg : f.comp g = AlgHom.id R B :=
    algHom_ext_of_residue hB _ _ fun b ↦ by
      simp only [AlgHom.comp_apply, hf, hg, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.trans_apply, eA.symm_apply_apply, eB.apply_symm_apply, AlgHom.coe_id, id_eq]
  have hgf : g.comp f = AlgHom.id R A :=
    algHom_ext_of_residue hA _ _ fun a ↦ by
      simp only [AlgHom.comp_apply, hf, hg, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.trans_apply, eB.symm_apply_apply, eA.apply_symm_apply, AlgHom.coe_id, id_eq]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, fun a ↦ ?_⟩
  change eB.symm (residue B (f a)) = _
  rw [hf]
  exact eB.symm_apply_apply _

/-- A ring isomorphic to a henselian local ring is henselian. -/
theorem HenselianLocalRing.of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [HenselianLocalRing A] (e : A ≃+* B) : HenselianLocalRing B := by
  have : IsLocalRing B := e.isLocalRing
  exact .of_forall_finset fun s ↦ ⟨A, inferInstance, inferInstance, e, inferInstance,
    fun x _ ↦ e.surjective x⟩

/-- A local ring that is integral over a henselian local ring is henselian. -/
theorem HenselianLocalRing.of_isIntegral {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [IsLocalRing B] [Algebra A B] [Algebra.IsIntegral A B] :
    HenselianLocalRing B := by
  refine .of_forall_finset fun s ↦ ?_
  -- a finite set generates a finite subalgebra
  let S := Algebra.adjoin A (s : Set B)
  have : Module.Finite A S := Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet
    fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : Algebra.IsIntegral S B := .tower_top A
  have : IsLocalRing S := RingHom.domain_isLocalRing (algebraMap S B)
  have : HenselianLocalRing S :=
    ((henselianLocalRing_and_finite_of_finite_of_quasiFiniteAt.{u, v, u} A).2.1 S inferInstance).1
  have : IsLocalHom (algebraMap S B) := ((local_hom_TFAE _).out 5 1 rfl rfl).mp
    (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := S) (maximalIdeal B)))
  exact ⟨S, inferInstance, inferInstance, algebraMap S B, inferInstance,
    fun x hx ↦ ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩⟩

namespace IsLocalRing.IsHenselization

variable {R : Type u} [CommRing R] [IsLocalRing R] {H : Type x} [CommRing H] [IsLocalRing H]
  [Algebra R H]

/-- An algebra map out of a local `R`-algebra whose maximal ideal is generated by that of `R`, to a
local `R`-algebra with local structure map, is local. -/
private theorem isLocalHom_algHom_of_map_eq {A : Type x} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra R A] [Algebra R B] [IsLocalHom (algebraMap R B)]
    (hm : (maximalIdeal R).map (algebraMap R A) = maximalIdeal A) (f : A →ₐ[R] B) :
    IsLocalHom f.toRingHom := by
  have hm' : (maximalIdeal A).map f.toRingHom ≤ maximalIdeal B := by
    rw [← hm, Ideal.map_map, AlgHom.toRingHom_eq_coe, f.comp_algebraMap]
    exact Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap (algebraMap R B)).ge
  exact ((local_hom_TFAE f.toRingHom).out 4 1).mp fun a ha ↦ hm' (Ideal.mem_map_of_mem _ ha)

/-- An algebra map out of a henselization of `R` to a local `R`-algebra with local structure map is
local, since the maximal ideal of the henselization is generated by that of `R`. -/
private theorem isLocalHom_algHom {L : Type w} [Field L] [Algebra (ResidueField R) L]
    [IsHenselization R L H] {B : Type v} [CommRing B] [IsLocalRing B] [Algebra R B]
    [IsLocalHom (algebraMap R B)] (f : H →ₐ[R] B) : IsLocalHom f.toRingHom :=
  isLocalHom_algHom_of_map_eq (map_maximalIdeal (R := R) (L := L)) f

/-- Two algebra maps out of a henselization of `R` into a henselian local `R`-algebra with local
structure map coincide. See also [EGA, IV 18.6.6]. -/
private theorem algHom_ext [IsHenselization R (ResidueField R) H] {B : Type v} [CommRing B]
    [HenselianLocalRing B] [Algebra R B] [IsLocalHom (algebraMap R B)] (f g : H →ₐ[R] B) :
    f = g := by
  obtain ⟨e, he⟩ := exists_residueFieldEquiv (R := R) (L := ResidueField R) (Rh := H)
  have := isLocalHom_algHom (L := ResidueField R) f
  have := isLocalHom_algHom (L := ResidueField R) g
  have hres (f : H →ₐ[R] B) [IsLocalHom f.toRingHom] (a : H) :
      residue B (f a) = ResidueField.map f.toRingHom (residue H a) :=
    (ResidueField.map_residue _ a).symm
  refine algHom_ext_of_residue (ind_etale (R := R) (L := ResidueField R) (Rh := H)) f g fun a ↦ ?_
  obtain ⟨r, hr⟩ := residue_surjective (e.symm (residue H a))
  have h : residue H (algebraMap R H r) = residue H a := by
    rw [← he r, Algebra.algebraMap_self, RingHom.id_apply, hr, RingEquiv.apply_symm_apply]
  rw [hres g, hres f, ← h, ← hres g, ← hres f, f.commutes, g.commutes]

/-- An `R`-algebra map into a henselian local `R`-algebra with local structure map, from an
`R`-algebra `X` which is also an `H`-algebra, is determined on `H` by the structure maps. -/
private theorem algHom_apply_algebraMap [IsHenselization R (ResidueField R) H] {X : Type y}
    {Y : Type v} [CommRing X] [CommRing Y] [HenselianLocalRing Y] [Algebra R X] [Algebra R Y]
    [Algebra H X] [Algebra H Y] [IsScalarTower R H X] [IsScalarTower R H Y]
    [IsLocalHom (algebraMap R Y)] (f : X →ₐ[R] Y) (a : H) :
    f (algebraMap H X a) = algebraMap H Y a :=
  AlgHom.congr_fun
    (algHom_ext (f.comp (IsScalarTower.toAlgHom R H X)) (IsScalarTower.toAlgHom R H Y)) a

end IsLocalRing.IsHenselization

open scoped TensorProduct

/-- An ind-étale local `R`-algebra `B` over a henselian local `R`-algebra `H` is integral over `H`:
an element of `B` comes from an étale `R`-algebra `A`, and `H ⊗[R] A` is finite over `H` at the
prime below the maximal ideal of `B`. -/
private theorem isIntegral_of_ind_etale {R : Type u} {H : Type v} {B : Type w} [CommRing R]
    [CommRing H] [CommRing B] [HenselianLocalRing H] [IsLocalRing B] [Algebra R H] [Algebra R B]
    [Algebra H B] [IsScalarTower R H B] [IsLocalHom (algebraMap H B)]
    (hind : (CommAlgCat.etale.{max u w} R).ind.{max u w} (CommAlgCat.of R (ULift.{u} B))) :
    Algebra.IsIntegral H B := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨J, _, _, pres, hpres⟩ := hind
  obtain ⟨j, a, ha⟩ := CommAlgCat.exists_app_eq pres.isColimit (ULift.up b)
  let A := pres.diag.obj j
  have : Algebra.Etale R A := hpres j
  let Φ : H ⊗[R] A →ₐ[H] B := Algebra.TensorProduct.lift (Algebra.ofId H B)
    (ULift.algEquiv.toAlgHom.comp (pres.ι.app j).hom) fun _ _ ↦ .all _ _
  let q : Ideal (H ⊗[R] A) := (maximalIdeal B).comap Φ.toRingHom
  have : q.LiesOver (maximalIdeal H) := ⟨by
    rw [Ideal.under_def, Ideal.comap_comap, AlgHom.toRingHom_eq_coe, Φ.comp_algebraMap,
      maximalIdeal_comap]⟩
  have := ((HenselianLocalRing.henselianLocalRing_and_finite_of_finite_of_quasiFiniteAt H).2.2.1
    (H ⊗[R] A) inferInstance q inferInstance (Localization.AtPrime q)).2
  let Ψ : Localization.AtPrime q →ₐ[H] B := IsLocalization.liftAlgHom (M := q.primeCompl) (f := Φ)
    fun y ↦ notMem_maximalIdeal.mp y.2
  have hΨ : Ψ (algebraMap (H ⊗[R] A) _ (1 ⊗ₜ a)) = b := by
    refine (IsLocalization.lift_eq _ _).trans ?_
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact congrArg ULift.down ha
  exact hΨ ▸ (Algebra.IsIntegral.isIntegral (R := H) _).map Ψ

section TensorProduct

variable (A : Type x) (B : Type y) (C : Type z) [CommRing A] [CommRing B] [CommRing C]
  [IsLocalRing A] [IsLocalRing C] [Algebra A B] [Algebra A C]

/-- The closed fibre of `B ⊗[A] C` over `B` is the residue field of `C`, when `A → B` induces an
isomorphism of residue fields and `𝔪_A C = 𝔪_C`. -/
private theorem exists_quotient_tensorProduct_equiv [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (hres : Function.Bijective (ResidueField.map (algebraMap A B)))
    (hm : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    Nonempty (((B ⊗[A] C) ⧸ (maximalIdeal B).map (algebraMap B (B ⊗[A] C))) ≃+*
      ResidueField C) := by
  let eAB : ResidueField A ≃ₐ[A] ResidueField B :=
    { RingEquiv.ofBijective (ResidueField.map (algebraMap A B)) hres with
      commutes' := fun a ↦ ResidueField.map_residue (algebraMap A B) a }
  exact ⟨(Algebra.TensorProduct.quotIdealMapEquivQuotTensor (B ⊗[A] C)
    (maximalIdeal B)).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange A B (ResidueField B) (ResidueField B)
      C).toRingEquiv.trans
    ((Algebra.TensorProduct.congr eAB.symm (AlgEquiv.refl (R := A) (A₁ := C))).toRingEquiv.trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor C (maximalIdeal A)).symm.toRingEquiv.trans
      (Ideal.quotEquivOfEq hm))))⟩

/-- If `B` is henselian, `A → B` induces an isomorphism of residue fields, `C` is integral over `A`
and `𝔪_A C = 𝔪_C`, then `B ⊗[A] C` is a henselian local ring with maximal ideal `𝔪_B (B ⊗[A] C)`:
its closed fibre over `B` is a field, and it is integral over `B`. -/
private theorem henselianLocalRing_tensorProduct [HenselianLocalRing B]
    [IsLocalHom (algebraMap A B)] [Algebra.IsIntegral A C]
    (hres : Function.Bijective (ResidueField.map (algebraMap A B)))
    (hm : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C) :
    ∃ _ : HenselianLocalRing (B ⊗[A] C),
      (maximalIdeal B).map (algebraMap B (B ⊗[A] C)) = maximalIdeal (B ⊗[A] C) := by
  let I : Ideal (B ⊗[A] C) := (maximalIdeal B).map (algebraMap B (B ⊗[A] C))
  obtain ⟨E⟩ := exists_quotient_tensorProduct_equiv A B C hres hm
  have hI : I.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr
    (E.toMulEquiv.isField (Field.toIsField (ResidueField C)))
  have : IsLocalRing (B ⊗[A] C) := .of_unique_max_ideal ⟨I, hI, fun J hJ ↦
    (hI.eq_of_le hJ.ne_top (Ideal.map_le_iff_le_comap.mpr
      (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal J)).ge)).symm⟩
  exact ⟨HenselianLocalRing.of_isIntegral (A := B), eq_maximalIdeal hI⟩

end TensorProduct

namespace IsLocalRing.IsHenselization

section BaseChange

variable {Rp : Type u} [CommRing Rp] [IsLocalRing Rp] {Sq : Type v} [CommRing Sq] [IsLocalRing Sq]
  [Algebra Rp Sq] [IsLocalHom (algebraMap Rp Sq)]
  {ksep : Type w} [Field ksep] [Algebra (ResidueField Rp) ksep] [Algebra (ResidueField Sq) ksep]
  {Rh : Type x} [CommRing Rh] [IsLocalRing Rh] [Algebra Rp Rh]
  [IsHenselization Rp (ResidueField Rp) Rh]
  {Sh : Type y} [CommRing Sh] [IsLocalRing Sh] [Algebra Sq Sh]
  [IsHenselization Sq (ResidueField Sq) Sh] [Algebra Rp Sh] [Algebra Rh Sh]
  [IsScalarTower Rp Rh Sh] [IsScalarTower Rp Sq Sh]
  {Rsh : Type z} [CommRing Rsh] [IsLocalRing Rsh] [Algebra Rp Rsh] [Algebra Rh Rsh]
  [IsScalarTower Rp Rh Rsh] [IsHenselization Rp ksep Rsh]
  {Ssh : Type t} [CommRing Ssh] [IsLocalRing Ssh] [Algebra Sq Ssh] [Algebra Sh Ssh]
  [Algebra Rp Ssh] [Algebra Rh Ssh] [IsScalarTower Sq Sh Ssh] [IsScalarTower Rp Sq Ssh]
  [IsScalarTower Rp Rh Ssh] [IsScalarTower Rh Sh Ssh] [IsHenselization Sq ksep Ssh]

/-- The map `(R_p)^{sh} → (S_q)^{sh}` over `(R_p)^h` inducing `eSsh ∘ eRsh⁻¹` on residue
fields. -/
private theorem exists_strictHenselization_algHom
    (hksep : ∀ a, algebraMap (ResidueField Sq) ksep (ResidueField.map (algebraMap Rp Sq) a) =
      algebraMap (ResidueField Rp) ksep a)
    (eRsh : ksep ≃+* ResidueField Rsh) (heRsh : ∀ a, eRsh (algebraMap (ResidueField Rp) ksep
      (residue Rp a)) = residue Rsh (algebraMap Rp Rsh a))
    (eSsh : ksep ≃+* ResidueField Ssh) (heSsh : ∀ b, eSsh (algebraMap (ResidueField Sq) ksep
      (residue Sq b)) = residue Ssh (algebraMap Sq Ssh b)) :
    ∃ g : Rsh →ₐ[Rh] Ssh, ∀ a, residue Ssh (g a) = (eRsh.symm.trans eSsh) (residue Rsh a) := by
  have := henselian (R := Sq) (L := ksep) (Rh := Ssh)
  have := isLocalHom (R := Sq) (L := ksep) (Rh := Ssh)
  have : IsLocalHom (algebraMap Rp Ssh) := by
    rw [IsScalarTower.algebraMap_eq Rp Sq Ssh]; infer_instance
  obtain ⟨g₀, hg₀, -⟩ := existsUnique_lift_of_ind_etale
    (ind_etale (R := Rp) (L := ksep) (Rh := Rsh))
    (eRsh.symm.trans eSsh).toRingHom fun r ↦ by
      rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.trans_apply, ← heRsh,
        RingEquiv.symm_apply_apply, IsScalarTower.algebraMap_apply Rp Sq Ssh, ← heSsh,
        ← ResidueField.map_residue, hksep]
  exact ⟨{ g₀.toRingHom with commutes' := fun a ↦ algHom_apply_algebraMap g₀ a }, hg₀⟩

omit [IsHenselization Rp (ResidueField Rp) Rh] in
/-- The map of henselizations `(R_p)^h → (S_q)^h` induces an isomorphism of residue fields when
`R_p → S_q` does. -/
private theorem bijective_residueField_map_henselization [IsLocalHom (algebraMap Rh Sh)]
    (hres : Function.Bijective (ResidueField.map (algebraMap Rp Sq))) :
    Function.Bijective (ResidueField.map (algebraMap Rh Sh)) := by
  refine ⟨RingHom.injective _, fun b ↦ ?_⟩
  obtain ⟨eS, heS⟩ := exists_residueFieldEquiv (R := Sq) (L := ResidueField Sq) (Rh := Sh)
  obtain ⟨c, hc⟩ := hres.2 (eS.symm b)
  obtain ⟨r, rfl⟩ := residue_surjective c
  refine ⟨residue Rh (algebraMap Rp Rh r), ?_⟩
  rw [ResidueField.map_residue, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply Rp Sq Sh, ← heS, Algebra.algebraMap_self, RingHom.id_apply,
    ← ResidueField.map_residue, hc, RingEquiv.apply_symm_apply]

include Rp ksep in
/-- `(R_p)^{sh}` is integral over `(R_p)^h` and its maximal ideal is generated by that of
`(R_p)^h`. -/
private theorem isIntegral_and_map_maximalIdeal :
    Algebra.IsIntegral Rh Rsh ∧
      (maximalIdeal Rh).map (algebraMap Rh Rsh) = maximalIdeal Rsh := by
  have := henselian (R := Rp) (L := ResidueField Rp) (Rh := Rh)
  have := isLocalHom (R := Rp) (L := ksep) (Rh := Rsh)
  have : IsLocalHom (algebraMap Rh Rsh) :=
    isLocalHom_algHom (L := ResidueField Rp) (IsScalarTower.toAlgHom Rp Rh Rsh)
  refine ⟨isIntegral_of_ind_etale (ind_etale (R := Rp) (L := ksep) (Rh := Rsh)), ?_⟩
  rw [← map_maximalIdeal (R := Rp) (L := ResidueField Rp), Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, map_maximalIdeal (L := ksep)]

variable [HenselianLocalRing (Sh ⊗[Rh] Rsh)]

variable (Sh) in
/-- The map `Sh ⊗[Rh] Rsh → Ssh` induced by `g : Rsh → Ssh`. -/
private noncomputable abbrev tensorLift (g : Rsh →ₐ[Rh] Ssh) : Sh ⊗[Rh] Rsh →ₐ[Sh] Ssh :=
  AlgHom.liftEquiv Rh Sh Rsh Ssh g

omit [IsLocalRing Rh] [IsHenselization Rp (ResidueField Rp) Rh] [IsLocalRing Sh]
  [IsHenselization Sq (ResidueField Sq) Sh] [IsLocalRing Rsh] [IsHenselization Rp ksep Rsh]
  [IsLocalRing Ssh] [IsHenselization Sq ksep Ssh] [HenselianLocalRing (Sh ⊗[Rh] Rsh)] in
/-- `tensorLift Sh g` restricts to `g` on `Rsh`. -/
private theorem tensorLift_includeRight (g : Rsh →ₐ[Rh] Ssh) (a : Rsh) :
    tensorLift Sh g (Algebra.TensorProduct.includeRight a) = g a := by
  simp [tensorLift]

omit [IsLocalRing Rh] [IsLocalRing Rsh] in
/-- The map `Sh ⊗[Rh] Rsh → Ssh` induced by `g` is local. -/
private theorem isLocalHom_tensorLift [IsLocalHom (algebraMap Sh Ssh)]
    (hmT : (maximalIdeal Sh).map (algebraMap Sh (Sh ⊗[Rh] Rsh)) = maximalIdeal (Sh ⊗[Rh] Rsh))
    (g : Rsh →ₐ[Rh] Ssh) : IsLocalHom (tensorLift Sh g).toRingHom :=
  isLocalHom_algHom_of_map_eq hmT _

include Sq ksep in
omit [IsLocalRing Rh] in
/-- The map `F : Sh ⊗[Rh] Rsh → Ssh` induced by `g` reflects equality of residues if `g` is an
isomorphism on residue fields, and there is a map back that is inverse to it on residue fields. -/
private theorem exists_algHom_residue_tensorLift_eq [IsLocalHom (algebraMap Sh Ssh)]
    (hmT : (maximalIdeal Sh).map (algebraMap Sh (Sh ⊗[Rh] Rsh)) = maximalIdeal (Sh ⊗[Rh] Rsh))
    (φ : ResidueField Rsh ≃+* ResidueField Ssh) (g : Rsh →ₐ[Rh] Ssh)
    (hg : ∀ a, residue Ssh (g a) = φ (residue Rsh a)) :
    (∀ a b, residue Ssh (tensorLift Sh g a) = residue Ssh (tensorLift Sh g b) →
      residue _ a = residue _ b) ∧
    ∃ i : Ssh →ₐ[Sh] Sh ⊗[Rh] Rsh, ∀ a, residue Ssh (tensorLift Sh g (i a)) = residue Ssh a := by
  have := isLocalHom_tensorLift hmT g
  have hres (a) : ResidueField.map (tensorLift Sh g).toRingHom (residue _ a) =
    residue Ssh (tensorLift Sh g a) := ResidueField.map_residue _ a
  let eF : ResidueField (Sh ⊗[Rh] Rsh) ≃+* ResidueField Ssh :=
    RingEquiv.ofBijective _ ⟨RingHom.injective _, fun b ↦ by
      obtain ⟨a, ha⟩ := residue_surjective (φ.symm b)
      exact ⟨residue _ (Algebra.TensorProduct.includeRight a), by
        rw [hres, tensorLift_includeRight, hg, ha, φ.apply_symm_apply]⟩⟩
  have heF (a) : eF (residue _ a) = residue Ssh (tensorLift Sh g a) := hres a
  refine ⟨fun a b h ↦ eF.injective ((heF a).trans (h.trans (heF b).symm)), ?_⟩
  have : IsLocalHom (algebraMap Sh (Sh ⊗[Rh] Rsh)) :=
    ((local_hom_TFAE _).out 4 1).mp fun a ha ↦ hmT ▸ Ideal.mem_map_of_mem _ ha
  have := isLocalHom (R := Sq) (L := ResidueField Sq) (Rh := Sh)
  have : IsLocalHom (algebraMap Sq (Sh ⊗[Rh] Rsh)) := by
    rw [IsScalarTower.algebraMap_eq Sq Sh]; infer_instance
  obtain ⟨i, hi, -⟩ := existsUnique_lift_of_ind_etale
    (ind_etale (R := Sq) (L := ksep) (Rh := Ssh)) eF.symm.toRingHom fun b ↦
      (eF.symm_apply_eq).mpr <| by
        rw [heF, IsScalarTower.algebraMap_apply Sq Sh (Sh ⊗[Rh] Rsh) b, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply Sq Sh Ssh b]
  exact ⟨{ i.toRingHom with commutes' := fun b ↦ algHom_apply_algebraMap i b },
    fun a ↦ (heF _).symm.trans (eF.symm_apply_eq.mp (hi a).symm).symm⟩

include Rp Sq ksep in
omit [Algebra Rp Sq] [IsLocalHom (algebraMap Rp Sq)] [IsScalarTower Rp Sq Sh] [Algebra Rp Ssh]
  [IsScalarTower Rp Sq Ssh] [IsScalarTower Rp Rh Ssh] [IsLocalRing Rh] in
/-- Let the maximal ideal of `Sh` generate that of the henselian local ring `Sh ⊗[Rh] Rsh`. If
`g : Rsh → Ssh` induces an isomorphism on residue fields, then the induced map `Sh ⊗[Rh] Rsh → Ssh`
is an isomorphism. -/
private theorem exists_algEquiv_of_residue_eq [IsLocalHom (algebraMap Sh Ssh)]
    (hmT : (maximalIdeal Sh).map (algebraMap Sh (Sh ⊗[Rh] Rsh)) = maximalIdeal (Sh ⊗[Rh] Rsh))
    (φ : ResidueField Rsh ≃+* ResidueField Ssh) (g : Rsh →ₐ[Rh] Ssh)
    (hg : ∀ a, residue Ssh (g a) = φ (residue Rsh a)) :
    ∃ e : Ssh ≃ₐ[Sh] Sh ⊗[Rh] Rsh, ∀ a, e (g a) = Algebra.TensorProduct.includeRight a := by
  obtain ⟨hinj, i, hi⟩ := exists_algHom_residue_tensorLift_eq (Sq := Sq) (ksep := ksep) hmT φ g hg
  have := henselian (R := Sq) (L := ksep) (Rh := Ssh)
  have hFi : (tensorLift Sh g).comp i = AlgHom.id Sh Ssh :=
    AlgHom.restrictScalars_injective Sq <| algHom_ext_of_residue
      (ind_etale (R := Sq) (L := ksep) (Rh := Ssh))
      _ ((AlgHom.id Sh Ssh).restrictScalars Sq) hi
  have hig (a : Rsh) : i (g a) = Algebra.TensorProduct.includeRight a := AlgHom.congr_fun
    (algHom_ext_of_residue (ind_etale (R := Rp) (L := ksep) (Rh := Rsh))
      (((i.restrictScalars Rh).comp g).restrictScalars Rp)
      (Algebra.TensorProduct.includeRight.restrictScalars Rp) fun a ↦ hinj _ _ <|
        (hi (g a)).trans (congrArg _ (tensorLift_includeRight g a).symm)) a
  refine ⟨AlgEquiv.ofAlgHom i (tensorLift Sh g)
    ((AlgHom.liftEquiv Rh Sh Rsh _).symm.injective ?_) hFi, hig⟩
  ext a
  exact (congrArg i (tensorLift_includeRight (Sh := Sh) g a)).trans (hig a)

omit [HenselianLocalRing (Sh ⊗[Rh] Rsh)] in
/-- Let `Rp → Sq` be a local map of local rings inducing an isomorphism of residue fields, and let
`κ^sep` be a common separable algebraic closure of them. Then there is a local map `Rsh → Ssh` over
`Rh` inducing the identity of `κ^sep`, and it identifies `Ssh` with `Sh ⊗[Rh] Rsh`. -/
theorem exists_algEquiv_tensorProduct_strictHenselization
    (hres : Function.Bijective (ResidueField.map (algebraMap Rp Sq)))
    (hksep : ∀ a, algebraMap (ResidueField Sq) ksep (ResidueField.map (algebraMap Rp Sq) a) =
      algebraMap (ResidueField Rp) ksep a)
    (eRsh : ksep ≃+* ResidueField Rsh) (heRsh : ∀ a, eRsh (algebraMap (ResidueField Rp) ksep
      (residue Rp a)) = residue Rsh (algebraMap Rp Rsh a))
    (eSsh : ksep ≃+* ResidueField Ssh) (heSsh : ∀ b, eSsh (algebraMap (ResidueField Sq) ksep
      (residue Sq b)) = residue Ssh (algebraMap Sq Ssh b)) :
    ∃ g : Rsh →ₐ[Rh] Ssh, IsLocalHom g ∧
      (∀ a, eSsh.symm (residue Ssh (g a)) = eRsh.symm (residue Rsh a)) ∧
      ∃ e : Ssh ≃ₐ[Sh] Sh ⊗[Rh] Rsh, ∀ a, e (g a) = Algebra.TensorProduct.includeRight a := by
  have := isLocalHom (R := Sq) (L := ResidueField Sq) (Rh := Sh)
  have : IsLocalHom (algebraMap Rp Sh) := by
    rw [IsScalarTower.algebraMap_eq Rp Sq Sh]; infer_instance
  have : IsLocalHom (algebraMap Rh Sh) :=
    isLocalHom_algHom (L := ResidueField Rp) (IsScalarTower.toAlgHom Rp Rh Sh)
  have := henselian (R := Sq) (L := ResidueField Sq) (Rh := Sh)
  have : IsLocalHom (algebraMap Sh Ssh) :=
    have := isLocalHom (R := Sq) (L := ksep) (Rh := Ssh)
    isLocalHom_algHom (L := ResidueField Sq) (IsScalarTower.toAlgHom Sq Sh Ssh)
  obtain ⟨g, hg⟩ := exists_strictHenselization_algHom (Rh := Rh) (Sq := Sq) hksep eRsh heRsh eSsh
    heSsh
  obtain ⟨_, hm⟩ :=
    isIntegral_and_map_maximalIdeal (Rp := Rp) (Rh := Rh) (Rsh := Rsh) (ksep := ksep)
  obtain ⟨_, hmT⟩ := henselianLocalRing_tensorProduct Rh Sh Rsh
    (bijective_residueField_map_henselization hres) hm
  exact ⟨g, ⟨(isLocalHom_of_residue_eq g.toRingHom (eRsh.symm.trans eSsh).toRingHom
    hg).map_nonunit⟩, fun a ↦ by simp [hg],
    exists_algEquiv_of_residue_eq (Rp := Rp) (Sq := Sq) (ksep := ksep) hmT _ g hg⟩

end BaseChange

end IsLocalRing.IsHenselization

open IsLocalRing.IsHenselization in
/-- Let `q` be a prime of `S` over the prime `p` of `R` with `κ(p) = κ(q)`, and let `κ^sep` be a
separable algebraic closure. The local map `(R_p)^{sh} → (S_q)^{sh}` over `(R_p)^h` that induces the
identity of `κ^sep` gives an isomorphism `(S_q)^h ⊗_{(R_p)^h} (R_p)^{sh} ≅ (S_q)^{sh}`. -/
@[stacks 0C2Z]
theorem IsLocalRing.IsHenselization.exists_algEquiv_tensorProduct_strictHenselization_atPrime
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (q : Ideal S)
    [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    (hres : Function.Bijective
      (ResidueField.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))))
    (ksep : Type w) [Field ksep] [Algebra (ResidueField (Localization.AtPrime p)) ksep]
    [Algebra (ResidueField (Localization.AtPrime q)) ksep]
    [IsSepClosure (ResidueField (Localization.AtPrime p)) ksep]
    [IsSepClosure (ResidueField (Localization.AtPrime q)) ksep]
    (hksep : ∀ a, algebraMap (ResidueField (Localization.AtPrime q)) ksep
      (ResidueField.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) a) =
        algebraMap (ResidueField (Localization.AtPrime p)) ksep a)
    (Rh : Type x) [CommRing Rh] [IsLocalRing Rh] [Algebra (Localization.AtPrime p) Rh]
    [IsHenselization (Localization.AtPrime p) (ResidueField (Localization.AtPrime p)) Rh]
    (Sh : Type y) [CommRing Sh] [IsLocalRing Sh] [Algebra (Localization.AtPrime q) Sh]
    [IsHenselization (Localization.AtPrime q) (ResidueField (Localization.AtPrime q)) Sh]
    [Algebra (Localization.AtPrime p) Sh] [Algebra Rh Sh]
    [IsScalarTower (Localization.AtPrime p) Rh Sh]
    [IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) Sh]
    [IsLocalHom (algebraMap Rh Sh)]
    (Rsh : Type z) [CommRing Rsh] [IsLocalRing Rsh] [Algebra (Localization.AtPrime p) Rsh]
    [Algebra Rh Rsh] [IsScalarTower (Localization.AtPrime p) Rh Rsh]
    [IsHenselization (Localization.AtPrime p) ksep Rsh]
    (Ssh : Type t) [CommRing Ssh] [IsLocalRing Ssh] [Algebra (Localization.AtPrime q) Ssh]
    [Algebra Sh Ssh] [Algebra (Localization.AtPrime p) Ssh] [Algebra Rh Ssh]
    [IsScalarTower (Localization.AtPrime q) Sh Ssh]
    [IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q) Ssh]
    [IsScalarTower (Localization.AtPrime p) Rh Ssh] [IsScalarTower Rh Sh Ssh]
    [IsHenselization (Localization.AtPrime q) ksep Ssh]
    (eRsh : ksep ≃+* ResidueField Rsh)
    (heRsh : ∀ a, eRsh (algebraMap (ResidueField (Localization.AtPrime p)) ksep
      (residue (Localization.AtPrime p) a)) =
        residue Rsh (algebraMap (Localization.AtPrime p) Rsh a))
    (eSsh : ksep ≃+* ResidueField Ssh)
    (heSsh : ∀ b, eSsh (algebraMap (ResidueField (Localization.AtPrime q)) ksep
      (residue (Localization.AtPrime q) b)) =
        residue Ssh (algebraMap (Localization.AtPrime q) Ssh b)) :
    ∃ g : Rsh →ₐ[Rh] Ssh, IsLocalHom g ∧
      (∀ a, eSsh.symm (residue Ssh (g a)) = eRsh.symm (residue Rsh a)) ∧
      ∃ e : Ssh ≃ₐ[Sh] Sh ⊗[Rh] Rsh, ∀ a, e (g a) = Algebra.TensorProduct.includeRight a :=
  exists_algEquiv_tensorProduct_strictHenselization hres hksep eRsh heRsh eSsh heSsh

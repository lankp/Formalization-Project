/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/InjectiveDimension/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.CommutativeAlgebra.Ext.DerivedHomFiniteness
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Criteria

/-!
# Finite injective dimension over a Noetherian ring

Let `K` be a bounded below complex over a Noetherian ring with finite cohomology modules. It has
finite injective dimension if and only if `Extⁱ(R/J, K)` vanishes in uniformly high degrees, for
the ideals `J` that contain a fixed ideal in the Jacobson radical. Over a local ring, the residue
field suffices.

## Main results

* `DCAG.InjectiveDimension.hasFiniteInjectiveDimension_iff_quotient_ext_vanishing`: the criterion
  for the quotients `R/J`.
* `DCAG.InjectiveDimension.hasFiniteInjectiveDimension_iff_residueField_ext_vanishing`: the
  criterion for the residue field.

## References

* [Stacks Project, Tag 0DW2](https://stacks.math.columbia.edu/tag/0DW2)
* [Stacks Project, Tag 0AVJ](https://stacks.math.columbia.edu/tag/0AVJ)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace DCAG.InjectiveDimension

universe u v

attribute [local instance] HasDerivedCategory.standard

section

variable {R : Type u} [CommRing R] {L : DerivedCategory (ModuleCat.{v} R)} {b : ℤ}

/-- `Extⁱ(M, L) = 0` for all `i > b`. -/
private def ExtVanishesAbove (L : DerivedCategory (ModuleCat.{v} R)) (b : ℤ)
    (M : ModuleCat.{v} R) : Prop :=
  ∀ i : ℤ, b < i →
    Subsingleton (DerivedCategory.Ext ((singleFunctor (ModuleCat.{v} R) 0).obj M) L i)

/-- The vanishing of `Extⁱ(M, L)` for `i > b` depends only on the isomorphism class of `M`. -/
private lemma ExtVanishesAbove.of_iso {M M' : ModuleCat.{v} R} (h : ExtVanishesAbove L b M')
    (e : M ≅ M') : ExtVanishesAbove L b M := fun i hi ↦
  (((singleFunctor _ 0).mapIso e).homCongr (Iso.refl (L⟦i⟧))).subsingleton_congr.2 (h i hi)

/-- The vanishing of `Extⁱ(M, L)` for `i > b` passes to extensions. -/
private lemma ExtVanishesAbove.of_shortExact {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (h₁ : ExtVanishesAbove L b S.X₁) (h₃ : ExtVanishesAbove L b S.X₃) :
    ExtVanishesAbove L b S.X₂ := fun i hi ↦ subsingleton_of_forall_eq 0 fun z ↦ by
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hS.singleTriangle_distinguished z
    ((h₁ i hi).elim _ _)
  rw [(h₃ i hi).elim g 0, comp_zero]

/-- `Extⁱ(M, L) = 0` if `M = 0`. -/
private lemma ExtVanishesAbove.of_subsingleton (M : ModuleCat.{v} R) [Subsingleton M] :
    ExtVanishesAbove L b M := fun _ _ ↦
  ⟨((singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_subsingleton M)).eq_of_src⟩

/-- Let `J` be an ideal of a Noetherian ring. If `Extⁱ(R/𝔮, L) = 0` for all primes `𝔮 ⊇ J` and all
`i > b`, then the same holds for all finite modules that `J` annihilates. -/
private lemma ExtVanishesAbove.of_quotient_prime [IsNoetherianRing R] [Small.{v} R] (J : Ideal R)
    (h : ∀ q : Ideal R, q.IsPrime → J ≤ q →
      ExtVanishesAbove L b (ModuleCat.of R (Shrink.{v} (R ⧸ q))))
    (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hN : J ≤ Module.annihilator R N) : ExtVanishesAbove L b (ModuleCat.of R N) := by
  revert hN
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R ‹_›
    (motive := fun N _ _ _ ↦ J ≤ Module.annihilator R N →
      ExtVanishesAbove L b (ModuleCat.of R N)) ?_ ?_ ?_
  · exact fun N _ _ _ _ _ ↦ .of_subsingleton _
  · intro N _ _ _ q e hN
    rw [e.annihilator_eq, Ideal.annihilator_quotient] at hN
    exact (h q.asIdeal q.isPrime hN).of_iso
      (e.trans (Shrink.linearEquiv R (R ⧸ q.asIdeal)).symm).toModuleIso
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ hN
    exact .of_shortExact (ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero) hfg hf hg)
      (h₁ (hN.trans (f.annihilator_le_of_injective hf)))
      (h₃ (hN.trans (g.annihilator_le_of_surjective hg)))

/-- If `f` is regular on `M` and `Extⁱ⁺¹(M/fM, L) = 0`, then `f` is surjective on `Extⁱ(M, L)`. -/
private lemma exists_smul_eq_of_isSMulRegular {M : ModuleCat.{v} R} {f : R}
    (hf : IsSMulRegular M f) {i : ℤ}
    (h : Subsingleton (DerivedCategory.Ext ((singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R (QuotSMulTop f M))) L (i + 1)))
    (z : DerivedCategory.Ext ((singleFunctor (ModuleCat.{v} R) 0).obj M) L i) :
    ∃ g, z = f • g := by
  have hS := hf.smulShortComplex_shortExact
  let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{v} R)) i 1 (i + 1) rfl).app L
  have h' : Subsingleton (hS.singleTriangle.obj₃ ⟶ (L⟦i⟧)⟦(1 : ℤ)⟧) :=
    ((Iso.refl _).homCongr e).symm.subsingleton_congr.2 h
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _
    (rot_of_distTriang _ hS.singleTriangle_distinguished) (z⟦(1 : ℤ)⟧') (h'.elim _ _)
  obtain ⟨g, rfl⟩ : ∃ g' : (singleFunctor (ModuleCat.{v} R) 0).obj M ⟶ L⟦i⟧, g'⟦(1 : ℤ)⟧' = g :=
    (shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ)).map_surjective g
  refine ⟨-g, (shiftFunctor (DerivedCategory (ModuleCat.{v} R)) (1 : ℤ)).map_injective ?_⟩
  refine hg.trans ?_
  have hF : (singleFunctor (ModuleCat.{v} R) 0).map (f • 𝟙 M) = f • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  change (-(((singleFunctor (ModuleCat.{v} R) 0).map (f • 𝟙 M))⟦(1 : ℤ)⟧')) ≫ g⟦(1 : ℤ)⟧' = _
  simp only [hF, Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_neg,
    Preadditive.neg_comp, Linear.smul_comp, Category.id_comp, smul_neg]

/-- Let `I` be contained in the Jacobson radical, and let `L` be bounded below with finite
cohomology. If `Extⁱ(R/J, L) = 0` for all `J ⊇ I` and all `i > b`, then the same holds for `R/𝔭`,
for all primes `𝔭`. -/
private lemma ExtVanishesAbove.quotient_prime [IsNoetherianRing R] [Small.{v} R] {I : Ideal R}
    (hI : I ≤ Ideal.jacobson ⊥) {a : ℤ} [L.IsGE a]
    (hL : ∀ k, Module.Finite R ((homologyFunctor (ModuleCat.{v} R) k).obj L))
    (h : ∀ J : Ideal R, I ≤ J → ExtVanishesAbove L b (ModuleCat.of R (Shrink.{v} (R ⧸ J))))
    (p : Ideal R) (hp : p.IsPrime) :
    ExtVanishesAbove L b (ModuleCat.of R (Shrink.{v} (R ⧸ p))) := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  by_cases hIp : I ≤ p
  · exact h p hIp
  obtain ⟨f, hfI, hfp⟩ := Set.not_subset.1 hIp
  let M := ModuleCat.of R (Shrink.{v} (R ⧸ p))
  have hp' : Module.annihilator R M = p := by
    rw [(Shrink.linearEquiv R (R ⧸ p)).annihilator_eq, Ideal.annihilator_quotient]
  have hf : IsSMulRegular M f := by
    refine (LinearEquiv.isSMulRegular_congr (Shrink.linearEquiv R (R ⧸ p)) f).2
      ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun x hx ↦
        (hp.mem_or_mem hx).resolve_left hfp)
  have h₃ : ExtVanishesAbove L b (ModuleCat.of R (QuotSMulTop f M)) :=
    .of_quotient_prime (p ⊔ Ideal.span {f})
      (fun q hq hpq ↦ ih q (lt_of_le_of_ne (le_sup_left.trans hpq) fun hpq' ↦ hfp
        (hpq'.symm ▸ hpq (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))) hq) _
      (sup_le (hp'.ge.trans (LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)))
        ((Ideal.span_singleton_le_iff_mem _).2 (Module.mem_annihilator.2 fun x ↦ by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
          exact (Submodule.Quotient.mk_eq_zero _).2
            (Submodule.smul_mem_pointwise_smul _ _ _ trivial))))
  intro i hi
  have := DerivedHomFiniteness.finite_ext_of_isGE M L a hL i
  have htop := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I
    (⊤ : Submodule R (DerivedCategory.Ext ((singleFunctor (ModuleCat.{v} R) 0).obj M) L i))
    Module.Finite.fg_top (fun z _ ↦ by
      obtain ⟨g, rfl⟩ := exists_smul_eq_of_isSMulRegular hf (h₃ (i + 1) (by lia)) z
      exact Submodule.smul_mem_smul hfI Submodule.mem_top) hI
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top htop.symm)

end

/-- Let `R` be a Noetherian ring, `I` an ideal in its Jacobson radical and `K` in `D⁺(R)` with
finite cohomology. `K` has finite injective dimension if and only if there is `b` with `Extⁱ(R/J, K)
= 0` for all `J ⊇ I` and all `i > b`. -/
@[stacks 0DW2]
theorem hasFiniteInjectiveDimension_iff_quotient_ext_vanishing
    {R : Type u} [CommRing R] [IsNoetherianRing R] [Small.{v} R]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson (⊥ : Ideal R))
    (K : DerivedCategory.Plus (ModuleCat.{v} R))
    (hK : ∀ i : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
        (DerivedCategory.Plus.ι.obj K))) :
    HasFiniteInjectiveDimension (DerivedCategory.Plus.ι.obj K) ↔
      ∃ b : ℤ, ∀ (J : Ideal R), I ≤ J → ∀ i : ℤ, b < i →
        Subsingleton
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
              (ModuleCat.of R (Shrink.{v} (R ⧸ J))))
            (DerivedCategory.Plus.ι.obj K) i) := by
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨b, fun J _ i hi ↦ (hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing
      _ a b).1.1 hab _ i (.inr hi)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := K.2
    have : (DerivedCategory.Plus.ι.obj K).IsGE a := ha
    refine ⟨a, b, (hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing _ a b).1.2 <|
      (hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing _ a b).2.2 fun J i hi ↦ ?_⟩
    rcases hi with hi | hi
    · have := TStructure.t.isGE_shift (DerivedCategory.Plus.ι.obj K) a i (a - i) (by lia)
      exact subsingleton_of_forall_eq 0 fun f ↦ TStructure.t.zero f 0 (a - i) (by lia)
    · exact ExtVanishesAbove.of_quotient_prime ⊥
        (fun q hq _ ↦ .quotient_prime (a := a) hI hK hb q hq) _ bot_le i hi

/-- Let `R` be a Noetherian local ring with residue field `κ`, and `K` in `D⁺(R)` with finite
cohomology. `K` has finite injective dimension if and only if `Extⁱ(κ, K) = 0` for all large `i`. -/
@[stacks 0AVJ]
theorem hasFiniteInjectiveDimension_iff_residueField_ext_vanishing
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    (K : DerivedCategory.Plus (ModuleCat.{v} R))
    (hK : ∀ i : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
        (DerivedCategory.Plus.ι.obj K))) :
    HasFiniteInjectiveDimension (DerivedCategory.Plus.ι.obj K) ↔
      ∃ b : ℤ, ∀ i : ℤ, b < i →
        Subsingleton
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
              (ModuleCat.of R (Shrink.{v} (R ⧸ IsLocalRing.maximalIdeal R))))
            (DerivedCategory.Plus.ι.obj K) i) := by
  rw [hasFiniteInjectiveDimension_iff_quotient_ext_vanishing _
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) K hK]
  refine exists_congr fun b ↦ ⟨fun hb ↦ hb _ le_rfl, fun hb J hJ ↦ ?_⟩
  by_cases hJ' : J = ⊤
  · have : Subsingleton (R ⧸ J) := Ideal.Quotient.subsingleton_iff.2 hJ'
    have : Subsingleton (Shrink.{v} (R ⧸ J)) := (equivShrink _).symm.subsingleton
    exact ExtVanishesAbove.of_subsingleton (ModuleCat.of R (Shrink.{v} (R ⧸ J)))
  · rwa [← (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le hJ' hJ]

end DCAG.InjectiveDimension

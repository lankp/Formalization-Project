/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.LocalRing
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Étale ring maps: first properties

## Main results

* `Algebra.formallyEtale_iff_etale`: a finitely presented algebra is étale if and only if it is
  formally étale.
* `Algebra.exists_isIdempotentElem_isLocalizationAway_of_surjective`: a surjective flat ring map of
  finite presentation is the localization at an idempotent.
* `RingHom.Etale.of_comp`: a map from a formally unramified `R`-algebra of finite type to an étale
  `R`-algebra is étale.
* `Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal`: a finitely presented algebra is étale at `q`
  if `R_p → S_q` is flat, `p S_q` is the maximal ideal, and `κ(q)/κ(p)` is finite separable.

## References

* [StacksProject 00S4](https://stacks.math.columbia.edu/tag/00S4)
* [StacksProject 00TF](https://stacks.math.columbia.edu/tag/00TF)
* [StacksProject 00TG](https://stacks.math.columbia.edu/tag/00TG)
* [StacksProject 00U2](https://stacks.math.columbia.edu/tag/00U2)
* [StacksProject 00U5](https://stacks.math.columbia.edu/tag/00U5)
* [StacksProject 00U6](https://stacks.math.columbia.edu/tag/00U6)
* [StacksProject 00U7](https://stacks.math.columbia.edu/tag/00U7)
* [StacksProject 00U8](https://stacks.math.columbia.edu/tag/00U8)
* [StacksProject 00U9](https://stacks.math.columbia.edu/tag/00U9)
* [StacksProject 00UR](https://stacks.math.columbia.edu/tag/00UR)
* [StacksProject 031N](https://stacks.math.columbia.edu/tag/031N)
* [StacksProject 03PC](https://stacks.math.columbia.edu/tag/03PC)
* [StacksProject 04D1](https://stacks.math.columbia.edu/tag/04D1)
* [StacksProject 04EG](https://stacks.math.columbia.edu/tag/04EG)
* [StacksProject 05YT](https://stacks.math.columbia.edu/tag/05YT)
* [StacksProject 0BUR](https://stacks.math.columbia.edu/tag/0BUR)
-/

@[expose] public section

open scoped TensorProduct

/-! ### Formally étale ring maps -/

/-- A finitely presented algebra is étale if and only if it is formally étale. -/
@[ega "IV 17.3.2" "(ii), étale case", ega "IV 17.3.1" "étale case, ring maps"]
theorem Algebra.formallyEtale_iff_etale
    (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (hfp : Algebra.FinitePresentation R S) :
    Algebra.FormallyEtale R S ↔ Algebra.Etale R S :=
  ⟨fun hf ↦ ⟨hf, hfp⟩, fun h ↦ h.1⟩

add_to_stacks 04EG Algebra.FormallyEtale.of_isLocalization
add_to_ega "0 19.10.3" Algebra.FormallyEtale.of_isLocalization

/-! ### Étale ring maps -/

add_to_stacks 00U9
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero
add_to_sga "1 II 1.3" "clause (i), special case"
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero

add_to_stacks 03PC "jacobian"
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero

/-- A surjective, flat, finitely presented ring map `R → S` exhibits `S` as the localization of
`R` at an idempotent `e`: the kernel of `algebraMap R S` is the ideal `(1 - e)`, and `S` is the
localization of `R` away from `e`. -/
@[stacks 00U8]
theorem Algebra.exists_isIdempotentElem_isLocalizationAway_of_surjective
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S))
    [Module.Flat R S] [Algebra.FinitePresentation R S] :
    ∃ e : R, IsIdempotentElem e ∧
      RingHom.ker (algebraMap R S) = Ideal.span {1 - e} ∧
      IsLocalization.Away e S := by
  have hfg : (RingHom.ker (algebraMap R S)).FG := by
    simpa using Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R S) hsurj
  have : Module.FinitePresentation R S :=
    Module.finitePresentation_of_surjective (Algebra.linearMap R S) hsurj hfg
  have : Module.Projective R S := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Algebra.linearMap R S) LinearMap.id hsurj
  set e : R := s (1 : S) with he
  have hme : algebraMap R S e = 1 := by
    rw [he]; simpa [Algebra.linearMap_apply] using LinearMap.congr_fun hs 1
  have key : ∀ x ∈ RingHom.ker (algebraMap R S), x * e = 0 := fun x hx ↦ by
    have hsx : s (algebraMap R S x) = x * e := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← he, smul_eq_mul]
    rw [RingHom.mem_ker.mp hx, map_zero] at hsx
    exact hsx.symm
  have h1e : 1 - e ∈ RingHom.ker (algebraMap R S) := by simp [RingHom.mem_ker, hme]
  have hidem : IsIdempotentElem e := by
    change e * e = e
    linear_combination -key (1 - e) h1e
  have hker : RingHom.ker (algebraMap R S) = Ideal.span {1 - e} :=
    le_antisymm (fun x hx ↦ Ideal.mem_span_singleton.mpr ⟨x, by linear_combination key x hx⟩)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1e))
  exact ⟨e, hidem, hker, IsLocalization.away_of_isIdempotentElem hidem hker hsurj⟩

/-! ### A map between étale algebras is étale -/

/-- A ring map is étale if and only if it is formally étale and of finite presentation, the
`RingHom` counterpart of `Algebra.etale_iff`. -/
private lemma RingHom.etale_iff_formallyEtale_and_finitePresentation {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) : f.Etale ↔ f.FormallyEtale ∧ f.FinitePresentation :=
  let := f.toAlgebra
  Algebra.etale_iff R S

/-- Let `f : R →+* S` and `g : S →+* T` be ring maps, so that `g` is a map of `R`-algebras for the
`R`-algebra structure `g ∘ f` on `T`. If `f` is formally unramified and of finite type and `g ∘ f`
is étale, then `g` is étale. In particular a map between two étale `R`-algebras is étale. -/
@[stacks 00U7]
theorem RingHom.Etale.of_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.FormallyUnramified) (hf' : f.FiniteType)
    (h : (g.comp f).Etale) : g.Etale := by
  rw [RingHom.etale_iff_formallyEtale_and_finitePresentation] at h ⊢
  exact ⟨RingHom.FormallyEtale.of_comp hf h.1,
    RingHom.FinitePresentation.of_comp_finiteType f h.2 hf'⟩

/-! ### A local criterion for étaleness at a prime -/

section LocalCriterion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
  (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
  [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
  [Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)]

/-- Let `R → S` be of finite presentation and `q` a prime of `S` over `p`. If `R_p → S_q` is flat
and `κ(p) ⊗_{R_p} S_q` is formally smooth over `κ(p)`, then `R_p → S_q` is formally smooth. -/
private lemma formallySmooth_localization_of_formallySmooth_fiber
    [Algebra.FormallySmooth p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Localization.AtPrime q)] :
    Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q) := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
      (M := Algebra.algebraMapSubmonoid S p.primeCompl) (f := Algebra.ofId _ _) (by
    rintro ⟨_, x, hx, rfl⟩
    simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
      by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.IsPushout R Rp S Sp :=
    .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
  have : Algebra.FinitePresentation Rp Sp := .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)

include p in
/-- A finitely presented algebra that is unramified at a prime `q` lying over `p` and whose local
homomorphism `R_p → S_q` is flat is étale at `q`. -/
private lemma isEtaleAt_of_isUnramifiedAt_of_flat [Algebra.IsUnramifiedAt R q] :
    Algebra.IsEtaleAt R q :=
  have : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_restrictScalars R _ _
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) := .of_comp R _ _
  have : Algebra.FormallyEtale p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Localization.AtPrime q) :=
    .of_formallyUnramified_of_field _ _
  have : Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q) :=
    formallySmooth_localization_of_formallySmooth_fiber p q
  have : Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_formallyUnramified_and_formallySmooth
  Algebra.FormallyEtale.comp R (Localization.AtPrime p) _

end LocalCriterion

/-- Let `R → S` be of finite presentation and `q` a prime of `S` over `p`. If `R_p → S_q` is flat,
`p S_q` is the maximal ideal of `S_q`, and `κ(q)/κ(p)` is finite separable, then `R → S` is étale at
`q`. -/
@[nolint unusedArguments,
  stacks 00U6,
  ega "IV 18.2.3" "a') ⇒ a)", sga "1 IX 1.2" "converse direction"]
theorem Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)]
    [Module.Finite p.ResidueField q.ResidueField]
    [Algebra.IsSeparable p.ResidueField q.ResidueField]
    (h : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q)) :
    Algebra.IsEtaleAt R q :=
  have : Algebra.IsUnramifiedAt R q := (Algebra.isUnramifiedAt_iff_map_eq R p q).mpr ⟨‹_›, h⟩
  isEtaleAt_of_isUnramifiedAt_of_flat p q

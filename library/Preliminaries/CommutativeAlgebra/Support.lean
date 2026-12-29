/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Preliminaries.CommutativeAlgebra.Localization.Ideal

/-! # Spreading a vanishing or a surjection out from `S` to a single element

Stacks tag 0GLX says that generators of `S⁻¹(M/IM)` generate `M_f` for some `f ∈ S + I`. Its
footnote records two special cases, of which the first, `I = 0`, is proved here: if `x₁, …, x_r`
generate `S⁻¹M` then they generate `M_f` for some `f ∈ S`.

Mathlib already has both statements for the particular submonoid `S = p.primeCompl`, in
`Mathlib.RingTheory.Support`: `LocalizedModule.exists_subsingleton_away` and
`Module.exists_localizedMap_away_surjective_of_localizedMap_atPrime_surjective`. Neither uses
anything about primality, and what is needed for 0GLX is the arbitrary-submonoid version, so both
are generalized here. The prime-complement statements are the case `S := p.primeCompl`.

The route is worth recording, because it is not the one the Stacks proof takes. Stacks argues
directly on generators: write each generator of `M` as an `S⁻¹R`-combination of the `xⱼ` in
`S⁻¹M`, clear denominators, and multiply the resulting elements of `S` together. That argument is
also where the published proof goes wrong — comment #10017 observes that an equality in `S⁻¹M`
does not give the same equality in `M_s`, and repairs it with a second element of `S`. Going
through the cokernel instead avoids the step altogether: surjectivity after localizing is
vanishing of the localized cokernel, by
`LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker`,
and a finite module killed by `S` is killed by a single product of finitely many elements of `S`.
So there is nothing here to repair, and the finite-family bookkeeping happens once, in
`LocalizedModule.exists_mem_subsingleton_away`.

The general case is proved here too, and takes a different route from the tag's. Stacks localizes
twice — at some `s ∈ S`, then at some `g ∈ 1 + I_s` — and glues the two into `f = ss' + is`, a
step it leaves as "details omitted". Localizing **once**, at `T = S + I`, avoids the gluing
entirely: `T` is a submonoid absorbing `I`, so `I` is Jacobson downstairs and Nakayama applies
over `T` directly. That also explains the shape of the answer — `S + I` is precisely the
submonoid over which `I` becomes Jacobson, not an ad-hoc combination.

Consequently the general case leans on Stacks 00DV **(4)** over `T`, not (7) over `R`. Note it
strictly generalizes our 00DV (7): taking `S = ⊥` recovers `f ∈ 1 + I`. Part (7) is kept as it
stands, since it carries its own tag and states its conclusion as `r - 1 ∈ I`.
-/

@[expose] public section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma smul_eq_zero_of_mem_annihilator {r : R} (h : r ∈ Module.annihilator R M) (m : M) :
    r • m = 0 := Module.mem_annihilator.1 h m

/-- If a finite module `M` dies after localizing at `S`, it already dies after localizing at a
single `f ∈ S`.

The arbitrary-submonoid form of `LocalizedModule.exists_subsingleton_away`, which is the case
`S := p.primeCompl`. Finiteness is what makes it work: each of finitely many generators is killed
by some element of `S`, and their product kills all of them at once. -/
theorem LocalizedModule.exists_mem_subsingleton_away (S : Submonoid R) [Module.Finite R M]
    (h : Subsingleton (LocalizedModule S M)) :
    ∃ f ∈ S, Subsingleton (LocalizedModule.Away f M) := by
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›
  rw [IsLocalizedModule.subsingleton_iff S (LocalizedModule.mkLinearMap S M)] at h
  choose r hrS hr0 using h
  refine ⟨s.prod r, S.prod_mem fun m _ ↦ hrS _, (IsLocalizedModule.subsingleton_iff
    (Submonoid.powers (s.prod r)) (LocalizedModule.mkLinearMap _ M)).2 fun m ↦
    ⟨_, Submonoid.mem_powers _, smul_eq_zero_of_mem_annihilator ?_ m⟩⟩
  rw [← Submodule.annihilator_top, ← hs]
  refine Submodule.mem_annihilator_span _ _|>.2 fun ⟨n, hn⟩ ↦ ?_
  rw [(Finset.dvd_prod_of_mem r hn).choose_spec, mul_comm, mul_smul, hr0, smul_zero]

/-! ### The general case of 0GLX -/

/-- A localization of a quotient `M ⧸ N` vanishes exactly when every element of `M` is carried
into `N` by some element of the submonoid.

This is the vanishing criterion the whole of 0GLX runs on: it is what converts between "`s`
spans a localization" (via `Submodule.span_image_eq_top_iff`, at `N := span R s`) and "a
localized quotient is trivial" (via `LocalizedModule.exists_mem_subsingleton_away`). -/
theorem Submodule.subsingleton_iff_forall_exists_smul_mem {Q : Type*} [AddCommGroup Q]
    [Module R Q] (p : Submonoid R) (N : Submodule R M) (g : (M ⧸ N) →ₗ[R] Q)
    [IsLocalizedModule p g] :
    Subsingleton Q ↔ ∀ m : M, ∃ t : p, (t : R) • m ∈ N := by
  rw [IsLocalizedModule.subsingleton_iff p g, (Submodule.Quotient.mk_surjective N).forall]
  simp [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

/-- **Stacks 0GLX, special case (I) `I = 0`**, as a statement about spans: if every element of a
finite `M` is carried into `span R s` by some element of `S`, then `s` spans `M_f` for a single
`f ∈ S`.

This is the span reading of `Module.exists_localizedMap_away_surjective_of_localizedMap_surjective`
above, and it is the form the general case consumes. It goes through the quotient `M ⧸ span R s`
rather than through a linear-combination map out of a free module, which avoids building the free
module at all. -/
theorem Submodule.exists_mem_and_span_image_eq_top (S : Submonoid R) [Module.Finite R M]
    (s : Set M) (h : ∀ m : M, ∃ t : S, (t : R) • m ∈ Submodule.span R s) :
    ∃ f ∈ S, ∀ {Rf Mf : Type*} [CommRing Rf] [Algebra R Rf]
      [IsLocalization (Submonoid.powers f) Rf] [AddCommGroup Mf] [Module R Mf] [Module Rf Mf]
      [IsScalarTower R Rf Mf] (g : M →ₗ[R] Mf) [IsLocalizedModule (Submonoid.powers f) g],
      Submodule.span Rf (g '' s) = ⊤ := by
  have hsub : Subsingleton (LocalizedModule S (M ⧸ Submodule.span R s)) :=
    (Submodule.subsingleton_iff_forall_exists_smul_mem S _ (LocalizedModule.mkLinearMap S _)).2 h
  obtain ⟨f, hfS, hf⟩ := LocalizedModule.exists_mem_subsingleton_away S hsub
  refine ⟨f, hfS, fun {Rf Mf} _ _ _ _ _ _ _ g _ ↦ ?_⟩
  rw [Submodule.span_image_eq_top_iff Rf (Submonoid.powers f) g]
  exact (Submodule.subsingleton_iff_forall_exists_smul_mem (Submonoid.powers f) _
    (LocalizedModule.mkLinearMap _ _)).1 hf

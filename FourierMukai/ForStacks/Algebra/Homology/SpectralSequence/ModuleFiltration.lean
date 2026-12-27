/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.SubmoduleComplex
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import StacksFrontier.Algebra.Homology.SpectralSequence.Convergence

/-!
# The spectral sequence of a filtered complex of submodules

Let $E$ be an endomorphism of a module $M$ and $X^n$ submodules of $M$ with $E(X^n)\subseteq
X^{n+1}$ and $E^2=0$ on them, so that $(X^n)$ is a complex.  A decreasing sequence $\Phi^p$ of
submodules of $M$, stable under $E$, gives a filtration of the complex.  This file describes the
pages of its spectral sequence by elements of $M$, with the submodules $$Z_r^{p,n-p} =
\{x\in\Phi^p\cap X^n \mid Ex\in\Phi^{p+r}\}, \qquad D_r^{p,n-p} = Z_{r-1}^{p+1,n-p-1} +
E(Z_{r-1}^{p-r+1,n-p+r-2}),$$ $E_r^{p,q} = Z_r^{p,q}/(Z_r^{p,q}\cap D_r^{p,q})$, and gives
consequences of the vanishing of terms.

## Main definitions

* `CochainComplex.filteredOfSubmodules`: the filtered complex.
* `CochainComplex.pageCycles`, `CochainComplex.pageBoundaries`: the submodules $Z_r^{p,n-p}$ and
  $D_r^{p,n-p}$.
* `CochainComplex.pageClass`: the class in $E_r^{p,q}$ of an element of $Z_r^{p,q}$.

## Main results

In the namespace `CochainComplex`:

* `pageClass_surjective`, `pageClass_eq_zero_iff`, `isZero_page_iff`: the terms of the pages.
* `mem_pageBoundaries_iff_of_isStableFrom`: $E_r^{p,q}=\operatorname{gr}^pH^{p+q}$ for large $r$, if
  the filtration is finite in every degree.
* `exists_add_eq_of_forall_pageCycles_le`, `mem_pageBoundaries_of_forall_le`: consequences for the
  homology, where terms of the pages vanish.
* `pageEquiv`: the isomorphism of a term on two pages.

## Implementation notes

The spectral sequence is AxiomMath's `filteredSpectralSequence`, for filtered objects of an abelian
category, and its convergence is AxiomMath's `CochainComplex.Filtered.canonicalPageIsoGr` (Stacks,
Tag 012W).  The complex is `CochainComplex.ofEndomorphism`.

## References

* [Stacks] The Stacks Project, Tags 012M and 012W.

## Tags

spectral sequence, filtered complex
-/

@[expose] public section

universe u w

open CategoryTheory Limits Opposite

/-! ### Subobjects of a module as submodules -/

namespace ModuleCat

variable {R : Type u} [Ring R] {M N : ModuleCat.{w} R}

/-- An element lies in the submodule of a subobject given by a monomorphism if and only if it is
in the image. -/
theorem mem_subobjectModule_mk {P : ModuleCat.{w} R} (i : P ⟶ M) [Mono i] {x : M} :
    x ∈ subobjectModule M (Subobject.mk i) ↔ ∃ y, i y = x := by
  change x ∈ LinearMap.range (Subobject.mk i).arrow.hom ↔ _
  rw [← Subobject.underlyingIso_hom_comp_eq_mk i]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(Subobject.underlyingIso i).inv y, by simp⟩

/-- The submodule of a preimage is the preimage of the submodule. -/
theorem mem_subobjectModule_pullback (f : M ⟶ N) (T : Subobject N) {x : M} :
    x ∈ subobjectModule M ((Subobject.pullback f).obj T) ↔ f x ∈ subobjectModule N T := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Subobject.pullbackπ f T y, ConcreteCategory.congr_hom (Subobject.isPullback f T).w y⟩
  · intro hx
    let P : Submodule R M := (subobjectModule N T).comap f.hom
    obtain ⟨T', rfl⟩ := (subobjectModule N).symm.surjective T
    have hP (z : P) : f z.1 ∈ T' := by simpa [P] using z.2
    let u : ModuleCat.of R P ⟶ ModuleCat.of R T' :=
      ofHom ((f.hom.comp P.subtype).codRestrict T' hP)
    have h : (u ≫ (Subobject.underlyingIso (ofHom T'.subtype)).inv) ≫
        (Subobject.mk (ofHom T'.subtype)).arrow = ofHom P.subtype ≫ f := by
      rw [Category.assoc]
      exact congrArg (u ≫ ·) (Subobject.underlyingIso_arrow _)
    refine ⟨(Subobject.isPullback f (Subobject.mk (ofHom T'.subtype))).lift _ _ h ⟨x, hx⟩, ?_⟩
    exact ConcreteCategory.congr_hom
      ((Subobject.isPullback f (Subobject.mk (ofHom T'.subtype))).lift_snd _ _ h) ⟨x, hx⟩

/-- The submodule of an image is the image of the submodule. -/
theorem mem_subobjectModule_exists (f : M ⟶ N) (S : Subobject M) {y : N} :
    y ∈ subobjectModule N ((Subobject.«exists» f).obj S) ↔
      ∃ x ∈ subobjectModule M S, f x = y := by
  have h : subobjectModule N ((Subobject.«exists» f).obj S) =
      (subobjectModule M S).map f.hom := by
    have hle (T : Subobject N) : (Subobject.«exists» f).obj S ≤ T ↔
        (subobjectModule M S).map f.hom ≤ subobjectModule N T := by
      rw [Submodule.map_le_iff_le_comap]
      refine ((Subobject.existsPullbackAdj f).gc S T).trans
        ((subobjectModule M).le_iff_le.symm.trans (iff_of_eq (congrArg (_ ≤ ·) ?_)))
      exact Submodule.ext fun x ↦ mem_subobjectModule_pullback f T
    refine le_antisymm ?_ ((hle _).1 le_rfl)
    obtain ⟨T, hT⟩ := (subobjectModule N).surjective ((subobjectModule M S).map f.hom)
    rw [← hT]
    exact (subobjectModule N).monotone ((hle T).2 hT.ge)
  rw [h]
  exact Submodule.mem_map

/-- An element of a module lies in the intersection of two subobjects if and only if it lies in
both. -/
theorem mem_subobjectModule_inf (S T : Subobject M) {x : M} :
    x ∈ subobjectModule M (S ⊓ T) ↔ x ∈ subobjectModule M S ∧ x ∈ subobjectModule M T := by
  rw [OrderIso.map_inf, Submodule.mem_inf]

/-- An element of a module lies in the supremum of two subobjects if and only if it is the sum of an
element of the first and an element of the second. -/
theorem mem_subobjectModule_sup (S T : Subobject M) {x : M} :
    x ∈ subobjectModule M (S ⊔ T) ↔
      ∃ y ∈ subobjectModule M S, ∃ z ∈ subobjectModule M T, y + z = x := by
  rw [OrderIso.map_sup, Submodule.mem_sup]

/-- The class of an element of a submodule in the cokernel of the inclusion of a subobject. -/
noncomputable def cokernelOfLEClass {V W : Subobject M} (h : V ≤ W) :
    subobjectModule M W →ₗ[R] (cokernel (Subobject.ofLE V W h) : ModuleCat.{w} R) :=
  (cokernel.π (Subobject.ofLE V W h)).hom ∘ₗ
    (LinearEquiv.ofInjective W.arrow.hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)).symm.toLinearMap

/-- For subobjects $V\subseteq W$ of a module, every element of the cokernel of $V\to W$ is the
class of an element of `W`. -/
theorem cokernelOfLEClass_surjective {V W : Subobject M} (h : V ≤ W) :
    Function.Surjective (cokernelOfLEClass h) :=
  ((ModuleCat.epi_iff_surjective _).1 inferInstance).comp (LinearEquiv.surjective _)

/-- The class of an element of a subobject $W$ in the cokernel of an inclusion $V\subseteq W$ is
zero if and only if the element lies in $V$. -/
theorem cokernel_π_ofLE_eq_zero_iff {V W : Subobject M} (h : V ≤ W) (y : (W : ModuleCat.{w} R)) :
    cokernel.π (Subobject.ofLE V W h) y = 0 ↔ W.arrow y ∈ subobjectModule M V := by
  have hex : (ShortComplex.mk _ _ (cokernel.condition (Subobject.ofLE V W h))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex y hy
    exact ⟨v, (ConcreteCategory.congr_hom (Subobject.ofLE_arrow h) v).symm⟩
  · rintro ⟨v, hv⟩
    have hy : Subobject.ofLE V W h v = y := by
      refine (ModuleCat.mono_iff_injective W.arrow).1 inferInstance ?_
      exact (ConcreteCategory.congr_hom (Subobject.ofLE_arrow h) v).trans hv
    rw [← hy]
    exact ConcreteCategory.congr_hom (cokernel.condition (Subobject.ofLE V W h)) v

/-- For subobjects $V\subseteq W$ of a module, the class of an element `x` of `W` in the cokernel of
$V\to W$ is zero if and only if `x` lies in `V`. -/
theorem cokernelOfLEClass_eq_zero_iff {V W : Subobject M} (h : V ≤ W) (x : subobjectModule M W) :
    cokernelOfLEClass h x = 0 ↔ x.1 ∈ subobjectModule M V := by
  let e := LinearEquiv.ofInjective W.arrow.hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  obtain ⟨y, rfl⟩ := e.surjective x
  have h1 : cokernelOfLEClass h (e y) = cokernel.π (Subobject.ofLE V W h) y :=
    congrArg (cokernel.π (Subobject.ofLE V W h)) (e.symm_apply_apply y)
  rw [h1]
  exact cokernel_π_ofLE_eq_zero_iff ..

/-- The submodule of the image of a morphism is its range. -/
theorem mem_subobjectModule_imageSubobject (f : M ⟶ N) {y : N} :
    y ∈ subobjectModule N (imageSubobject f) ↔ ∃ x, f x = y := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (factorThruImageSubobject f)).1 inferInstance z
    exact ⟨x, (ConcreteCategory.congr_hom (imageSubobject_arrow_comp f) x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨factorThruImageSubobject f x, ConcreteCategory.congr_hom (imageSubobject_arrow_comp f) x⟩

end ModuleCat

namespace CochainComplex

variable {R : Type u} [Ring R] {M : Type w} [AddCommGroup M] [Module R M]
  (E : M →ₗ[R] M) (X : ℤ → Submodule R M) (hE : ∀ n, ∀ x ∈ X n, E x ∈ X (n + 1))
  (hE' : ∀ n, ∀ x ∈ X n, E (E x) = 0) (Φ : ℤ → Submodule R M) (hΦ : Antitone Φ)
  (hEΦ : ∀ p, ∀ x ∈ Φ p, E x ∈ Φ p)

/-- The subcomplex with the terms $\Phi^p\cap X^n$. -/
noncomputable def stepComplex (p : ℤ) : CochainComplex (ModuleCat.{w} R) ℤ :=
  ofEndomorphism E (fun n ↦ Φ p ⊓ X n) (fun n x hx ↦ ⟨hEΦ p x hx.1, hE n x hx.2⟩)
    fun n x hx ↦ hE' n x hx.2

/-- The inclusion of the subcomplex with the terms $\Phi^p\cap X^n$. -/
noncomputable def stepInclusion (p : ℤ) :
    stepComplex E X hE hE' Φ hEΦ p ⟶ ofEndomorphism E X hE hE' :=
  ofEndomorphismMap LinearMap.id (fun _ _ hx ↦ hx.2) fun _ _ _ ↦ rfl

instance (p : ℤ) : Mono (stepInclusion E X hE hE' Φ hEΦ p) := by
  have (n : ℤ) : Mono ((stepInclusion E X hE hE' Φ hEΦ p).f n) :=
    (ModuleCat.mono_iff_injective _).2 fun x y h ↦ Subtype.ext (congrArg (fun z : X n ↦ z.1) h)
  exact HomologicalComplex.mono_of_mono_f _ this

/-- The filtered complex with the terms $X^n$ and the steps $\Phi^p\cap X^n$. -/
noncomputable def filteredOfSubmodules : Filtered (ModuleCat.{w} R) where
  X := ofEndomorphism E X hE hE'
  filtration := Filtration.ofAntitone (fun p ↦ Subobject.mk (stepInclusion E X hE hE' Φ hEΦ p))
    fun _ _ h ↦ Subobject.mk_le_mk_of_comm
      (ofEndomorphismMap LinearMap.id (fun _ _ hx ↦ ⟨hΦ h hx.1, hx.2⟩) fun _ _ _ ↦ rfl) rfl

/-- The steps of the filtration on elements. -/
theorem mem_filtrationSubobject (p n : ℤ) (x : X n) :
    x ∈ ModuleCat.subobjectModule (ModuleCat.of R (X n))
      (filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ) p n) ↔ x.1 ∈ Φ p := by
  let i := stepInclusion E X hE hE' Φ hEΦ p
  have : Mono ((Subobject.mk i).arrow.f n) := inferInstance
  refine (ModuleCat.mem_subobjectModule_mk ((Subobject.mk i).arrow.f n)).trans ?_
  have hi : (Subobject.mk i).arrow.f n = (Subobject.underlyingIso i).hom.f n ≫ i.f n := by
    rw [← HomologicalComplex.comp_f, Subobject.underlyingIso_hom_comp_eq_mk]
  rw [hi]
  constructor
  · rintro ⟨y, rfl⟩
    exact ((Subobject.underlyingIso i).hom.f n y : ↥(Φ p ⊓ X n)).2.1
  · intro hx
    refine ⟨(Subobject.underlyingIso i).inv.f n (⟨x.1, hx, x.2⟩ : ↥(Φ p ⊓ X n)), ?_⟩
    have h : (Subobject.underlyingIso i).inv.f n ≫ (Subobject.underlyingIso i).hom.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
    exact congrArg (i.f n) (ConcreteCategory.congr_hom h (⟨x.1, hx, x.2⟩ : ↥(Φ p ⊓ X n)))

/-- The elements of the step $\Phi^p\cap X^n$ are the images of the elements of the subcomplex. -/
theorem exists_filtration_ι_eq_iff (p n : ℤ) (x : X n) :
    (∃ y, ((filteredOfSubmodules E X hE hE' Φ hΦ hEΦ).filtration.ι.app (op p)).f n y = x) ↔
      x.1 ∈ Φ p := by
  have : Mono ((Subobject.mk (stepInclusion E X hE hE' Φ hEΦ p)).arrow.f n) := inferInstance
  exact (ModuleCat.mem_subobjectModule_mk
    ((Subobject.mk (stepInclusion E X hE hE' Φ hEΦ p)).arrow.f n)).symm.trans
      (mem_filtrationSubobject E X hE hE' Φ hΦ hEΦ p n x)

/-! ### The pages on elements -/

/-- The elements $x$ of $\Phi^p\cap X^n$ with $Ex\in\Phi^{p+r}$, the numerator $Z_r^{p,n-p}$ of the
page $E_r$. -/
def pageCycles (r p n : ℤ) : Submodule R M :=
  Φ p ⊓ X n ⊓ (Φ (p + r)).comap E

/-- The submodule $D_r^{p,n-p}=Z_{r-1}^{p+1,n-p-1}+E(Z_{r-1}^{p-r+1,n-p+r-2})$, whose intersection
with $Z_r^{p,n-p}$ is the denominator of the page $E_r$. -/
def pageBoundaries (r p n : ℤ) : Submodule R M :=
  pageCycles E X Φ (r - 1) (p + 1) n ⊔ (pageCycles E X Φ (r - 1) (p - r + 1) (n - 1)).map E

variable {E X Φ}

/-- An element `x` lies in $Z_r^{p,n-p}$ if and only if it lies in $\Phi^p$ and in $X^n$ and $Ex$
lies in $\Phi^{p+r}$. -/
theorem mem_pageCycles {r p n : ℤ} {x : M} :
    x ∈ pageCycles E X Φ r p n ↔ (x ∈ Φ p ∧ x ∈ X n) ∧ E x ∈ Φ (p + r) :=
  Iff.rfl

/-- An element lies in $D_r^{p,n-p}$ if and only if it is $y+Ez$ with $y\in Z_{r-1}^{p+1,n-p-1}$ and
$z\in Z_{r-1}^{p-r+1,n-p+r-2}$. -/
theorem mem_pageBoundaries {r p n : ℤ} {x : M} :
    x ∈ pageBoundaries E X Φ r p n ↔ ∃ y ∈ pageCycles E X Φ (r - 1) (p + 1) n,
      ∃ z ∈ pageCycles E X Φ (r - 1) (p - r + 1) (n - 1), y + E z = x := by
  rw [pageBoundaries, Submodule.mem_sup]
  simp only [Submodule.mem_map, exists_exists_and_eq_and]

variable (E X Φ)

open FilteredComplexSpectralSequence in
/-- An element of $X^n$ lies in the numerator of the page $E_r$ of the filtered complex, in
AxiomMath's construction of the spectral sequence, if and only if it lies in $Z_r^{p,n-p}$. -/
theorem mem_cycles_filteredOfSubmodules (r p n : ℤ) (x : X n) :
    x ∈ ModuleCat.subobjectModule (ModuleCat.of R (X n))
      (cycles (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ).X
        (filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)) r p n) ↔
      x.1 ∈ pageCycles E X Φ r p n := by
  refine (ModuleCat.mem_subobjectModule_inf _ _).trans ?_
  refine (and_congr (mem_filtrationSubobject E X hE hE' Φ hΦ hEΦ p n x)
    ((ModuleCat.mem_subobjectModule_pullback _ _).trans
      (mem_filtrationSubobject E X hE hE' Φ hΦ hEΦ (p + r) (n + 1) _))).trans ?_
  have hd := iff_of_eq (congrArg (· ∈ Φ (p + r)) (coe_ofEndomorphism_d hE hE' rfl x))
  exact ⟨fun h ↦ ⟨⟨h.1, x.2⟩, hd.1 h.2⟩, fun h ↦ ⟨h.1.1, hd.2 h.2⟩⟩

open FilteredComplexSpectralSequence in
/-- An element of $X^n$ lies in the subobject `boundaries` for the page $E_r$ of the filtered
complex, in AxiomMath's construction of the spectral sequence, if and only if it lies in
$D_r^{p,n-p}$. -/
theorem mem_boundaries_filteredOfSubmodules (r p n : ℤ) (x : X n) :
    x ∈ ModuleCat.subobjectModule (ModuleCat.of R (X n))
      (boundaries (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ).X
        (filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)) r p n) ↔
      x.1 ∈ pageBoundaries E X Φ r p n := by
  refine (ModuleCat.mem_subobjectModule_sup _ _).trans ?_
  rw [mem_pageBoundaries]
  have hd (z : X (n - 1)) := coe_ofEndomorphism_d hE hE' (sub_add_cancel n 1) z
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨z, hz', rfl⟩ := (ModuleCat.mem_subobjectModule_exists _ _).1 hz
    let z' : X (n - 1) := z
    exact ⟨_, (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ _ _ _ y).1 hy, z'.1,
      (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ _ _ _ z').1 hz',
      congrArg (_ + ·) (hd z').symm⟩
  · rintro ⟨y, hy, z, hz, hyz⟩
    refine ⟨(⟨y, hy.1.2⟩ : X n), (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ _ _ _ _).2 hy,
      _, (ModuleCat.mem_subobjectModule_exists _ _).2 ⟨(⟨z, hz.1.2⟩ : X (n - 1)),
        (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ _ _ _ _).2 hz, rfl⟩,
      Subtype.ext ((congrArg (y + ·) (hd ⟨z, hz.1.2⟩)).trans hyz)⟩

/-- **The pages of the spectral sequence of a filtered complex of submodules**: the class in
$E_r^{p,q}$ of an element of $Z_r^{p,q}$ (Stacks, Tag 012M). It is surjective, with kernel
$D_r^{p,q}\cap Z_r^{p,q}$. -/
noncomputable def pageClass (r p q : ℤ) (hr : 0 ≤ r) :
    pageCycles E X Φ r p (p + q) →ₗ[R]
      (((filteredSpectralSequence (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)).page r hr).X (p, q) :
        ModuleCat.{w} R) :=
  ModuleCat.cokernelOfLEClass inf_le_right ∘ₗ
    LinearMap.codRestrict _ (LinearMap.codRestrict (X (p + q)) (Submodule.subtype _)
      fun x ↦ x.2.1.2) fun x ↦
        (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q) ⟨x.1, x.2.1.2⟩).2 x.2

/-- Every element of $E_r^{p,q}$ is the class of an element of $Z_r^{p,q}$. -/
theorem pageClass_surjective (r p q : ℤ) (hr : 0 ≤ r) :
    Function.Surjective (pageClass E X hE hE' Φ hΦ hEΦ r p q hr) := fun y ↦ by
  obtain ⟨x, rfl⟩ := ModuleCat.cokernelOfLEClass_surjective _ y
  let x' : X (p + q) := x.1
  exact ⟨⟨x'.1, (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q) x').1 x.2⟩, rfl⟩

/-- The class in $E_r^{p,q}$ of an element of $Z_r^{p,q}$ vanishes if and only if the element lies
in $D_r^{p,q}$. -/
theorem pageClass_eq_zero_iff {r p q : ℤ} (hr : 0 ≤ r) (x : pageCycles E X Φ r p (p + q)) :
    pageClass E X hE hE' Φ hΦ hEΦ r p q hr x = 0 ↔ x.1 ∈ pageBoundaries E X Φ r p (p + q) :=
  (ModuleCat.cokernelOfLEClass_eq_zero_iff _ _).trans
    ((ModuleCat.mem_subobjectModule_inf _ _).trans
      ⟨fun h ↦ (mem_boundaries_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q) _).1 h.1,
        fun h ↦ ⟨(mem_boundaries_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q)
            ⟨x.1, x.2.1.2⟩).2 h,
          (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q) ⟨x.1, x.2.1.2⟩).2
            x.2⟩⟩)

/-- A term of the spectral sequence vanishes if and only if $Z_r^{p,q}\subseteq D_r^{p,q}$. -/
theorem isZero_page_iff {r p q : ℤ} (hr : 0 ≤ r) :
    IsZero (((filteredSpectralSequence (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)).page r hr).X
      (p, q)) ↔ pageCycles E X Φ r p (p + q) ≤ pageBoundaries E X Φ r p (p + q) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun h x hx ↦ (pageClass_eq_zero_iff E X hE hE' Φ hΦ hEΦ hr ⟨x, hx⟩).1
    (Subsingleton.elim _ _), fun h ↦ subsingleton_of_forall_eq 0 fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := pageClass_surjective E X hE hE' Φ hΦ hEΦ r p q hr y
  exact (pageClass_eq_zero_iff E X hE hE' Φ hΦ hEΦ hr x).2 (h x.2)

include hE hE' hΦ hEΦ in
/-- A term which vanishes on a page vanishes on the later pages. -/
theorem pageCycles_le_pageBoundaries_of_le {r r' p n : ℤ} (hr : 0 ≤ r) (hrr' : r ≤ r')
    (h : pageCycles E X Φ r p n ≤ pageBoundaries E X Φ r p n) :
    pageCycles E X Φ r' p n ≤ pageBoundaries E X Φ r' p n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q := ⟨n - p, by ring⟩
  exact (isZero_page_iff E X hE hE' Φ hΦ hEΦ (hr.trans hrr')).1
    (SpectralSequence.isZero_page_of_le _ hr _
      ((isZero_page_iff E X hE hE' Φ hΦ hEΦ hr).2 h) r' hrr' _)

/-! ### Convergence -/

/-- If $\Phi^p\cap X^n=0$, then the step `p` of the filtration is zero in degree `n`. -/
theorem filtrationSubobject_eq_bot {p n : ℤ} (h : Φ p ⊓ X n = ⊥) :
    filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ) p n = ⊥ := by
  refine (ModuleCat.subobjectModule (ModuleCat.of R (X n))).injective
    (Eq.trans ((Submodule.eq_bot_iff _).2 fun x hx ↦ ?_) (OrderIso.map_bot _).symm)
  exact Subtype.ext ((Submodule.mem_bot R).1
    (h.le ⟨(mem_filtrationSubobject E X hE hE' Φ hΦ hEΦ p n x).1 hx, (show X n from x).2⟩))

/-- If $X^n\subseteq\Phi^p$, then the step `p` of the filtration is everything in degree `n`. -/
theorem filtrationSubobject_eq_top {p n : ℤ} (h : X n ≤ Φ p) :
    filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ) p n = ⊤ := by
  refine (ModuleCat.subobjectModule (ModuleCat.of R (X n))).injective
    (Eq.trans (Submodule.eq_top_iff'.2 fun x ↦ ?_) (OrderIso.map_top _).symm)
  exact (mem_filtrationSubobject E X hE hE' Φ hΦ hEΦ p n x).2 (h (show X n from x).2)

/-- The filtration is finite in every degree, if $\Phi^a\cap X^n=X^n$ and $\Phi^b\cap X^n=0$ for
some $a$ and $b$ which depend on $n$. -/
theorem isDegreewiseFinite_filteredOfSubmodules (h : ∀ n, ∃ a b, X n ≤ Φ a ∧ Φ b ⊓ X n = ⊥) :
    (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ).filtration.IsDegreewiseFinite := by
  intro n
  obtain ⟨a, b, ha, hb⟩ := h n
  refine ⟨a, b, (Subobject.isIso_iff_mk_eq_top _).2
    (filtrationSubobject_eq_top E X hE hE' Φ hΦ hEΦ ha), ?_⟩
  exact IsZero.of_mono_eq_zero _ (Subobject.mk_eq_bot_iff_zero.1
    (filtrationSubobject_eq_bot E X hE hE' Φ hΦ hEΦ hb))

/-- Let $r\ge1$, $X^{p+q-1}\subseteq\Phi^a$ and $\Phi^b\cap X^{p+q+1}=0$, with $p-r+1\le a$ and
$b\le p+r$. Then the position $(p,q)$ is stable from the page `r` on in the sense of
`Filtered.IsStableFrom`: the filtration is zero in degree $p+q+1$ from the step $p+r$ on, and
everything in degree $p+q-1$ up to the step $p-r+1$. -/
theorem isStableFrom_filteredOfSubmodules {p q r a b : ℤ} (hr : 1 ≤ r) (ha : X (p + q - 1) ≤ Φ a)
    (hb : Φ b ⊓ X (p + q + 1) = ⊥) (hra : p - r + 1 ≤ a) (hrb : b ≤ p + r) :
    Filtered.IsStableFrom (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)
      (filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)) p q r :=
  ⟨hr, fun _ h ↦ filtrationSubobject_eq_bot E X hE hE' Φ hΦ hEΦ
      (le_bot_iff.1 ((inf_le_inf_right _ (hΦ (by lia))).trans hb.le)),
    fun _ h ↦ filtrationSubobject_eq_top E X hE hE' Φ hΦ hEΦ (ha.trans (hΦ (by lia)))⟩

omit E X hE hE' Φ hΦ hEΦ in
/-- The class of a cycle of `K` comes from the homology of `L` if and only if the cycle differs by a
boundary from the image of a cycle of `L`. -/
theorem exists_homologyMap_eq_homologyπ_iff {L K : CochainComplex (ModuleCat.{w} R) ℤ} (φ : L ⟶ K)
    {n : ℤ} (c : K.cycles n) :
    (∃ h, HomologicalComplex.homologyMap φ n h = K.homologyπ n c) ↔
      ∃ (y : L.X n) (z : K.X (n - 1)), L.d n (n + 1) y = 0 ∧
        φ.f n y + K.d (n - 1) n z = K.iCycles n c := by
  have hK : (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (n - 1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n - 1) n (by simp))
  have hL : (ShortComplex.mk _ _ (L.iCycles_d n (n + 1))).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (L.cyclesIsKernel n (n + 1) (by simp))
  have hφ (b : L.cycles n) : HomologicalComplex.homologyMap φ n (L.homologyπ n b) =
      K.homologyπ n (HomologicalComplex.cyclesMap φ n b) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) b
  have hφi (b : L.cycles n) : K.iCycles n (HomologicalComplex.cyclesMap φ n b) =
      φ.f n (L.iCycles n b) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) b
  have hd (z : K.X (n - 1)) : K.iCycles n (K.toCycles (n - 1) n z) = K.d (n - 1) n z :=
    ConcreteCategory.congr_hom (K.toCycles_i (n - 1) n) z
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).1 inferInstance h
    rw [hφ] at hh
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hK
      (c - HomologicalComplex.cyclesMap φ n b) ((map_sub _ _ _).trans (sub_eq_zero.2 hh.symm))
    refine ⟨L.iCycles n b, z, ConcreteCategory.congr_hom (L.iCycles_d n (n + 1)) b, ?_⟩
    rw [← hφi, ← hd, show K.toCycles (n - 1) n z = _ from hz, map_sub, add_sub_cancel]
  · rintro ⟨y, z, hy, hyz⟩
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 hL y hy
    have hb : L.iCycles n b = y := hb
    refine ⟨L.homologyπ n b, ?_⟩
    have hc : c = HomologicalComplex.cyclesMap φ n b + K.toCycles (n - 1) n z := by
      refine (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance ?_
      rw [map_add, hφi, hd, hb, hyz]
    rw [hφ, hc, map_add, show K.homologyπ n (K.toCycles (n - 1) n z) = 0 from
      ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n - 1) n) z, add_zero]

omit E X hE hE' Φ hΦ hEΦ in
open FilteredComplexSpectralSequence in
private theorem arrow_mem_boundaries_iff_cokernel_π_den_eq_zero (K : Filtered (ModuleCat.{w} R))
    {p q r : ℤ}
    (x : ((cycles K.X (filtrationSubobject K) r p (p + q) : Subobject (K.X.X (p + q))) :
      ModuleCat.{w} R)) :
    (cycles K.X (filtrationSubobject K) r p (p + q)).arrow x ∈
        ModuleCat.subobjectModule _ (boundaries K.X (filtrationSubobject K) r p (p + q)) ↔
      cokernel.π (den K.X (filtrationSubobject K) r p (p + q)) x = 0 := by
  refine Iff.trans ?_ (ModuleCat.cokernel_π_ofLE_eq_zero_iff _ x).symm
  rw [ModuleCat.mem_subobjectModule_inf]
  exact (and_iff_left ⟨x, rfl⟩).symm

omit E X hE hE' Φ hΦ hEΦ in
open FilteredComplexSpectralSequence in
/-- The comparison $E_r^{p,q}\cong\operatorname{gr}^pH^{p+q}$ of AxiomMath's
`CochainComplex.Filtered.canonicalPageIsoGr` (Stacks, Tag 012W) on elements. -/
theorem arrow_mem_boundaries_iff_of_isStableFrom (K : Filtered (ModuleCat.{w} R))
    (hK : K.filtration.IsDegreewiseFinite) {p q r : ℤ}
    (hr : Filtered.IsStableFrom K (filtrationSubobject K) p q r)
    (x : ((cycles K.X (filtrationSubobject K) r p (p + q) : Subobject (K.X.X (p + q))) :
      ModuleCat.{w} R)) :
    (cycles K.X (filtrationSubobject K) r p (p + q)).arrow x ∈
        ModuleCat.subobjectModule _ (boundaries K.X (filtrationSubobject K) r p (p + q)) ↔
      ∃ (y : (K.filtration.obj (op (p + 1))).X (p + q)) (z : K.X.X (p + q - 1)),
        (K.filtration.obj (op (p + 1))).d (p + q) (p + q + 1) y = 0 ∧
        (show K.filtration.obj (op (p + 1)) ⟶ K.X from
            K.filtration.ι.app (op (p + 1))).f (p + q) y +
          K.X.d (p + q - 1) (p + q) z =
          (cycles K.X (filtrationSubobject K) r p (p + q)).arrow x := by
  let Z := cycles K.X (filtrationSubobject K) r p (p + q)
  let L := K.filtration.obj (op (p + 1))
  let ι : L ⟶ K.X := K.filtration.ι.app (op (p + 1))
  obtain ⟨t, β, ht, hβ⟩ := Filtered.exists_liftCycles_toInducedFiltrationStep K (p + q) p
    (filtrationSubobject K) (fun _ _ ↦ rfl) Z inf_le_left
    (Filtered.arrow_comp_d_eq_zero_of_isStableFrom (Z := cycles K.X (filtrationSubobject K))
      (fun _ _ _ ↦ rfl) hr)
  have h₁ : Z.arrow x ∈ ModuleCat.subobjectModule _
      (boundaries K.X (filtrationSubobject K) r p (p + q)) ↔
      cokernel.π (den K.X (filtrationSubobject K) r p (p + q)) x = 0 :=
    arrow_mem_boundaries_iff_cokernel_π_den_eq_zero K x
  have h₂ : cokernel.π (den K.X (filtrationSubobject K) r p (p + q)) x = 0 ↔
      cokernel.π (Subobject.ofLE (K.inducedFiltrationStep (p + q) (p + 1))
        (K.inducedFiltrationStep (p + q) p) (K.inducedFiltrationStep_succ_le (p + q) p)) (β x) =
          0 := by
    have h := ConcreteCategory.congr_hom
      (Filtered.π_canonicalPageIsoGr K hK p q r hr t ht β hβ) x
    have hi := (ConcreteCategory.bijective_of_isIso
      (Filtered.canonicalPageIsoGr K hK p q r hr).hom).1
    rw [← map_eq_zero_iff _ hi]
    exact Eq.congr_left h
  rw [h₁, h₂, ModuleCat.cokernel_π_ofLE_eq_zero_iff, ModuleCat.mem_subobjectModule_imageSubobject]
  have hβx : (K.inducedFiltrationStep (p + q) p).arrow (β x) = K.X.homologyπ (p + q) (t x) :=
    ConcreteCategory.congr_hom hβ x
  have htx : K.X.iCycles (p + q) (t x) = Z.arrow x := ConcreteCategory.congr_hom ht x
  rw [hβx]
  exact (exists_homologyMap_eq_homologyπ_iff
    (show K.filtration.obj (op (p + 1)) ⟶ K.X from K.filtration.ι.app (op (p + 1))) (t x)).trans
    (iff_of_eq (by rw [htx]))

omit E X hE hE' Φ hΦ hEΦ in
private theorem d_f_apply {K L : CochainComplex (ModuleCat.{w} R) ℤ} (φ : K ⟶ L) (m n : ℤ)
    (y : K.X m) : L.d m n (φ.f m y) = φ.f n (K.d m n y) :=
  ConcreteCategory.congr_hom (φ.comm m n) y

/-- **Convergence** (AxiomMath's `CochainComplex.Filtered.canonicalPageIsoGr`; Stacks, Tag 012W):
on a page $E_r$ from which on no differential reaches or leaves the position $(p,q)$, the term
$E_r^{p,q}$ is $\operatorname{gr}^pH^{p+q}$. On elements: a cycle in $\Phi^p\cap X^n$ is zero in
$E_r^{p,n-p}$ if and only if it differs by a boundary from a cycle in $\Phi^{p+1}\cap X^n$. -/
theorem mem_pageBoundaries_iff_of_isStableFrom
    (hfin : (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ).filtration.IsDegreewiseFinite) {p q r : ℤ}
    (hr : Filtered.IsStableFrom (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)
      (filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)) p q r) {x : M}
    (hx : x ∈ pageCycles E X Φ r p (p + q)) :
    x ∈ pageBoundaries E X Φ r p (p + q) ↔
      ∃ y ∈ Φ (p + 1), y ∈ X (p + q) ∧ E y = 0 ∧ ∃ z ∈ X (p + q - 1), y + E z = x := by
  let K := filteredOfSubmodules E X hE hE' Φ hΦ hEΦ
  let ι : K.filtration.obj (op (p + 1)) ⟶ K.X := K.filtration.ι.app (op (p + 1))
  have hm (n : ℤ) : Mono
      (((filteredOfSubmodules E X hE hE' Φ hΦ hEΦ).filtration.ι.app (op (p + 1))).f n) :=
    inferInstanceAs (Mono ((Subobject.mk (stepInclusion E X hE hE' Φ hEΦ (p + 1))).arrow.f n))
  obtain ⟨x', hx'⟩ := (mem_cycles_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q)
    ⟨x, hx.1.2⟩).2 hx
  have hd (z : X (p + q - 1)) := coe_ofEndomorphism_d hE hE' (sub_add_cancel (p + q) 1) z
  have hd' (y : X (p + q)) := coe_ofEndomorphism_d hE hE' (rfl : p + q + 1 = p + q + 1) y
  have hι := d_f_apply ι (p + q) (p + q + 1)
  refine (mem_boundaries_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ r p (p + q)
    ⟨x, hx.1.2⟩).symm.trans ((iff_of_eq (congrArg (· ∈ _) hx'.symm)).trans
      ((arrow_mem_boundaries_iff_of_isStableFrom K hfin hr x').trans ⟨?_, ?_⟩))
  · rintro ⟨y, z, hy, hyz⟩
    let y' : X (p + q) := ι.f (p + q) y
    let z' : X (p + q - 1) := z
    refine ⟨y'.1, (exists_filtration_ι_eq_iff E X hE hE' Φ hΦ hEΦ (p + 1) (p + q) y').1 ⟨y, rfl⟩,
      y'.2, ?_, z'.1, z'.2, ?_⟩
    · refine (hd' y').symm.trans (congrArg Subtype.val (?_ : _ = (0 : X (p + q + 1))))
      exact (hι y).trans ((congrArg _ hy).trans (map_zero _))
    · exact (congrArg (y'.1 + ·) (hd z').symm).trans (congrArg Subtype.val (hyz.trans hx'))
  · rintro ⟨y, hy, hyn, hEy, z, hz, hyz⟩
    obtain ⟨w, hw⟩ :=
      (exists_filtration_ι_eq_iff E X hE hE' Φ hΦ hEΦ (p + 1) (p + q) ⟨y, hyn⟩).2 hy
    refine ⟨w, (⟨z, hz⟩ : X (p + q - 1)), ?_, ?_⟩
    · refine (ModuleCat.mono_iff_injective (ι.f (p + q + 1))).1 (hm _) ?_
      refine (hι w).symm.trans (Eq.trans ?_ (map_zero _).symm)
      exact (congrArg _ hw).trans (Subtype.ext ((hd' ⟨y, hyn⟩).trans hEy))
    · refine Eq.trans ?_ hx'.symm
      exact Subtype.ext ((congrArg₂ (· + ·) (congrArg Subtype.val hw) (hd ⟨z, hz⟩)).trans hyz)

/-! ### Terms with vanishing differentials -/

include hE' hΦ in
/-- If the term $E_r^{p-r,q+r-1}$ vanishes, the differential $d_r$ into $E_r^{p,q}$ is zero and
the denominator of the page does not change: $D_{r+1}^{p,q}\subseteq D_r^{p,q}$. -/
theorem pageBoundaries_succ_le {r p n : ℤ}
    (h : pageCycles E X Φ r (p - r) (n - 1) ≤ pageBoundaries E X Φ r (p - r) (n - 1)) :
    pageBoundaries E X Φ (r + 1) p n ≤ pageBoundaries E X Φ r p n := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_pageBoundaries.1 hx
  rw [show r + 1 - 1 = r by ring] at hy hz
  rw [show p - (r + 1) + 1 = p - r by ring] at hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pageBoundaries.1 (h hz)
  refine mem_pageBoundaries.2 ⟨y, ⟨hy.1, hΦ (by lia) hy.2⟩, a, ?_, ?_⟩
  · exact (show p - r + 1 = p - r + 1 from rfl) ▸ ha
  · rw [map_add, hE' _ b hb.1.2, add_zero]

/-- If the filtration is finite in every degree, all the pages from some page on are stable at a
given position. -/
theorem exists_isStableFrom_filteredOfSubmodules
    (h : ∀ n, ∃ a b, X n ≤ Φ a ∧ Φ b ⊓ X n = ⊥) (p q r : ℤ) :
    ∃ r' ≥ r, Filtered.IsStableFrom (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)
      (filtrationSubobject (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)) p q r' := by
  obtain ⟨a, -, ha, -⟩ := h (p + q - 1)
  obtain ⟨-, b, -, hb⟩ := h (p + q + 1)
  exact ⟨max r (max 1 (max (p + 1 - a) (b - p))), le_max_left _ _,
    isStableFrom_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ (by lia) ha hb (by lia) (by lia)⟩

include hE hE' hΦ hEΦ in
/-- If the filtration is finite in every degree and $E_r^{p,q}=0$ for some $r\ge0$, then
$\operatorname{gr}^pH^n=0$, for $n=p+q$: every cycle in $\Phi^p\cap X^n$ differs by a boundary from
a cycle in $\Phi^{p+1}\cap X^n$ (Stacks, Tag 012W). -/
theorem exists_add_eq_of_pageCycles_le (hfin : ∀ n, ∃ a b, X n ≤ Φ a ∧ Φ b ⊓ X n = ⊥)
    {r p n : ℤ} (hr : 0 ≤ r) (h : pageCycles E X Φ r p n ≤ pageBoundaries E X Φ r p n)
    {x : M} (hx : x ∈ Φ p) (hxn : x ∈ X n) (hEx : E x = 0) :
    ∃ y ∈ Φ (p + 1), y ∈ X n ∧ E y = 0 ∧ ∃ z ∈ X (n - 1), y + E z = x := by
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q := ⟨n - p, by ring⟩
  obtain ⟨r', hrr', hr'⟩ := exists_isStableFrom_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ hfin p q r
  have hx' : x ∈ pageCycles E X Φ r' p (p + q) :=
    mem_pageCycles.2 ⟨⟨hx, hxn⟩, hEx ▸ zero_mem _⟩
  exact (mem_pageBoundaries_iff_of_isStableFrom E X hE hE' Φ hΦ hEΦ
    (isDegreewiseFinite_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ hfin) hr' hx').1
      (pageCycles_le_pageBoundaries_of_le E X hE hE' Φ hΦ hEΦ hr hrr' h hx')

include hE hE' hΦ hEΦ in
/-- If the filtration is finite in every degree and the terms of degree $n$ of a page vanish in all
the columns before `p`, then a cycle of $X^n$ differs by a boundary from a cycle in $\Phi^p\cap
X^n$. -/
theorem exists_add_eq_of_forall_pageCycles_le (hfin : ∀ n, ∃ a b, X n ≤ Φ a ∧ Φ b ⊓ X n = ⊥)
    {r p n : ℤ} (hr : 0 ≤ r)
    (h : ∀ p' < p, pageCycles E X Φ r p' n ≤ pageBoundaries E X Φ r p' n)
    {x : M} (hxn : x ∈ X n) (hEx : E x = 0) :
    ∃ y ∈ Φ p, y ∈ X n ∧ E y = 0 ∧ ∃ z ∈ X (n - 1), y + E z = x := by
  obtain ⟨a, -, ha, -⟩ := hfin n
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p - k ≤ a := ⟨(p - a).toNat, by lia⟩
  have hx := hΦ hk (ha hxn)
  clear hk
  induction k generalizing x with
  | zero => exact ⟨x, by simpa using hx, hxn, hEx, 0, zero_mem _, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, hyn, hEy, z, hz, rfl⟩ := exists_add_eq_of_pageCycles_le E X hE hE' Φ hΦ hEΦ hfin
      hr (h _ (by lia)) hx hxn hEx
    obtain ⟨y', hy', hyn', hEy', z', hz', rfl⟩ := ih hyn hEy (hΦ (by push_cast; lia) hy)
    exact ⟨y', hy', hyn', hEy', z' + z, add_mem hz' hz, by rw [map_add, add_assoc]⟩

variable {E X Φ}

include hΦ in
/-- The elements of $Z_r^{p,q}$ in the next step of the filtration are zero in $E_r^{p,q}$. -/
theorem mem_pageBoundaries_of_mem_succ {r p n : ℤ} {x : M} (hx : x ∈ pageCycles E X Φ r p n)
    (hx' : x ∈ Φ (p + 1)) : x ∈ pageBoundaries E X Φ r p n :=
  mem_pageBoundaries.2 ⟨x, ⟨⟨hx', hx.1.2⟩, hΦ (by lia) hx.2⟩, 0, zero_mem _, by simp⟩

include hE' hΦ in
/-- If $E_{r'}^{p-r',q+r'-1}=0$ for all $r'\ge r$, an element of $Z_{r'}^{p,q}$, for $r'\ge r$, is
zero in $E_{r'}^{p,q}$ if and only if it is zero in $E_r^{p,q}$. -/
theorem mem_pageBoundaries_iff_of_forall_le {r r' p n : ℤ} (hrr' : r ≤ r')
    (h : ∀ r'' ≥ r, pageCycles E X Φ r'' (p - r'') (n - 1) ≤
      pageBoundaries E X Φ r'' (p - r'') (n - 1))
    {x : M} (hx : x ∈ pageCycles E X Φ r' p n) :
    x ∈ pageBoundaries E X Φ r' p n ↔ x ∈ pageBoundaries E X Φ r p n := by
  constructor
  · clear hx
    induction r', hrr' using Int.leInduction with
    | base => exact id
    | succ k hk ih => exact fun hx ↦ ih (pageBoundaries_succ_le E X hE' Φ hΦ (h k hk) hx)
  · intro hx'
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_pageBoundaries.1 hx'
    refine mem_pageBoundaries.2 ⟨u, ⟨hu.1, ?_⟩, v, ⟨⟨hΦ (by lia) hv.1.1, hv.1.2⟩, ?_⟩, rfl⟩
    · have := hx.2
      rw [SetLike.mem_coe, Submodule.mem_comap, map_add, hE' _ v hv.1.2, add_zero] at this
      rwa [show p + 1 + (r' - 1) = p + r' by ring]
    · exact hΦ (show p - r' + 1 + (r' - 1) ≤ p - r + 1 + (r - 1) by lia) hv.2

include hE hE' hΦ hEΦ in
/-- If the filtration is finite in every degree and $E_{r'}^{p-r',q+r'-1}=0$ for all $r'\ge r$, then
the boundaries of $X^n$ in $\Phi^p$ are zero in $E_r^{p,q}$, for $n=p+q$: they are zero in
$\operatorname{gr}^pH^n$, which is $E_{r'}^{p,q}$ for large $r'$ (Stacks, Tag 012W), and no
differential reaches the position from the page `r` on. -/
theorem mem_pageBoundaries_of_forall_le (hfin : ∀ n, ∃ a b, X n ≤ Φ a ∧ Φ b ⊓ X n = ⊥)
    {r p n : ℤ}
    (h : ∀ r' ≥ r, pageCycles E X Φ r' (p - r') (n - 1) ≤ pageBoundaries E X Φ r' (p - r') (n - 1))
    {z : M} (hz : z ∈ X (n - 1)) (hEz : E z ∈ Φ p) :
    E z ∈ pageBoundaries E X Φ r p n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q := ⟨n - p, by ring⟩
  obtain ⟨r', hrr', hr'⟩ := exists_isStableFrom_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ hfin p q r
  have hx : E z ∈ pageCycles E X Φ r' p (p + q) := mem_pageCycles.2
    ⟨⟨hEz, sub_add_cancel (p + q) 1 ▸ hE _ z hz⟩, hE' _ z hz ▸ zero_mem _⟩
  exact (mem_pageBoundaries_iff_of_forall_le hE' hΦ hrr' h hx).1
    ((mem_pageBoundaries_iff_of_isStableFrom E X hE hE' Φ hΦ hEΦ
      (isDegreewiseFinite_filteredOfSubmodules E X hE hE' Φ hΦ hEΦ hfin) hr' hx).2
        ⟨0, zero_mem _, zero_mem _, map_zero _, z, hz, zero_add _⟩)

/-- Two pages have isomorphic terms in the position $(p,q)$, if the submodules $Z^{p,q}$ agree and
the same of their elements are zero in the two pages. -/
noncomputable def pageEquiv {r r' p q : ℤ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hZ : pageCycles E X Φ r' p (p + q) = pageCycles E X Φ r p (p + q))
    (hD : ∀ x ∈ pageCycles E X Φ r p (p + q),
      x ∈ pageBoundaries E X Φ r' p (p + q) ↔ x ∈ pageBoundaries E X Φ r p (p + q)) :
    (((filteredSpectralSequence (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)).page r' hr').X (p, q) :
        ModuleCat.{w} R) ≃ₗ[R]
      (((filteredSpectralSequence (filteredOfSubmodules E X hE hE' Φ hΦ hEΦ)).page r hr).X (p, q) :
        ModuleCat.{w} R) :=
  ((pageClass E X hE hE' Φ hΦ hEΦ r' p q hr').quotKerEquivOfSurjective
      (pageClass_surjective E X hE hE' Φ hΦ hEΦ r' p q hr')).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hZ) (by
      ext x
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, pageClass_eq_zero_iff,
        pageClass_eq_zero_iff]
      exact hD x.1 x.2) ≪≫ₗ
    (pageClass E X hE hE' Φ hΦ hEΦ r p q hr).quotKerEquivOfSurjective
      (pageClass_surjective E X hE hE' Φ hΦ hEΦ r p q hr)

end CochainComplex
